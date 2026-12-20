module

public import Obfuscation.Defs.FE1.EncodedSelector
public import Obfuscation.Defs.FE1.SchemeWords
public import Obfuscation.Defs.OutputMatrix.OutputMatrix

/-!
Provenance: new-here — `def:fe-scheme`, `def:instruction-list` and `lem:lengths`.

Encryption uses the framed seed-sampler strings, one tape for each seed
column, the public instructions, and the encoded quadratic public keys.
Root blocks are multiplied by the designated input-share bits. The
second-list function has an input type excluding private sums. Positive
levels append the previous level's selector entries with the prescribed
coin offsets. These are functions of the public key and the tape.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling Sharing

structure EncryptionData (Key : Type) (nB nX shares q types nG : ℕ) where
  pk : Key
  rawB : def_bits nB
  inputShares : SharingInputShares nX shares
  seeds : SeedColumns q shares types nG
  tape : List Bool

abbrev EncryptionState (C : Configuration) (I : Instance) :=
  EncryptionData (PublicKey C I) (C.padBits I) (C.extendedWidth I) (C.shares I) (C.gridLog I)
    (C.matrixTypes I) (C.nativeLength I)

def encryptionState {C : Configuration} {I : Instance} (pk : PublicKey C I)
    (x : def_bits I.messageWidth) (tape : List Bool) : Option (EncryptionState C I) :=
  let B := C.nativeGenerator I
  if fits : B.seedSampler.coins ≤ C.seedTapeWidth I then
    let rawB := tapeWord (C.padBits I) 0 tape
    let free := fun (u : Fin (C.sharingIndex I)) (i : Fin (C.extendedWidth I)) =>
      Sharing.bitValue (tape[C.padBits I + u.val * C.extendedWidth I + i.val]?.getD false)
    let inputShares := Sharing.sharingInputSplit (globalMessage x rawB) free
    let seeds := OutputMatrix.columnSeedsFromFields B fits
      (fun u => bitsLeft (n := SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent)
        (pk.wirings u))
      (fun u a j =>
        let n := (u.val * C.matrixTypes I + a.val) * C.matrixSide I + j.val
        tapeWord (C.seedTapeWidth I) (C.padBits I + C.inputSplitWidth I + n * C.seedTapeWidth I) tape)
    some ⟨pk, rawB, inputShares, seeds, tape⟩
  else none

namespace EncryptionState

variable {C : Configuration} {I : Instance} (E : EncryptionState C I)

def rows (t : Fin C.levels) : QuadEncTape (E.pk.quad t).group.Scalar :=
  quadDrawRows (E.pk.quad t).group (C.scalarTapeWidth I) (E.pk.instructions.levels t).rowStart E.tape

def selectorAt (node : ℕ) : Option (Fin C.levels × SelectionInstructions) :=
  (List.finRange C.levels).findSome? fun t =>
    ((E.pk.instructions.levels t).selectors.find? fun S => S.node == node).map (t, ·)

def weight (node invocation item bit : ℕ) (grid : Bool) : Bool :=
  (do
    let (old, S) ← E.selectorAt node
    if ht : old.val + 1 < C.levels then
      let next := (E.pk.quad ⟨old.val + 1, ht⟩).group
      let words := S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) E.tape
      let index := selectorInvocationEquiv C.pairing (C.groupIndex I) S.matchingCap
      if hn : invocation < selectorInvocationCount
          (C.pairing.elementLength .one (C.groupIndex I))
          (C.pairing.elementLength .two (C.groupIndex I)) S.matchingCap then
        let slot := index.symm ⟨invocation, hn⟩
        if grid then
          if hi : item < S.grids then
            pure ((words.encodedGridWeight next slot ⟨item, hi⟩).val.testBit bit)
          else none
        else if hi : item < S.matchings then
          pure ((words.encodedMatchingWeight next slot ⟨item, hi⟩).val.testBit bit)
        else none
      else none
    else none : Option Bool).getD false

def readPointer : BitPointer → Bool
  | .seed share type column address positive =>
    if hs : share < C.shares I then
      if hty : type < C.matrixTypes I then
        if hc : column < C.matrixSide I then
          if hb : address < C.nativeLength I then
            E.seeds ⟨share, hs⟩ ⟨type, hty⟩ ⟨column, hc⟩ ⟨address, hb⟩ == positive
          else false
        else false
      else false
    else false
  | .gridWeight node invocation grid bit => E.weight node invocation grid bit true
  | .matchingWeight node invocation matching bit => E.weight node invocation matching bit false

def selectorEntriesAt (old next : Fin C.levels) (S : SelectionInstructions) :
    List (E.pk.quad next).group.Scalar × List (E.pk.quad next).group.Scalar :=
  let prev := E.pk.quad old
  let row := E.rows old
  let word := S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) E.tape
  let base := fun pair =>
    let j := S.position pair.1 pair.2
    if h : j < E.pk.instructions.secondWidth (C := C) (I := I) old then
      quadEncodedBase prev row ⟨j, h⟩
    else (prev.group.zero .two, fun _ => prev.group.zero .one)
  selectorEncodedEntries prev.group (E.pk.quad next).group S word base row.r₁

def incoming (t : Fin C.levels) : List (E.pk.quad t).group.Scalar × List (E.pk.quad t).group.Scalar :=
  (InstructionList.previousLevel t).elim ([], []) fun s =>
    let entries := (E.pk.instructions.levels s).selectors.map (E.selectorEntriesAt s t)
    (entries.flatMap Prod.fst, entries.flatMap Prod.snd)

def firstList (t : Fin C.levels)
    (extras : Array (E.pk.quad t).group.Scalar := (E.incoming t).1.toArray) :
    Fin (E.pk.instructions.firstWidth (C := C) (I := I) t) → (E.pk.quad t).group.Scalar :=
  let base := (E.pk.instructions.levels t).first
  let G := (E.pk.quad t).group
  let read := fun j => match base[j]? with
    | some product => if product.value E.readPointer then (1 : G.Scalar) else 0
    | none => extras[j - base.size]?.getD 0
  fun j =>
    if t.val = 0 then
      let n := max 3 base.size
      let pos := j.val % n
      let block := j.val / n
      if block = 0 then read pos else
        (rootInputPointer (C.shares I) (C.extendedWidth I) block).elim 0 fun (s, i) =>
          if E.inputShares s i = 1 then read pos else 0
    else read j.val

def secondList (t : Fin C.levels)
    (extras : Array (E.pk.quad t).group.Scalar := (E.incoming t).2.toArray) :
    Fin (E.pk.instructions.secondWidth (C := C) (I := I) t) → Option (E.pk.quad t).group.Scalar :=
  let base := (E.pk.instructions.levels t).second
  let G := (E.pk.quad t).group
  fun j => match base[j.val]? with
    | some entry => entry.map fun product => if product.value E.readPointer then (1 : G.Scalar) else 0
    | none => some (extras[j.val - base.size]?.getD 0)

def levelCiphertext (t : Fin C.levels) : LevelCiphertext C I E.pk.instructions t :=
  let extras := E.incoming t
  let omissions := E.pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
  quadEncryptWords (E.pk.quad t) (E.rows t) (E.firstList t extras.1.toArray) omissions
    (fun j => (E.secondList t extras.2.toArray j.val).getD 0)

def powerB : MatrixBWord C I :=
  if hk : 0 < C.levels then
    let G := (E.pk.quad ⟨0, hk⟩).group
    let B := matrixB E.rawB
    fun wire =>
      let (entry, bit) := finProdFinEquiv.symm wire
      let (row, col) := finProdFinEquiv.symm entry
      G.bracket .two (B row col) bit
  else fun _ => false

def ciphertext : Ciphertext C I E.pk.instructions :=
  ⟨E.powerB, E.levelCiphertext⟩

end EncryptionState

def encrypt (C : Configuration) (I : Instance) (publicWord : List Bool) (x : def_bits I.messageWidth)
    (tape : List Bool) : List Bool :=
  (do
    let (pk, rest) ← PublicKey.read C I publicWord
    guard rest.isEmpty
    let E ← encryptionState pk x tape
    pure E.ciphertext.word : Option (List Bool)).getD []

end Obfuscation.FE1

end
