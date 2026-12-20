module

public import Obfuscation.Defs.FE1.LayoutCodec
public import Obfuscation.Defs.FE1.PublicPlan
public import Obfuscation.Defs.FE1.EncodedQuad

/-!
Provenance: new-here — `def:fe-scheme` and `lem:lengths`.

The native bit strings use the joint issuance, function layout, and exact
order of the group fields in the paper. Parameter words, instructions and
the selected layout have their own frames. The layout frame includes the
requested arity. Group words, compiled wirings
and the surviving ciphertext fields have widths known from the instance
and the public instructions. The same packer consumes the real fields or
the named hybrid laws' replacement fields.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Encoding ExpGarbling WordParser

namespace WordParser

/-- Read fixed public positions in increasing order, including fields of width zero. -/
def readFields : (n : ℕ) → {A : Fin n → Type} →
    ((i : Fin n) → WordParser (A i)) → WordParser ((i : Fin n) → A i)
  | 0, _, _ => fun bits => some ((fun i => nomatch i), bits)
  | n + 1, _, read => fun bits => do
    let (first, rest) ← read 0 bits
    let (tail, rest) ← readFields n (fun i => read i.succ) rest
    pure (Fin.cases first tail, rest)

end WordParser

def Instance.word (I : Instance) : List Bool :=
  natWord I.security ++ natWord I.messageWidth ++ natWord I.functionCap

abbrev LevelPublicWord (C : Configuration) (I : Instance) (ins : InstructionList C.levels)
    (t : Fin C.levels) :=
  def_bits (quadPublicKeyLength C.pairing (C.groupIndex I) (ins.firstWidth (C := C) (I := I) t)
    (ins.secondWidth (C := C) (I := I) t))

abbrev LevelKeysWord (C : Configuration) (I : Instance) (ins : InstructionList C.levels)
    (t : Fin C.levels) :=
  def_bits (groupMatrixLength C.pairing (C.groupIndex I) .two (ins.columns (C := C) (I := I) t) 3)

abbrev MatrixBWord (C : Configuration) (I : Instance) :=
  def_bits (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)))

structure PublicKey (C : Configuration) (I : Instance) where
  wirings : C.CompiledWirings I
  instructions : InstructionList C.levels
  levels : (t : Fin C.levels) → LevelPublicWord C I instructions t

namespace PublicKey

variable {C : Configuration} {I : Instance}

def word (pk : PublicKey C I) : List Bool :=
  I.word ++ (List.finRange (C.shares I)).flatMap (List.ofFn ∘ pk.wirings) ++
    pk.instructions.word ++ (List.finRange C.levels).flatMap fun t => List.ofFn (pk.levels t)

def read (C : Configuration) (I : Instance) : WordParser (PublicKey C I) := fun bits => do
  let (parameter, rest) ← readFixed I.word.length bits
  guard (List.ofFn parameter = I.word)
  let (wirings, rest) ← readFields (C.shares I) (fun _ => readFixed (C.wiringWidth I)) rest
  let (instructions, rest) ← InstructionList.read C.levels rest
  let (levels, rest) ← readFields C.levels (fun t =>
    readFixed (quadPublicKeyLength C.pairing (C.groupIndex I) (instructions.firstWidth (C := C) (I := I) t)
      (instructions.secondWidth (C := C) (I := I) t))) rest
  pure (⟨wirings, instructions, levels⟩, rest)

def quad (pk : PublicKey C I) (t : Fin C.levels) :
    QuadEncodedPublicKey C.pairing (C.groupIndex I) (pk.instructions.firstWidth (C := C) (I := I) t)
      (pk.instructions.secondWidth (C := C) (I := I) t) :=
  quadSplitPublicKey (pk.levels t)

end PublicKey

structure FunctionalKey (C : Configuration) (I : Instance) (o : ℕ) where
  publicKey : PublicKey C I
  layout : Routing.Layout (C.gridLog I) I.messageWidth (routedArity o)
  keys : (t : Fin C.levels) → LevelKeysWord C I publicKey.instructions t

namespace FunctionalKey

variable {C : Configuration} {I : Instance} {o : ℕ}

def layoutFrame (key : FunctionalKey C I o) : List Bool := delimit (keyLayoutWord o key.layout)

def word (key : FunctionalKey C I o) : List Bool :=
  key.publicKey.word ++ key.layoutFrame ++
    (List.finRange C.levels).flatMap fun t => List.ofFn (key.keys t)

def read (C : Configuration) (I : Instance) (o : ℕ) : WordParser (FunctionalKey C I o) := fun bits => do
  let (pk, rest) ← PublicKey.read C I bits
  let (layoutWord, rest) ← readFrame rest
  let layout ← readKeyLayoutWord (C.gridLog I) I.messageWidth o layoutWord
  let (keys, rest) ← readFields C.levels (fun t =>
    readFixed (groupMatrixLength C.pairing (C.groupIndex I) .two
      (pk.instructions.columns (C := C) (I := I) t) 3)) rest
  pure (⟨pk, layout, keys⟩, rest)

end FunctionalKey

def LevelCiphertext (C : Configuration) (I : Instance) (ins : InstructionList C.levels)
    (t : Fin C.levels) :=
  PartialQuadWords C.pairing (C.groupIndex I) (ins.firstWidth (C := C) (I := I) t) (ins.secondWidth (C := C) (I := I) t)
    (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t)

abbrev Ciphertext (C : Configuration) (I : Instance) (ins : InstructionList C.levels) :=
  MatrixBWord C I × ((t : Fin C.levels) → LevelCiphertext C I ins t)

def ciphertextWord {C : Configuration} {I : Instance} (powerB : MatrixBWord C I)
    (sent : Fin C.levels → List Bool) : List Bool :=
  List.ofFn powerB ++ (List.finRange C.levels).flatMap sent

def Ciphertext.word {C : Configuration} {I : Instance} {ins : InstructionList C.levels}
    (ct : Ciphertext C I ins) : List Bool :=
  ciphertextWord (C := C) (I := I) ct.1 fun t => PartialQuadWords.word (ct.2 t)

def Ciphertext.wordWidth (C : Configuration) (I : Instance) (ins : InstructionList C.levels) : ℕ :=
  groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)) +
    ∑ t : Fin C.levels, PartialQuadWords.wordWidth C.pairing (C.groupIndex I)
      (ins.firstWidth (C := C) (I := I) t) (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t)

def Ciphertext.read (C : Configuration) (I : Instance) (ins : InstructionList C.levels) :
    WordParser (Ciphertext C I ins) := fun bits => do
  let (powerB, rest) ← readFixed _ bits
  let (levels, rest) ← readFields C.levels (fun t =>
    PartialQuadWords.read C.pairing (C.groupIndex I) (ins.firstWidth (C := C) (I := I) t)
      (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t)) rest
  pure (⟨powerB, levels⟩, rest)

/-- The common FEView field order before zero-extension to the test width. -/
def viewWord {C : Configuration} {I : Instance} {o : ℕ} (sk : FunctionalKey C I o)
    (powerB : MatrixBWord C I) (sent : Fin C.levels → List Bool) : List Bool :=
  sk.publicKey.word ++ sk.word ++ ciphertextWord (C := C) (I := I) powerB sent

end Obfuscation.FE1

end
