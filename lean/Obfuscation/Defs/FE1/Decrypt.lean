module

public import Obfuscation.Defs.ExpGarbling.Evaluation
public import Obfuscation.Defs.FE1.EncodedSelector
public import Obfuscation.Defs.FE1.RootDecode
public import Obfuscation.Defs.FE1.SchemeWords

/-!
Provenance: new-here — `def:fe-scheme`, `thm:fe-correct` and `lem:root-decode`.

Decryption evaluates the columns from the last quadratic level to the first,
filling earlier ciphertexts with the recovered masked shares. At the root,
the connector decoder reads the term and connector bits via
rootEmittedView, then recombines them to obtain each opened word.
The encoded implementation of OpenPower.openTarget subtracts the aggregate
power of the mask. The exponent evaluator follows the routing order,
row selection and label operations while using the pairing circuits on
group words. Decryption takes the requested prefix of the evaluated
outputs, which discards the dummy output at arity zero.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling OpenPower Routing

namespace SelectionInstructions

def outputColumn (S : SelectionInstructions) {F : def_pairing} {κ : ℕ}
    (pair : Fin S.grids × Fin S.matchings) (guess : SelectorGuess S.matchingCap)
    (bit : SelectorPayloadBit F κ) (component : Fin 2) : ℕ :=
  let triple := pair.1.val * S.matchings + pair.2.val
  let atGuess := (triple * S.digitBase + guess.1.val) * S.digitBase + guess.2.val
  S.columnStart + (atGuess * SelectorPayloadLength F κ + bit.val) * 2 + component.val

end SelectionInstructions

def recoverLevel {F : def_pairing} {κ : ℕ} (old next : EncodedGroup F κ)
    (selectors : List SelectionInstructions) (column : ℕ → next.Word .target) :
    Option (List (ℕ × SelectorEncodedTriple F κ)) := do
  let recovered ← selectors.mapM fun S =>
    (selectorTripleOrder (List.finRange S.grids) (List.finRange S.matchings)).mapM fun pair => do
      let (_, triple) ← selectorRecoverEncoded old next S.matchingCap
        (fun guess bit component => column (S.outputColumn pair guess bit component))
      pure (S.position pair.1 pair.2, triple)
  pure recovered.flatten

namespace FunctionalKey

variable {C : Configuration} {I : Instance} {o : ℕ} (key : FunctionalKey C I o)

abbrev TargetWord := def_bits (C.pairing.elementLength .target (C.groupIndex I))
abbrev Recovered := List (ℕ × SelectorEncodedTriple C.pairing (C.groupIndex I))

def levelOutputs (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I))
    (t : Fin C.levels) (ct : LevelCiphertext C I key.publicKey.instructions t)
    (recovered : Recovered (C := C) (I := I)) :
    Option (Array (TargetWord (C := C) (I := I))) := do
  let pk := key.publicKey
  let K := pk.quad t
  let omitSet := pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
  let fill := fun (j : Fin (pk.instructions.secondWidth (C := C) (I := I) t)) =>
    (recovered.find? fun prev => prev.1 == j.val).map Prod.snd
  guard (omitSet.toList.all fun j => (fill j).isSome)
  let complete := PartialQuadWords.complete ct fun j _ =>
    (fill j).getD (K.group.zero .two, fun _ => K.group.zero .one)
  let rows := C.rows I pk.wirings
  let coeff : ℕ → QuadForm ℤ (pk.instructions.firstWidth (C := C) (I := I) t)
      (pk.instructions.secondWidth (C := C) (I := I) t) := fun col =>
    if h : col < P.columns t then
      let f := P.coefficient rows data t ⟨col, h⟩
      fun (i, j) => selectorExtendCoefficient (fun a b => f (a, b)) i j
    else 0
  let columns : Matrix (Fin (pk.instructions.columns (C := C) (I := I) t)) (Fin 3)
      (def_bits (C.pairing.elementLength .two (C.groupIndex I))) := readGroupMatrix (key.keys t)
  pure ((List.finRange (pk.instructions.columns (C := C) (I := I) t)).map fun col =>
    quadDecryptWord K (coeff col.val) (columns col) complete).toArray

def rootOutputs (P : PublicPlan C I) (data : PublicPlan.SharingData (C := C) (I := I))
    (ct : Ciphertext C I key.publicKey.instructions) :
    Option (Array (TargetWord (C := C) (I := I))) := do
  let pk := key.publicKey
  let initial : Recovered (C := C) (I := I) × Array (TargetWord (C := C) (I := I)) := ([], #[])
  let (_, root) ← (List.finRange C.levels).reverse.foldlM (fun (recovered, _) t => do
    let columns ← key.levelOutputs P data t (ct.2 t) recovered
    match InstructionList.previousLevel t with
    | none => pure ([], columns)
    | some previous =>
      let next := (pk.quad t).group
      let recovered ← recoverLevel (pk.quad previous).group next (pk.instructions.levels previous).selectors
        (fun i => columns[i]?.getD (next.zero .target))
      pure (recovered, #[])) initial
  pure root

end FunctionalKey

def openedPowers (C : Configuration) (I : Instance) (G : EncodedGroup C.pairing (C.groupIndex I))
    (columns : ℕ → G.Word .target) :
    Site (C.gridLog I) → Scalar (C.gridLog I) (C.scalarTapeWidth I) → G.Word .target :=
  let q := C.gridLog I
  let ell := C.scalarTapeWidth I
  let h := C.sharingIndex I
  let cap := C.formulaBound I
  let emitted := rootEmittedView q ell (C.groupW I) h cap G columns
  let decoded := Sharing.sharingDecode emitted
  fun site scalar =>
    let cell := (site.row, site.column)
    let y : def_bits (openedWidth ell (C.groupW I) (h + 1)) :=
      fun j => decide (decoded cell (finProdFinEquiv (scalar, j)) = 1)
    let mask := rootAggregateWord q ell (C.groupW I) h cap G columns cell scalar
    G.add .target (G.bracket .target (unsigned y)) (G.neg .target mask)

def evalOpenedWords {F : def_pairing} {κ q n o ell : ℕ} (G : EncodedGroup F κ)
    (layout : Routing.Layout q n o) (powerB : Matrix (Fin 2) (Fin (wB ell)) (G.Word .two))
    (powers : Site q → Scalar q ell → G.Word .target) : def_bits o :=
  let pad := fun (label : Label ell) column => G.sum .target ((List.finRange 2).map fun i =>
    G.smul .target (wordValue (labelWord label i)) (G.pair (G.generator .one) (powerB i column)))
  let step := fun (known : Position q → Label ell) v =>
    match layout.cell v with
    | .gate g => fun k =>
      let labels := fun j => known (g.input j).position
      let colours := fun j => labelColour (labels j)
      let row := selectedRow g.arity_le colours
      let scalar := powers v.site (scalarIndex v.track (.gate row k))
      let pads := G.sum .target ((List.finRange g.arity).map fun j =>
        pad (labels j) (padColumn (g.input j).useIndex (otherColourCode colours j) k))
      G.readBit (G.add .target scalar (G.neg .target pads))
    | _ => fun k => G.readBit (powers v.site (scalarIndex v.track (.source k)))
  let active := evaluatePositions (fun _ => false) step
  fun j =>
    let v := layout.output j
    labelColour (active v) ^^ G.readBit (powers v.site (scalarIndex v.track .mask))

def decryptKey {C : Configuration} {I : Instance} {o : ℕ} (key : FunctionalKey C I o)
    (ct : Ciphertext C I key.publicKey.instructions) : Option (def_bits o) :=
  if hk : 0 < C.levels then do
    let pk := key.publicKey
    let P := publicPlan C I (C.rows I pk.wirings) hk
    let data ← sharingForLayout (C.formulaBound I) key.layout
    let columns ← key.rootOutputs P data ct
    let G := (pk.quad ⟨0, hk⟩).group
    let powers := openedPowers C I G fun j => columns[j]?.getD (G.zero .target)
    pure (truncateOutputs (o := o) (evalOpenedWords G key.layout (readGroupMatrix ct.1) powers))
  else none

def decrypt (C : Configuration) (I : Instance) (o : ℕ) (key ct : List Bool) : def_bits o :=
  (do
    let (sk, rest) ← FunctionalKey.read C I o key
    guard rest.isEmpty
    let (ct, rest) ← Ciphertext.read C I sk.publicKey.instructions ct
    guard rest.isEmpty
    decryptKey sk ct : Option (def_bits o)).getD (fun _ => false)

end Obfuscation.FE1

end
