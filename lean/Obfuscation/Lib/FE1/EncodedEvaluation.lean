module

public import Obfuscation.Defs.FE1.Decrypt
public import Obfuscation.Lib.FE1.OrderQuadCodec
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Outside Lean: cslib-frontier's `Cslib.BitString.block_apply`, Mathlib's
`Fin.sum_univ_def`, `Equiv.symm_apply_apply`, `map_natCast`, and Lean's list fold and sum equations.
Checks that encoded quadratic and exponent evaluators implement the typed
algorithms, using the pairing interface's operation correctness fields.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing

variable {F : def_pairing} {κ : ℕ} {d : F.Desc κ}

namespace EncodedGroup

theorem ofDescription_zero (s : PairingSide) :
    (ofDescription F κ d).zero s = F.encode s κ d 0 :=
  (F.operations κ s).zeroCorrect d

theorem ofDescription_generator (s : PairingSide) :
    (ofDescription F κ d).generator s = F.encode s κ d (F.generator s κ d) :=
  (F.operations κ s).generatorCorrect d

theorem ofDescription_neg (s : PairingSide) (x : F.Carrier s κ d) :
    (ofDescription F κ d).neg s (F.encode s κ d x) = F.encode s κ d (-x) :=
  (F.operations κ s).negCorrect d x

theorem ofDescription_pair (x : F.Carrier .one κ d) (y : F.Carrier .two κ d) :
    (ofDescription F κ d).pair (F.encode .one κ d x) (F.encode .two κ d y) =
      F.encode .target κ d (F.pairing κ d x y) :=
  F.pairCorrect κ d x y

private theorem ofDescription_sum_acc (s : PairingSide) (xs : List (F.Carrier s κ d))
    (a : F.Carrier s κ d) :
    (xs.map (F.encode s κ d)).foldl ((ofDescription F κ d).add s) (F.encode s κ d a) =
      F.encode s κ d (a + xs.sum) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ofDescription_add, ih, List.sum_cons, add_assoc]

theorem ofDescription_sum (s : PairingSide) (xs : List (F.Carrier s κ d)) :
    (ofDescription F κ d).sum s (xs.map (F.encode s κ d)) = F.encode s κ d xs.sum := by
  simp only [sum, ofDescription_zero, ofDescription_sum_acc, zero_add]

theorem ofDescription_sum_fin (s : PairingSide) {n : ℕ} (x : Fin n → F.Carrier s κ d) :
    (ofDescription F κ d).sum s ((List.finRange n).map fun i => F.encode s κ d (x i)) =
      F.encode s κ d (∑ i, x i) := by
  rw [show ((List.finRange n).map fun i => F.encode s κ d (x i)) =
      ((List.finRange n).map x).map (F.encode s κ d) by simp only [List.map_map, Function.comp_def],
    ofDescription_sum, Fin.sum_univ_def]

theorem ofDescription_readBit (z : F.Carrier .target κ d) :
    (ofDescription F κ d).readBit (F.encode .target κ d z) = ExpGarbling.readBit F κ d z := by
  simp only [EncodedGroup.readBit, ExpGarbling.readBit, ofDescription_zero,
    ofDescription_generator, bracketElement, zero_smul, one_smul]

end EncodedGroup

/-- Reading the public row-major layout of a matrix returns its encoded entries. -/
theorem readGroupMatrix_encode_apply {l k : ℕ} {s : PairingSide}
    (A : Matrix (Fin l) (Fin k) (F.Carrier s κ d)) (i : Fin l) (j : Fin k) :
    readGroupMatrix (encodeGroupMatrix F κ s d A) i j = F.encode s κ d (A i j) := by
  funext b
  simp only [readGroupMatrix, Cslib.BitString.block_apply, encodeGroupMatrix, Equiv.symm_apply_apply]

/-- The group-circuit evaluator reads exactly the typed opened transcript. -/
theorem evalOpenedWords_encode {q n o ell : ℕ} (layout : Layout q n o)
    (opened : OpenedTranscript F κ d q ell) :
    evalOpenedWords (EncodedGroup.ofDescription F κ d) layout
      (fun i j => F.encode .two κ d (opened.powerB i j))
      (fun v s => F.encode .target κ d (opened.scalars v s)) =
    decodeOutputs F κ d layout opened := by
  let G := EncodedGroup.ofDescription F κ d
  let pad (label : Label ell) (column : Fin (wB ell)) := G.sum .target ((List.finRange 2).map fun i =>
    G.smul .target (wordValue (labelWord label i)) (G.pair (G.generator .one)
      (F.encode .two κ d (opened.powerB i column))))
  have hpad (label : Label ell) (column : Fin (wB ell)) :
      pad label column = F.encode .target κ d (padPower F κ d opened.powerB label column) := by
    simp only [pad, G, padPower, EncodedGroup.ofDescription_generator, EncodedGroup.ofDescription_pair,
      EncodedGroup.ofDescription_smul, map_natCast, EncodedGroup.ofDescription_sum_fin]
  let step (known : Position q → Label ell) (v : Position q) : Label ell :=
    match layout.cell v with
    | .gate g => fun k =>
      let labels := fun j => known (g.input j).position
      let colours := fun j => labelColour (labels j)
      let row := selectedRow g.arity_le colours
      let scalar := F.encode .target κ d (opened.scalars v.site (scalarIndex v.track (.gate row k)))
      let pads := G.sum .target ((List.finRange g.arity).map fun j =>
        pad (labels j) (padColumn (g.input j).useIndex (otherColourCode colours j) k))
      G.readBit (G.add .target scalar (G.neg .target pads))
    | _ => fun k => G.readBit (F.encode .target κ d (opened.scalars v.site (scalarIndex v.track (.source k))))
  have hstep : step = decodeLabelStep F κ d layout opened := by
    funext known v k
    unfold step decodeLabelStep
    cases h : layout.cell v with
    | gate g =>
      simp only [gateBitPower, hpad, G, EncodedGroup.ofDescription_sum_fin, EncodedGroup.ofDescription_neg,
        EncodedGroup.ofDescription_add, EncodedGroup.ofDescription_readBit, sub_eq_add_neg]
    | zero | const _ | input _ => exact EncodedGroup.ofDescription_readBit _
  funext j
  change (labelColour (evaluatePositions (fun _ => false) step (layout.output j)) ^^
    G.readBit (F.encode .target κ d (opened.scalars (layout.output j).site
      (scalarIndex (layout.output j).track .mask)))) = _
  rw [hstep, EncodedGroup.ofDescription_readBit]
  rfl

end Obfuscation.FE1

end
