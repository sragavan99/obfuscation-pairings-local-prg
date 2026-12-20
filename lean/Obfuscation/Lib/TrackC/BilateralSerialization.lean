module

public import Obfuscation.Statements.lem_bilateral_width
public import Obfuscation.Lib.CircuitSize
import Mathlib.Tactic.Ring

public noncomputable section

namespace Obfuscation

open Cslib.Circuits
open scoped NNReal

private def appendIndex {n m n' m' : ℕ} (f : Fin n → Fin n') (g : Fin m → Fin m') :
    Fin (n + m) → Fin (n' + m') :=
  Fin.addCases (fun i => Fin.castAdd m' (f i)) (fun i => Fin.natAdd n' (g i))

private theorem appendIndex_eval {n m n' m' : ℕ} (f : Fin n → Fin n') (g : Fin m → Fin m')
    (x : def_bits n') (y : def_bits m') :
    bitsAppend x y ∘ appendIndex f g = bitsAppend (x ∘ f) (y ∘ g) := by
  funext i
  cases i using Fin.addCases <;> simp [appendIndex, Function.comp_def]

private def swapMiddle {a b c d : ℕ} : Fin ((a + b) + (c + d)) → Fin ((a + c) + (b + d)) :=
  Fin.addCases
    (Fin.addCases (Fin.castAdd (b + d) ∘ Fin.castAdd c) (Fin.natAdd (a + c) ∘ Fin.castAdd d))
    (Fin.addCases (Fin.castAdd (b + d) ∘ Fin.natAdd a) (Fin.natAdd (a + c) ∘ Fin.natAdd b))

private theorem swapMiddle_eval {a b c d : ℕ} (A : def_bits a) (B : def_bits b)
    (C : def_bits c) (D : def_bits d) :
    bitsAppend (bitsAppend A C) (bitsAppend B D) ∘ swapMiddle =
      bitsAppend (bitsAppend A B) (bitsAppend C D) := by
  funext i
  cases i using Fin.addCases <;> rename_i j <;>
    cases j using Fin.addCases <;> simp [swapMiddle, Function.comp_def]

private def transposeIndex (l d k : ℕ) : Fin (d * l * k) → Fin (l * d * k) :=
  fun i =>
    let (entry, bit) := finProdFinEquiv.symm i
    let (col, row) := finProdFinEquiv.symm entry
    finProdFinEquiv (finProdFinEquiv (row, col), bit)

private theorem transposeIndex_eval (P : def_pairing) (κ : ℕ) (s : PairingSide) (Γ : P.Desc κ)
    {l d : ℕ} (A : Matrix (Fin l) (Fin d) (P.Scalar κ Γ)) :
    encodeGroupMatrix P κ s Γ (def_bracket P s κ Γ A) ∘
        transposeIndex l d (P.elementLength s κ) =
      encodeGroupMatrix P κ s Γ (def_bracket P s κ Γ A.transpose) := by
  funext i
  simp [encodeGroupMatrix, transposeIndex, def_bracket]

private def rowToColumn (P : def_pairing) (κ w : ℕ) :
    Fin (bilateralRowLength P κ w) → Fin (bilateralLength P κ 2 w 1) :=
  appendIndex id (swapMiddle ∘ appendIndex
    (appendIndex (transposeIndex w 2 (P.elementLength .one κ))
      (transposeIndex w 1 (P.elementLength .one κ)))
    (appendIndex (transposeIndex w 2 (P.elementLength .two κ))
      (transposeIndex w 1 (P.elementLength .two κ))))

private def columnToRow (P : def_pairing) (κ w : ℕ) :
    Fin (bilateralLength P κ 2 w 1) → Fin (bilateralRowLength P κ w) :=
  appendIndex id (swapMiddle ∘ appendIndex
    (appendIndex (transposeIndex 2 w (P.elementLength .one κ))
      (transposeIndex 2 w (P.elementLength .two κ)))
    (appendIndex (transposeIndex 1 w (P.elementLength .one κ))
      (transposeIndex 1 w (P.elementLength .two κ))))

private theorem rowToColumn_eval (P : def_pairing) (κ w : ℕ) (X : MDDHChallenge P κ 2 w 1) :
    encodeBilateralChallenge P κ 2 w 1 X ∘ rowToColumn P κ w =
      encodeBilateralRowChallenge P κ w X := by
  simp only [rowToColumn, encodeBilateralChallenge, encodeBilateralRowChallenge, bilateralLength]
  rw [appendIndex_eval]
  simp only [Function.comp_id, ← Function.comp_assoc, swapMiddle_eval, appendIndex_eval,
    transposeIndex_eval]

private theorem columnToRow_eval (P : def_pairing) (κ w : ℕ) (X : MDDHChallenge P κ 2 w 1) :
    encodeBilateralRowChallenge P κ w X ∘ columnToRow P κ w =
      encodeBilateralChallenge P κ 2 w 1 X := by
  simp only [columnToRow, encodeBilateralChallenge, encodeBilateralRowChallenge, bilateralLength]
  rw [appendIndex_eval]
  simp only [Function.comp_id, ← Function.comp_assoc, swapMiddle_eval, appendIndex_eval,
    transposeIndex_eval, Matrix.transpose_transpose]

theorem bilateralRowLength_eq_bilateralLength (P : def_pairing) (κ w : ℕ) :
    bilateralRowLength P κ w = bilateralLength P κ 2 w 1 := by
  unfold bilateralLength
  dsimp only [bilateralRowLength, groupMatrixLength]
  ring

private theorem indist_precomposeIndexes {n m t c : ℕ} {eps : ℝ≥0} {X Y : BitLaw n}
    (f : Fin m → Fin n) (hn : n ≤ m + c) (h : def_indist (t + c) eps X Y) :
    def_indist t eps (X.map (· ∘ f)) (Y.map (· ∘ f)) := by
  intro D hD
  have hsize : def_test (t + c) (D.mapInputs f) := by
    unfold def_test at hD ⊢
    simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_mapInputs] at hD ⊢
    omega
  simpa only [def_adv, testGame, PMF.map_comp, Function.comp_def, Circuit.eval_mapInputs]
    using h (D.mapInputs f) hsize

private theorem indist_precomposeIndexes_same {n m t : ℕ} {eps : ℝ≥0} {X Y : BitLaw n}
    (f : Fin m → Fin n) (hn : n ≤ m) (h : def_indist t eps X Y) :
    def_indist t eps (X.map (· ∘ f)) (Y.map (· ∘ f)) :=
  indist_precomposeIndexes (c := 0) f (by simpa using hn) (by simpa using h)

private theorem mapLaw_encode {α : Type} {n m : ℕ} (p : PMF α)
    (encode : α → def_bits n) (encode' : α → def_bits m) (f : Fin m → Fin n)
    (correct : ∀ x, encode x ∘ f = encode' x) :
    (p.map encode).map (· ∘ f) = p.map encode' := by
  rw [PMF.map_comp]
  congr 1
  exact funext correct

theorem asm_bilateral_row_iff_column (P : def_pairing) (κ w t : ℕ) (eps : ℝ≥0) :
    Statements.asm_bilateral_row P κ w t eps ↔ Statements.asm_bilateral P κ 2 w 1 t eps := by
  constructor
  · intro h
    have h' := indist_precomposeIndexes_same (columnToRow P κ w)
      (bilateralRowLength_eq_bilateralLength P κ w).le h
    unfold Statements.asm_bilateral bilateralLaw
    simpa only [bilateralRowLaw, mapLaw_encode _ _ _ _ (columnToRow_eval P κ w)] using h'
  · intro h
    have h' := indist_precomposeIndexes_same (rowToColumn P κ w)
      (bilateralRowLength_eq_bilateralLength P κ w).ge h
    unfold Statements.asm_bilateral_row bilateralRowLaw
    simpa only [bilateralLaw, mapLaw_encode _ _ _ _ (rowToColumn_eval P κ w)] using h'

private def sourceIndex (P : def_pairing) (κ w : ℕ) (s : SourceSide) :
    Fin (mddhLength P κ s 2 w 1) → Fin (bilateralRowLength P κ w) :=
  appendIndex id (match s with
    | .one => Fin.castAdd _ ∘ appendIndex
        (transposeIndex 2 w (P.elementLength .one κ))
        (transposeIndex 1 w (P.elementLength .one κ))
    | .two => Fin.natAdd _ ∘ appendIndex
        (transposeIndex 2 w (P.elementLength .two κ))
        (transposeIndex 1 w (P.elementLength .two κ)))

private theorem appendCastAdd_eval {n m : ℕ} (x : def_bits n) (y : def_bits m) :
    bitsAppend x y ∘ Fin.castAdd m = x := by
  funext i
  simp

private theorem appendNatAdd_eval {n m : ℕ} (x : def_bits n) (y : def_bits m) :
    bitsAppend x y ∘ Fin.natAdd n = y := by
  funext i
  simp

private theorem sourceIndex_eval (P : def_pairing) (κ w : ℕ) (s : SourceSide)
    (X : MDDHChallenge P κ 2 w 1) :
    encodeBilateralRowChallenge P κ w X ∘ sourceIndex P κ w s =
      encodeMDDHChallenge P κ s 2 w 1 X := by
  cases s <;>
    simp only [sourceIndex, encodeBilateralRowChallenge, encodeMDDHChallenge,
      mddhLength, SourceSide.groupSide, appendIndex_eval, Function.comp_id,
      ← Function.comp_assoc]
  · rw [appendCastAdd_eval, appendIndex_eval, transposeIndex_eval, transposeIndex_eval]
    rfl
  · rw [appendNatAdd_eval, appendIndex_eval, transposeIndex_eval, transposeIndex_eval]
    rfl

theorem asm_bilateral_row_project (P : def_pairing) (κ w t : ℕ) (eps : ℝ≥0) (s : SourceSide)
    (h : Statements.asm_bilateral_row P κ w (t + c_bilateral_projection P κ w) eps) :
    Statements.asm_mddh P κ s 2 w 1 t eps := by
  have h' := indist_precomposeIndexes (sourceIndex P κ w s) (Nat.le_add_left _ _) h
  unfold Statements.asm_mddh mddhLaw
  simpa only [bilateralRowLaw, mapLaw_encode _ _ _ _ (sourceIndex_eval P κ w s)] using h' 

/-- Read the description and one source's fields from a column-serialized bilateral challenge. -/
def columnSourceIndex (P : def_pairing) (κ w : ℕ) (s : SourceSide) :
    Fin (mddhLength P κ s 2 w 1) → Fin (bilateralLength P κ 2 w 1) :=
  appendIndex id (match s with
    | .one => appendIndex (Fin.castAdd _) (Fin.castAdd _)
    | .two => appendIndex (Fin.natAdd _) (Fin.natAdd _))

theorem columnSourceIndex_eval (P : def_pairing) (κ w : ℕ) (s : SourceSide)
    (X : MDDHChallenge P κ 2 w 1) :
    encodeBilateralChallenge P κ 2 w 1 X ∘ columnSourceIndex P κ w s =
      encodeMDDHChallenge P κ s 2 w 1 X := by
  cases s <;>
    simp only [columnSourceIndex, encodeBilateralChallenge, encodeMDDHChallenge,
      mddhLength, bilateralLength, SourceSide.groupSide, appendIndex_eval, Function.comp_id]
  · simp only [appendCastAdd_eval]
  · simp only [appendNatAdd_eval]

/-- Interleave the two single-source challenge serializations into a bilateral column word. -/
def joinColumnIndex (P : def_pairing) (κ w : ℕ) :
    Fin (bilateralLength P κ 2 w 1) →
      Fin (mddhLength P κ .one 2 w 1 + mddhLength P κ .two 2 w 1) :=
  let left := Fin.castAdd (mddhLength P κ .two 2 w 1)
  let right := Fin.natAdd (mddhLength P κ .one 2 w 1)
  let D := P.descriptionLength κ
  Fin.addCases (left ∘ Fin.castAdd _)
    (Fin.addCases
      (Fin.addCases (left ∘ Fin.natAdd D ∘ Fin.castAdd _) (right ∘ Fin.natAdd D ∘ Fin.castAdd _))
      (Fin.addCases (left ∘ Fin.natAdd D ∘ Fin.natAdd _) (right ∘ Fin.natAdd D ∘ Fin.natAdd _)))

theorem joinColumnIndex_eval (P : def_pairing) (κ w : ℕ) (X : MDDHChallenge P κ 2 w 1) :
    bitsAppend (encodeMDDHChallenge P κ .one 2 w 1 X) (encodeMDDHChallenge P κ .two 2 w 1 X) ∘
        joinColumnIndex P κ w = encodeBilateralChallenge P κ 2 w 1 X := by
  simp only [joinColumnIndex, encodeMDDHChallenge, encodeBilateralChallenge, bilateralLength,
    mddhLength, SourceSide.groupSide]
  funext i
  cases i using Fin.addCases with
  | left j => simp [Function.comp_def]
  | right j =>
    cases j using Fin.addCases <;> rename_i k <;>
      cases k using Fin.addCases <;> simp [Function.comp_def]

end Obfuscation

end
