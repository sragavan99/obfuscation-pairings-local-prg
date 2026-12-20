module

public import Obfuscation.Lib.FE1.SelectiveSelectorRowCircuit
public import Obfuscation.Lib.FE1.OrderSelectorEntries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Checks the repaired scalar entries of the two native selector lists with a live
receiving description and fixed earlier data and tape words.
Outside Lean: Mathlib.LinearAlgebra.Matrix.Determinant.Basic (`Matrix.det_fin_two`),
Mathlib's `Matrix.one_apply`, `Fin.forall_fin_two`, and its scalar cast laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {α : Type} {n κ r ell : ℕ} {F : def_pairing} {src : α → def_bits n} {G M : Type}

namespace SelectorHonestCircuit

private theorem draw (K : QuadProcessor F κ src) {width : ℕ} (raw : def_bits width) :
    K.ScalarComputes (fun x => modPDraw (p := F.order κ (K.desc x)) raw) (SelectorRowCircuit.drawCharge F κ width) :=
  K.scalarWord (QuadComputes.const raw)

private theorem digit (K : QuadProcessor F κ src) (d : SelectorDigit r) :
    K.ScalarComputes (fun x => (d.val : K.Scalar x)) (SelectorRowCircuit.drawCharge F κ (digitExponent r)) := by
  apply (draw K (pairingNatWord (digitExponent r) d.val)).eq_output
  intro x
  simp only [modPDraw, natWord_value d.isLt]

private theorem constantBit (K : QuadProcessor F κ src) (b : Bool) :
    K.ScalarComputes (fun x => (selectorBitValue b : K.Scalar x)) (quadProcessorUnit F κ) := by
  cases b
  · exact K.scalarZero.budget (Nat.zero_le _)
  · exact K.scalarOne

/-- Cost for one matrix entry, including the live determinant and the conditional repair. -/
def matrixCost (F : def_pairing) (κ ell : ℕ) : ℕ :=
  5 * SelectorRowCircuit.drawCharge F κ ell + 5 * quadProcessorUnit F κ + 4 * F.scalarLength κ

/-- Cost for one column entry, including both zero tests and the conditional repair. -/
def columnCost (F : def_pairing) (κ ell : ℕ) : ℕ :=
  3 * SelectorRowCircuit.drawCharge F κ ell + 3 * quadProcessorUnit F κ + 4 + 4 * F.scalarLength κ

/-- The zero-determinant repair keeps the description live when it selects an entry. -/
theorem matrix (K : QuadProcessor F κ src) (raw : Matrix (Fin 2) (Fin 2) (def_bits ell)) (i j : Fin 2) :
    K.ScalarComputes (fun x => repairSelectorMatrix (fun a b => modPDraw (p := F.order κ (K.desc x)) (raw a b)) i j)
      (matrixCost F κ ell) := by
  let mat (_x : α) : Matrix (Fin 2) (Fin 2) (K.Scalar _x) := fun a b => modPDraw (raw a b)
  have hdet : K.ScalarComputes (fun x => (mat x).det) (4 * SelectorRowCircuit.drawCharge F κ ell + 3 * quadProcessorUnit F κ) := by
    have h := K.scalarSub (K.scalarMul (draw K (raw 0 0)) (draw K (raw 1 1)))
      (K.scalarMul (draw K (raw 0 1)) (draw K (raw 1 0)))
    refine (h.eq_output ?_).budget ?_
    · intro x
      exact congrArg (F.encodeScalar κ (K.desc x)) (Matrix.det_fin_two (mat x)).symm
    · omega
  have h := (K.isZero hdet).mux (constantBit K (decide (i = j))) (draw K (raw i j))
  refine (h.eq_output ?_).budget ?_
  · intro x
    by_cases hz : (mat x).det = 0
    · have hOne : selectorBitValue (R := K.Scalar x) (decide (i = j)) = (1 : Matrix (Fin 2) (Fin 2) (K.Scalar x)) i j := by
        by_cases hi : i = j <;> simp [hi, selectorBitValue, Matrix.one_apply]
      rw [decide_eq_true hz, ite_eq_left rfl]
      change F.encodeScalar κ (K.desc x) (selectorBitValue (decide (i = j))) =
        F.encodeScalar κ (K.desc x) (repairSelectorMatrix (mat x) i j)
      rw [hOne, repairSelectorMatrix, ite_eq_left hz]
    · rw [decide_eq_false hz, ite_eq_right (by decide)]
      change F.encodeScalar κ (K.desc x) (mat x i j) = F.encodeScalar κ (K.desc x) (repairSelectorMatrix (mat x) i j)
      rw [repairSelectorMatrix, ite_eq_right hz]
  · unfold matrixCost
    omega

/-- Both entries must be zero before a column is replaced by the first unit vector. -/
theorem column (K : QuadProcessor F κ src) (raw : Fin 2 → def_bits ell) (i : Fin 2) :
    K.ScalarComputes (fun x => repairSelectorColumn (fun a => modPDraw (p := F.order κ (K.desc x)) (raw a)) i) (columnCost F κ ell) := by
  let col (x : α) (a : Fin 2) : K.Scalar x := modPDraw (raw a)
  have test : QuadComputes src (fun x (_ : Fin 1) => decide (col x = 0)) (2 * SelectorRowCircuit.drawCharge F κ ell + 2 * quadProcessorUnit F κ + 4) := by
    have h := (K.isZero (draw K (raw 0))).mux (K.isZero (draw K (raw 1))) QuadComputes.zero
    refine (h.eq_output ?_).budget ?_
    · intro x
      funext j
      have hzero : col x = 0 ↔ col x 0 = 0 ∧ col x 1 = 0 := by
        simp only [funext_iff, Pi.zero_apply, Fin.forall_fin_two]
      simp only [apply_ite (fun f : def_bits 1 => f j)]
      change (if decide (col x 0 = 0) then decide (col x 1 = 0) else false) = decide (col x = 0)
      rw [decide_eq_decide.mpr hzero, Bool.decide_and]
      cases decide (col x 0 = 0) <;> rfl
    · omega
  have h := test.mux (constantBit K (decide (i = 0))) (draw K (raw i))
  refine (h.eq_output ?_).budget ?_
  · intro x
    by_cases hz : col x = 0
    · rw [decide_eq_true hz, ite_eq_left rfl]
      change F.encodeScalar κ (K.desc x) (selectorBitValue (decide (i = 0))) =
        F.encodeScalar κ (K.desc x) (repairSelectorColumn (col x) i)
      rw [repairSelectorColumn, ite_eq_left hz]
      by_cases hi : i = 0 <;> simp [hi, selectorBitValue]
    · rw [decide_eq_false hz, ite_eq_right (by decide)]
      change F.encodeScalar κ (K.desc x) (col x i) = F.encodeScalar κ (K.desc x) (repairSelectorColumn (col x) i)
      rw [repairSelectorColumn, ite_eq_right hz]
  · unfold columnCost
    omega

/-- Cost of an appended scalar in either native list. -/
def listEntryCost (F : def_pairing) (κ r ell : ℕ) : ℕ :=
  matrixCost F κ ell + columnCost F κ ell + SelectorRowCircuit.drawCharge F κ (digitExponent r) +
    quadProcessorUnit F κ

/-- The left list uses repaired grid weights and the high share from the fixed old group. -/
theorem left (K : QuadProcessor F κ src) (old : F.Desc κ) (words : SelectorDrawWords F κ r ell G M)
    (base : G × M → QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old)
    (slot : SelectorLeftSlot F κ r G M) :
    K.ScalarComputes (fun x => selectorLeftValue (words.toCoins old (K.desc x)) base row slot)
      (listEntryCost F κ r ell) := by
  cases slot with
  | one => exact K.scalarOne.budget (Nat.le_add_left _ _)
  | matrix pair guess bit out inner shifted =>
    have hmat := matrix K (words.matrix bit pair.1 guess) out inner
    cases shifted
    · exact hmat.budget (by unfold listEntryCost; omega)
    · exact (K.scalarMul (digit K (xorSelectorDigit guess (words.decodedShifts pair).1)) hmat).budget
        (by unfold listEntryCost; omega)
  | payload pair guess i =>
    let b := selectorWrittenHigh (words.toCoins old old) (base pair) row pair guess i
    exact (constantBit K b).budget (Nat.le_add_left _ _)

/-- The right list uses repaired matching weights and the low share from the fixed old group. -/
theorem right (K : QuadProcessor F κ src) (old : F.Desc κ) (words : SelectorDrawWords F κ r ell G M)
    (row : Fin 2 → F.Scalar κ old) (slot : SelectorRightSlot F κ r G M) :
    K.ScalarComputes (fun x => selectorRightValue (words.toCoins old (K.desc x)) row slot)
      (listEntryCost F κ r ell) := by
  cases slot with
  | one => exact K.scalarOne.budget (Nat.le_add_left _ _)
  | column pair guess bit inner shifted =>
    have hcol := column K (words.column bit pair.2 guess) inner
    cases shifted
    · exact hcol.budget (by unfold listEntryCost; omega)
    · exact (K.scalarMul (digit K (xorSelectorDigit guess (words.decodedShifts pair).2)) hcol).budget
        (by unfold listEntryCost; omega)
  | payload pair guess i =>
    let b := selectorWrittenLow (words.toCoins old old) row pair guess i
    exact (constantBit K b).budget (Nat.le_add_left _ _)

end SelectorHonestCircuit

end Obfuscation.FE1

end
