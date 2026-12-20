module

public import Obfuscation.Lib.FE1.OrderDescentCoefficientWidth
public import Obfuscation.Defs.FE1.PublicPlan
import Obfuscation.Lib.Bilinear.Floors
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
Checks a uniform width for the fixed integer coefficients at every selector level.
Outside Lean: Mathlib's `Int.natAbs_sum_le`, `Int.natAbs_mul`, `Int.natAbs_pow`,
`Finset.card_le_univ`, `Nat.clog_le_of_le_pow` and finite sum and power laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

private theorem natAbs_sum_le_card {A : Type} (s : Finset A) (f : A → ℤ) (cap : ℕ)
    (bounds : ∀ i ∈ s, (f i).natAbs ≤ cap) :
    (∑ i ∈ s, f i).natAbs ≤ s.card * cap := by
  exact (Int.natAbs_sum_le s f).trans ((Finset.sum_le_sum bounds).trans_eq (by simp))

private def selectorReadoutWidth (k M pBits : ℕ) : ℕ :=
  k * (M ^ 2 + 1) + 4 * pBits + M ^ 2

private theorem selectorWeightedCoefficient_natAbs_le
    {k M m pBits roots n₁ n₂ : ℕ} (F : def_pairing) (κ : ℕ)
    (s : Schedule k) (ν : Step k) (a : Addresses k M m) (sh : Shape M)
    (address : ForestAddress roots pBits) (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (lookup : ForestAddress roots pBits → List ℕ → Matrix (Fin n₁) (Fin n₂) ℤ)
    (hLookup : ∀ address code i j, (lookup address code i j).natAbs ≤ 2 ^ (k * (M ^ 2 + 1)))
    (hM : 0 < M) (hA : s.Admissible)
    (slot : SelectorOutputSlot F κ (s.r M ν) (SelectorNodeGrid s ν a sh)
      (SelectorNodeMatching M s ν)) (inner : Fin 2) (i : Fin n₁) (j : Fin n₂) :
    (selectorWeightedCoefficient F κ s ν a sh address hdiv lookup slot inner i j).natAbs ≤
      2 ^ selectorReadoutWidth k M pBits := by
  obtain ⟨pair, guess, bit, out⟩ := slot
  let E := k * (M ^ 2 + 1)
  let invocation := (selectorInvocationEquiv F κ (s.r M ν)) (guess, bit, out, inner)
  let cellValue (s₁ s₂ : Fin pBits) (cell : GridCell (s.B M ν.round)) :=
    (weightedCell s ν a sh hdiv pair.1 cell).elim 0 fun target =>
      lookup (address.child (.weighted invocation.val s₁ s₂)) target.code i j
  have hCell (s₁ s₂ : Fin pBits) (cell : GridCell (s.B M ν.round)) :
      (cellValue s₁ s₂ cell).natAbs ≤ 2 ^ E := by
    unfold cellValue
    cases weightedCell s ν a sh hdiv pair.1 cell with
    | none => exact Nat.zero_le _
    | some target => exact hLookup ..
  have hCard : pair.2.val.card ≤ M ^ 2 := calc
    _ ≤ Fintype.card (GridCell (s.B M ν.round)) := Finset.card_le_univ _
    _ = (s.B M ν.round) ^ 2 := by simp [GridCell, pow_two]
    _ ≤ _ := Nat.pow_le_pow_left (schedule_width_le_rows s hM hA ν.round) _
  have hCells (s₁ s₂ : Fin pBits) :
      (∑ cell ∈ pair.2.val, cellValue s₁ s₂ cell).natAbs ≤ M ^ 2 * 2 ^ E :=
    (natAbs_sum_le_card pair.2.val _ _ (fun cell _ => hCell s₁ s₂ cell)).trans
      (Nat.mul_le_mul_right _ hCard)
  let term (s₁ s₂ : Fin pBits) :=
    (2 : ℤ) ^ (s₁.val + s₂.val) * ∑ cell ∈ pair.2.val, cellValue s₁ s₂ cell
  let termBound := (2 : ℕ) ^ (2 * pBits) * (M ^ 2 * 2 ^ E)
  have hTerm (s₁ s₂ : Fin pBits) : (term s₁ s₂).natAbs ≤ termBound := by
    unfold term termBound
    rw [Int.natAbs_mul, Int.natAbs_pow]
    change (2 : ℕ) ^ (s₁.val + s₂.val) * _ ≤ _
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (hCells s₁ s₂)
  have hInner (s₁ : Fin pBits) :
      (∑ s₂ : Fin pBits, term s₁ s₂).natAbs ≤ pBits * termBound := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      natAbs_sum_le_card Finset.univ _ termBound (fun s₂ _ => hTerm s₁ s₂)
  have hOuter : (∑ s₁ : Fin pBits, ∑ s₂ : Fin pBits, term s₁ s₂).natAbs ≤ pBits * (pBits * termBound) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      natAbs_sum_le_card Finset.univ _ _ (fun s₁ _ => hInner s₁)
  refine hOuter.trans ?_
  dsimp only [termBound]
  calc
    _ ≤ (2 : ℕ) ^ pBits * (2 ^ pBits * (2 ^ (2 * pBits) * (2 ^ (M ^ 2) * 2 ^ E))) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)))
    _ = _ := by
      simp only [← pow_add, selectorReadoutWidth, E]
      congr 1
      omega

private theorem selectorCorrection_natAbs_le {F : def_pairing} {κ r : ℕ} {G T : Type}
    [DecidableEq G] [DecidableEq T] (output : SelectorOutputSlot F κ r G T)
    (x : SelectorLeftSlot F κ r G T) (y : SelectorRightSlot F κ r G T) :
    (selectorCorrection output x y).natAbs ≤ 2 * (digitBase r + 1) + 1 := by
  obtain ⟨pair, guess, bit, out⟩ := output
  unfold selectorCorrection
  dsimp only
  apply (Int.natAbs_add_le ..).trans
  apply Nat.add_le_add
  · refine (natAbs_sum_le_card Finset.univ _ (digitBase r + 1) (fun inner _ => ?_)).trans_eq ?_
    · apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add
      · split <;> simp
      · split <;> decide
    · simp
  · split
    · split
      · decide
      · split <;> decide
      · split <;> decide
    · decide

private theorem selectorColumn_natAbs_le {F : def_pairing} {κ r n₁ n₂ : ℕ} {G T : Type}
    [DecidableEq G] [DecidableEq T] (output : SelectorOutputSlot F κ r G T)
    (child : Fin 2 → Matrix (Fin n₁) (Fin n₂) ℤ)
    (left : Fin n₁ → Option (SelectorLeftSlot F κ r G T))
    (right : Fin n₂ → Option (SelectorRightSlot F κ r G T))
    (i : Fin n₁ × Fin n₂) (cap : ℕ) (hChild : ∀ inner, (child inner i.1 i.2).natAbs ≤ cap) :
    (selectorColumn child left right output i).natAbs ≤ 2 * cap + (2 * (digitBase r + 1) + 1) := by
  refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ ?_)
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      natAbs_sum_le_card Finset.univ (fun inner => child inner i.1 i.2) cap (fun inner _ => hChild inner)
  · cases hl : left i.1 with
    | none =>
      simp
    | some x =>
      cases hr : right i.2 with
      | none => simp
      | some y => simpa only [hl, hr, Option.bind_some, Option.map_some, Option.getD_some] using
          selectorCorrection_natAbs_le output x y

def selectorOrderFormWidth (C : Configuration) (I : Instance) : ℕ :=
  C.levels * ((C.matrixSide I) ^ 2 + 1) + 4 * C.orderBits I + (C.matrixSide I) ^ 2 + C.matrixSide I + 4

theorem PublicPlan.selectionCoefficient_fits {C : Configuration} {I : Instance}
    (P : PublicPlan C I) (t : Fin C.levels) (q : Fin (P.columns t))
    (i : Fin (P.firstWidth t) × Fin (P.secondWidth t)) :
    (P.selectionCoefficient t q i).natAbs < 2 ^ selectorOrderFormWidth C I := by
  unfold selectionCoefficient
  dsimp only
  cases (P.instructions.incoming t).find? (fun S =>
      S.columnStart ≤ q.val && q.val < S.columnStart + (S.outputOrder C.pairing (C.groupIndex I)).length) with
  | none => exact Nat.two_pow_pos _
  | some S =>
    dsimp only [Option.elim]
    cases (P.descent.selectionNodes (t.val - 1)).find? (fun node => node.1.val == S.node) with
    | none => exact Nat.two_pow_pos _
    | some node =>
      dsimp only [Option.elim]
      cases (selectorOutputOrder C.pairing (C.groupIndex I) (P.descent.schedule.r (C.matrixSide I) node.2)
          (P.descent.grids node) (P.descent.matchings node))[q.val - S.columnStart]? with
      | none => exact Nat.two_pow_pos _
      | some slot =>
        dsimp only [Option.elim]
        let D := P.descent
        let F := C.pairing
        let κ := C.groupIndex I
        let shape := D.nodeAt node
        let hdiv := D.schedule.B_dvd_of_admissible (C.matrixSide I) D.rowsPos D.admissible node.2
        let read := fun addr code => selectorExtendCoefficient (n₁ := P.firstWidth t) (n₂ := P.secondWidth t)
          (descentLevelCoefficient D.schedule D.addresses D.forestShapes t.val addr code)
        let left := selectorSegmentSlots (n := P.firstWidth t) S.firstStart
          (selectorLeftOrder F κ (D.schedule.r (C.matrixSide I) node.2) (D.grids node) (D.matchings node))
        let right := selectorSegmentSlots (n := P.secondWidth t) S.secondStart
          (selectorRightOrder F κ (D.schedule.r (C.matrixSide I) node.2) (D.grids node) (D.matchings node))
        let M := C.matrixSide I
        let W := selectorReadoutWidth C.levels M (C.orderBits I)
        have hLookup (addr code i₁ i₂) :
            (read addr code i₁ i₂).natAbs ≤ 2 ^ (C.levels * (M ^ 2 + 1)) := by
          unfold read selectorExtendCoefficient
          split
          · exact descentLevelCoefficient_natAbs_le D.schedule D.addresses D.rowsPos D.admissible ..
          · exact Nat.zero_le _
        have h := selectorColumn_natAbs_le slot
          (selectorWeightedCoefficient F κ D.schedule node.2 (D.nodeAddresses node) shape.shape
            shape.address hdiv read slot) left right i (2 ^ W) (fun inner =>
              selectorWeightedCoefficient_natAbs_le F κ D.schedule node.2
                (D.nodeAddresses node) shape.shape shape.address hdiv read hLookup D.rowsPos D.admissible
                slot inner i.1 i.2)
        refine h.trans_lt ?_
        let r := D.schedule.r M node.2
        have hr : r ≤ M := D.schedule.r_le D.rowsPos D.admissible node.2
        have hdigit : digitBase r ≤ 2 ^ (M + 1) := by
          unfold digitBase digitExponent
          apply Nat.pow_le_pow_right (by decide)
          apply Nat.clog_le_of_le_pow
          exact (Nat.succ_le_succ hr).trans
            (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
        let B := 2 ^ (W + M + 1)
        have hW : 2 ^ W ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
        have hM : 2 ^ (M + 1) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
        have hTwo : 1 ≤ B := Nat.two_pow_pos _
        change 2 * 2 ^ W + (2 * (digitBase r + 1) + 1) < 2 ^ (W + M + 4)
        rw [show W + M + 4 = (W + M + 1) + 3 by omega, pow_add]
        change _ < B * 8
        omega

end Obfuscation.FE1

end
