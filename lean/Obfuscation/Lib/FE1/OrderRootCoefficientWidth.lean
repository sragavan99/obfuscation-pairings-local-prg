module

public import Obfuscation.Lib.FE1.OrderDescentCoefficientWidth
public import Obfuscation.Defs.FE1.PublicPlan
import Mathlib.Tactic.Ring

/-!
Checks a uniform width for all fixed integer coefficients at the root level.
Outside Lean: Mathlib's `Int.natAbs_mul`, `Int.natAbs_sum_le`, `ZMod.val_lt`,
finite sums over Boolean words and the natural power laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling OpenPower Sharing

namespace DescentPlan

theorem rootCoefficients_natAbs_le {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (root : Fin roots) (cell : Fin M × Fin M) (i : Fin (D.rawFirstCount 0)) (j : Fin (D.rawSecondCount 0)) :
    (D.rootCoefficients root cell i j).natAbs ≤ 2 ^ (k * (M ^ 2 + 1)) := by
  by_cases direct : D.direct = true
  · have hm : D.rootCoefficients root cell = (fun l r =>
        if l.val = 0 ∧ r.val = root.val * M ^ 2 + cell.1.val * M + cell.2.val then 1 else 0) := by
      unfold rootCoefficients
      exact dite_eq_left direct
    rw [hm]
    dsimp only
    split <;> first | exact Nat.zero_le _ | exact Nat.two_pow_pos _
  · let width := D.schedule.B M (firstRound D.roundsPos)
    let code := [0, cell.2.val / width, cell.1.val, cell.2.val % width]
    have hm : D.rootCoefficients root cell = fun l r =>
        descentLevelCoefficient D.schedule D.addresses D.forestShapes 0 ⟨root, []⟩ code
          (Fin.cast (by simp [rawFirstCount, direct, levelLayout]) l)
          (Fin.cast (by simp [rawSecondCount, direct, levelLayout, levelAddresses]) r) := by
      unfold rootCoefficients
      exact dite_eq_right direct
    rw [hm]
    dsimp only
    exact descentLevelCoefficient_natAbs_le D.schedule D.addresses D.rowsPos D.admissible ..

theorem paddedRootCoefficients_natAbs_le {m pBits arity q ellP W h S₀ : ℕ}
    (D : DescentPlan (6 * arity) (Routing.M q) m (rootCount q ellP W h S₀ arity) pBits)
    (root : Fin (rootCount q ellP W h S₀ arity)) (cell : Fin (Routing.M q) × Fin (Routing.M q))
    (i : Fin (max 3 (D.rawFirstCount 0)) × Fin (max 3 (D.rawSecondCount 0))) :
    (D.paddedRootCoefficients root cell i).natAbs ≤ 2 ^ ((6 * arity) * ((Routing.M q) ^ 2 + 1)) := by
  obtain ⟨i, j⟩ := i
  unfold paddedRootCoefficients selectorExtendCoefficient
  dsimp only
  split
  · exact D.rootCoefficients_natAbs_le root cell ..
  · exact Nat.zero_le _

end DescentPlan

private theorem natAbs_sum_le_card {A : Type} (s : Finset A) (f : A → ℤ) (cap : ℕ)
    (bounds : ∀ i ∈ s, (f i).natAbs ≤ cap) :
    (∑ i ∈ s, f i).natAbs ≤ s.card * cap := by
  exact (Int.natAbs_sum_le s f).trans ((Finset.sum_le_sum bounds).trans_eq (by simp))

private theorem card_rootPattern (arity : ℕ) : Fintype.card (RootPattern arity) = 2 ^ (6 * arity) := by
  simp [RootPattern, def_bits]

private theorem rootColumn_natAbs_le {q ellP W h S₀ XLen arity nG n₁ n₂ : ℕ}
    (data : Sharing.SharingPublic q ellP W h S₀ XLen) (rows : PrefixRows q (h + 1) nG)
    (coeff : PatternCoefficients q ellP W h S₀ arity n₁ n₂)
    (cap : ℕ) (bound : ∀ root cell i, (coeff root cell i).natAbs ≤ cap)
    (col : RootColumnIndex q ellP W h S₀) (i : Fin (((h + 1) * XLen + 1) * n₁) × Fin n₂) :
    (rootColumn data rows coeff col i).natAbs ≤
      (2 + (h + 1) * maskWidth ellP W * (2 ^ maskWidth ellP W)) * 2 ^ (6 * arity) * cap := by
  let block := (finProdFinEquiv.symm i.1).1
  let a := (finProdFinEquiv.symm i.1).2
  let contribution (template : Sharing.Template q ellP W h S₀) (pattern : RootPattern arity)
      (beta : Bool) :=
    patternValue data rows col.1 template pattern beta *
      coeff (rootOrdinal _ _ _ _ _ _ (template, pattern)) col.1 (a, i.2)
  have hContrib (template) (pattern) (beta) : (contribution template pattern beta).natAbs ≤ cap := by
    unfold contribution
    rw [Int.natAbs_mul]
    have hVal : (patternValue data rows col.1 template pattern beta).natAbs ≤ 1 := by
      have bit_bound (b : ZMod 2) : ((b.val : ℤ).natAbs) ≤ 1 := by
        rw [Int.natAbs_natCast]
        exact Nat.le_of_lt_succ (ZMod.val_lt b)
      exact bit_bound _
    exact (Nat.mul_le_mul hVal (bound ..)).trans_eq (Nat.one_mul _)
  have hPattern (template) (beta) :
      (∑ pattern : RootPattern arity, contribution template pattern beta).natAbs ≤ 2 ^ (6 * arity) * cap := by
    simpa only [Finset.card_univ, card_rootPattern] using
      natAbs_sum_le_card Finset.univ _ cap (fun i _ => hContrib template i beta)
  unfold rootColumn
  dsimp only
  split
  · rename_i emission hCol
    split
    · calc
        _ ≤ 2 ^ (6 * arity) * cap := hPattern (.inl emission) false
        _ = 1 * 2 ^ (6 * arity) * cap := by rw [Nat.one_mul]
        _ ≤ _ := by gcongr; omega
    · split
      · have h := natAbs_sum_le_card Finset.univ
          (fun p : RootPattern arity => contribution (.inl emission) p true - contribution (.inl emission) p false)
          (cap + cap) (fun p _ => (Int.natAbs_sub_le ..).trans
            (Nat.add_le_add (hContrib (.inl emission) p true) (hContrib (.inl emission) p false)))
        simp only [Finset.card_univ, card_rootPattern] at h
        refine h.trans ?_
        calc
          _ = 2 * 2 ^ (6 * arity) * cap := by ring
          _ ≤ _ := by gcongr; omega
      · exact Nat.zero_le _
  · rename_i scalar hCol
    split
    · let L := maskWidth ellP W
      have hMask (u : Fin (h + 1)) (j : Fin L) :
          ((2 : ℤ) ^ j.val * ∑ p : RootPattern arity,
            contribution (.inr (u, maskType scalar j)) p false).natAbs ≤ (2 ^ L) * (2 ^ (6 * arity) * cap) := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        change (2 : ℕ) ^ j.val * _ ≤ _
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) j.isLt.le)
          (hPattern (.inr (u, maskType scalar j)) false)
      have hMaskSum (u : Fin (h + 1)) :
          (∑ j : Fin L, (2 : ℤ) ^ j.val * ∑ p : RootPattern arity,
            contribution (.inr (u, maskType scalar j)) p false).natAbs ≤
              L * ((2 ^ L) * (2 ^ (6 * arity) * cap)) := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          natAbs_sum_le_card Finset.univ _ _ (fun j _ => hMask u j)
      refine (natAbs_sum_le_card Finset.univ _ _ (fun u _ => hMaskSum u)).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc
        _ = ((h + 1) * L * (2 ^ L)) * 2 ^ (6 * arity) * cap := by ring
        _ ≤ _ := by
          dsimp only [L]
          gcongr
          exact Nat.le_add_left _ _
    · exact Nat.zero_le _

/-- A polynomial in public parameters bounding the bit width of the integer forms. -/
def rootOrderFormWidth (C : Configuration) (I : Instance) : ℕ :=
  (6 * C.generator.arity) * ((Routing.M (C.gridLog I)) ^ 2 + 1) +
    6 * C.generator.arity + C.shares I + 2 * maskWidth (C.scalarTapeWidth I) (C.groupW I) + 3

theorem PublicPlan.rootOrderForm_fits {C : Configuration} {I : Instance} (P : PublicPlan C I)
    (rows : C.Rows I) (data : SharingData (C := C) (I := I)) (hk : 0 < C.levels)
    (col : Fin (P.columns ⟨0, hk⟩)) (i : Fin (P.firstWidth ⟨0, hk⟩) × Fin (P.secondWidth ⟨0, hk⟩)) :
    (P.coefficient rows data ⟨0, hk⟩ col i).natAbs < 2 ^ rootOrderFormWidth C I := by
  let L := maskWidth (C.scalarTapeWidth I) (C.groupW I)
  let R := (6 * C.generator.arity) * ((Routing.M (C.gridLog I)) ^ 2 + 1)
  let S := C.shares I
  let A := 6 * C.generator.arity
  have hPos : 2 ≤ (2 : ℕ) ^ (S + 2 * L) := by
    unfold S Configuration.shares
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 1 ≤ C.sharingIndex I + 1 + 2 * L by omega)
    simpa only [pow_one] using h
  have hTerm : S * L * 2 ^ L ≤ (2 : ℕ) ^ (S + 2 * L) := calc
    _ ≤ (2 : ℕ) ^ S * (2 : ℕ) ^ L * (2 : ℕ) ^ L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    _ = _ := by rw [two_mul, pow_add, pow_add]; ring
  have hCap : 2 + S * L * 2 ^ L ≤ (2 : ℕ) ^ (S + 2 * L + 1) := by
    rw [pow_succ (2 : ℕ) (S + 2 * L)]
    omega
  obtain ⟨i, j⟩ := i
  unfold coefficient
  simp only [ite_true]
  split
  · rename_i colFit
    unfold selectorExtendCoefficient
    dsimp only
    split
    · refine (rootColumn_natAbs_le data rows P.descent.paddedRootCoefficients (2 ^ R)
        P.descent.paddedRootCoefficients_natAbs_le ..).trans_lt ?_
      change (2 + S * L * 2 ^ L) * 2 ^ A * 2 ^ R < 2 ^ (R + A + S + 2 * L + 3)
      calc
        _ ≤ (2 : ℕ) ^ (S + 2 * L + 1) * 2 ^ A * 2 ^ R := by gcongr
        _ = (2 : ℕ) ^ (R + A + S + 2 * L + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
    · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _

end Obfuscation.FE1

end
