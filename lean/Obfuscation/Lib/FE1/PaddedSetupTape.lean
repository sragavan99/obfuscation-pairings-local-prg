module

public import Obfuscation.Defs.FE1.Padded
import Obfuscation.Lib.FE1.PublicWorkSetup
import Mathlib.Algebra.BigOperators.Fin

/-!
Checks that setup consumes exactly the public prefix and the scalar fields
of the selected plan, so a longer fixed-width tape has the same effect
after truncation. Outside Lean: cslib-frontier's `BitString.ofList_take`
and Mathlib's finite sum bounds.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem tapeWord_take_of_le (bits : List Bool) {width start cap : ℕ}
    (fit : start + width ≤ cap) :
    tapeWord width start (bits.take cap) = tapeWord width start bits := by
  unfold tapeWord
  rw [← BitString.ofList_take width, List.take_drop, List.take_take,
    Nat.min_eq_left fit, ← List.take_drop, BitString.ofList_take]

private theorem tapeWord_append_of_le (front back : List Bool) {width start : ℕ}
    (fit : start + width ≤ front.length) :
    tapeWord width start (front ++ back) = tapeWord width start front := by
  rw [← tapeWord_take_of_le (front ++ back) fit, List.take_left]

set_option maxHeartbeats 1500000 in
theorem prepareSetup_append_exactPrefix (valid : C.Valid)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (head : def_bits (C.setupPrefixWidth I))
    (tail : List Bool) :
    prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head ++ tail) =
      prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head) := by
  have hIndex : 0 + C.indexTapeWidth I ≤ (List.ofFn head).length := by
    rw [Nat.zero_add, List.length_ofFn, Configuration.setupPrefixWidth]
    exact Nat.le_add_right ..
  have hGroups (t : Fin C.levels) :
      C.indexTapeWidth I + t.val * C.groupTapeWidth I + C.groupTapeWidth I ≤ (List.ofFn head).length := by
    have bound := Nat.mul_le_mul_right (C.groupTapeWidth I) (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at bound
    rw [List.length_ofFn, Configuration.setupPrefixWidth]
    omega
  have hGroupBits :
      (fun t : Fin C.levels => tapeWord (C.groupTapeWidth I)
        (C.indexTapeWidth I + t.val * C.groupTapeWidth I) (List.ofFn head ++ tail)) =
      (fun t : Fin C.levels => tapeWord (C.groupTapeWidth I)
        (C.indexTapeWidth I + t.val * C.groupTapeWidth I) (List.ofFn head)) :=
    funext fun t => tapeWord_append_of_le _ _ (hGroups t)
  simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code, bind,
    Option.bind_some, dite_eq_left f.property, dite_eq_left (C.levels_pos valid)]
  rw [tapeWord_append_of_le _ _ hIndex, hGroupBits]

theorem SetupPlan.levelTapeEnd_le (S : SetupPlan C I o) (t : Fin C.levels) :
    S.levelTapeStart t + S.levelTapeWidth t ≤ S.tailWidth := by
  unfold SetupPlan.levelTapeStart SetupPlan.tailWidth
  have hLe : (∑ s : Fin C.levels, ((if s < t then S.levelTapeWidth s else 0) +
      (if s = t then S.levelTapeWidth s else 0))) ≤ ∑ s : Fin C.levels, S.levelTapeWidth s := by
    apply Finset.sum_le_sum
    intro s _
    by_cases same : s = t
    · subst s
      simp
    · by_cases earlier : s < t <;> simp [same, earlier]
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hLe

private theorem rowAddress_lt {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.val * n + j.val < m * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have hj := j.isLt
  omega

set_option maxHeartbeats 1500000 in
theorem SetupPlan.setupTape_take (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool) :
    S.setupTape t (tail.take S.tailWidth) = S.setupTape t tail := by
  let u := S.plan.firstWidth t
  let v := S.plan.secondWidth t
  let ell := C.scalarTapeWidth I
  have hDraw (n : ℕ) (hn : n < 6 + 2 * u + 2 * v + 3 * (2 * v + 2 * u)) :
      tapeWord ell (S.levelTapeStart t + n * ell) (tail.take S.tailWidth) =
        tapeWord ell (S.levelTapeStart t + n * ell) tail := by
    apply tapeWord_take_of_le
    have spend := Nat.mul_le_mul_right ell (Nat.succ_le_of_lt hn)
    rw [Nat.succ_mul] at spend
    have finish := S.levelTapeEnd_le t
    change S.levelTapeStart t + (6 + 2 * u + 2 * v + 3 * (2 * v + 2 * u)) * ell ≤
      S.tailWidth at finish
    omega
  dsimp only [SetupPlan.setupTape]
  apply (QuadSetupTape.mk.injEq ..).mpr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> congr 1
  · exact hDraw _ (by have h := rowAddress_lt i j; omega)
  · exact hDraw _ (by have h := rowAddress_lt i j; omega)
  · exact hDraw _ (by have h := rowAddress_lt i j; omega)
  · exact hDraw _ (by
      have h := rowAddress_lt i
        (quadStackIndexEquiv (S.plan.firstWidth t) (S.plan.secondWidth t) j)
      dsimp only [u, v]
      omega)

theorem SetupPlan.issue_take (S : SetupPlan C I o) (tail : List Bool) :
    S.issue (tail.take S.tailWidth) = S.issue tail := by
  have hMaster : (fun t => S.quadMaster t (tail.take S.tailWidth)) = fun t => S.quadMaster t tail := by
    funext t
    unfold SetupPlan.quadMaster
    rw [S.setupTape_take t tail]
  unfold SetupPlan.issue
  rw [hMaster]

end Obfuscation.FE1

end
