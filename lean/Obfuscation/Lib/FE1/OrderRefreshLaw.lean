module

public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderHonestComplete
import CslibFrontier.Probability.Product

/-!
Outside Lean: cslib-frontier's `PMF.pi_map` and `PMF.pi_bind_update`,
Mathlib's `PMF.bind_comm`, and Lean's `List.drop_of_length_le` and
finite function update equations.
Checks that resampling an independent current draw preserves the joint law
and that the deepest native readout is the view with the full prefix retained.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

private theorem map_update_pi {ι : Type} {α : ι → Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (i : ι) (v : α i) :
    (PMF.pi p).map (fun values => Function.update values i v) =
      PMF.pi (Function.update p i (PMF.pure v)) := by
  let replace := fun j (a : α j) => if h : i = j then h ▸ v else a
  have hfun (values : (j : ι) → α j) :
      (fun j => replace j (values j)) = Function.update values i v := by
    funext j
    by_cases e : i = j
    · subst j
      simp [replace]
    · simp [replace, e, Function.update_of_ne (Ne.symm e)]
  rw [← funext hfun, ← PMF.pi_map]
  apply congrArg PMF.pi
  funext j
  by_cases h : i = j
  · subst j
    simp only [replace, dite_true, Function.update_self]
    exact PMF.map_const (p i) v
  · simp only [replace, h, dite_false, Function.update_of_ne (Ne.symm h)]
    exact PMF.map_id _

/-- One independent coordinate may be resampled before applying a continuation. -/
theorem bind_pi_refresh {ι : Type} {α : ι → Type} {β : Type} [Fintype ι] [DecidableEq ι]
    [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (i : ι) (run : ((j : ι) → α j) → PMF β) :
    (PMF.pi p).bind run =
      (PMF.pi p).bind (fun values => (p i).bind (fun v => run (Function.update values i v))) := by
  rw [PMF.bind_comm]
  have one (v : α i) : (PMF.pi p).bind (fun values => run (Function.update values i v)) =
      (PMF.pi (Function.update p i (PMF.pure v))).bind run := by
    rw [← map_update_pi p i v, PMF.bind_map]
    rfl
  simp only [one]
  rw [← PMF.bind_bind, PMF.pi_bind_update]

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o n : ℕ} {S : SetupPlan C I o}

theorem finishOrderLevel_deepest (H : OrderHonestState S) (t : Fin C.levels)
    (last : C.levels ≤ t.val + 1) :
    H.finishOrderLevel (n := n) t (some (H.completeLevel t)) = PMF.pure H.sentView := by
  classical
  simp only [finishOrderLevel, Function.update_eq_self]
  unfold PublicPlan.simulateOrderSuffix
  rw [List.drop_of_length_le (by simpa using last)]
  simp only [List.foldlM_nil, pure, PMF.pure_map, sentView_completeLevel]

end OrderHonestState

end Obfuscation.FE1

end
