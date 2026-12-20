module

public import Obfuscation.Statements.lem_bilateral_width
public import Obfuscation.Lib.TrackC.BilateralWidthCircuit
import Mathlib.Tactic.NormNum

/-!
Outside Lean: `Mathlib.Algebra.Field.Basic` (`add_div`),
`Mathlib.Tactic.NormNum` (`norm_num`), and `CslibFrontier.Crypto.Game`
(`Game.advantage_triangle`, `Game.advantage_comm`, `Game.advantage_bind_le_of_support`). The exact-width
transport, rank charges, serialization and projections are from TrackC's
`BilateralWidthCircuit` and its imports.
-/

@[expose] public section

namespace Obfuscation

open Cslib.Crypto Cslib.Circuits
open scoped NNReal

private theorem indist_widthTransport (P : def_pairing) (κ w t : ℕ) (eps : ℝ≥0)
    {n o : ℕ} (encodeThree : MDDHChallenge P κ 2 3 1 → def_bits n)
    (encodeWide : MDDHChallenge P κ 2 w 1 → def_bits o)
    (reduce : WidthCoins P κ w → def_circuit n o)
    (hsize : ∀ coin, circuitSize (reduce coin) ≤ c_bilateral_width P κ w)
    (heval : ∀ coin X, evalCircuit (reduce coin) (encodeThree X) =
      encodeWide (widthTransport X (widthCoinMatrix P κ w X.desc coin)))
    (h : def_indist (t + c_bilateral_width P κ w) eps
      ((mddhSample P κ 2 3 1 (uniformMDDHBase P κ 2 3) true).map encodeThree)
      ((mddhSample P κ 2 3 1 (uniformMDDHBase P κ 2 3) false).map encodeThree)) :
    def_indist t (eps + quadWidthSlack P κ)
      ((mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) true).map encodeWide)
      ((mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) false).map encodeWide) := by
  intro D hD
  let observe (X : MDDHChallenge P κ 2 w 1) : Bool := evalCircuit D (encodeWide X) 0
  let T (b : Bool) : Game := ((widthTransportLaw P κ w b).map observe)
  let W (b : Bool) : Game :=
    ((mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) b).map observe)
  have htrue : Game.advantage (W true) (T true) ≤ quadSingularSlack P κ := by
    rw [Game.advantage_comm]
    exact widthTransportLaw_advantage P κ w true observe
  have hfalse : Game.advantage (T false) (W false) ≤ quadSingularSlack P κ :=
    widthTransportLaw_advantage P κ w false observe
  have hmid : Game.advantage (T true) (T false) ≤ eps := by
    unfold T
    rw [widthTransportLaw_eq_coin_bind, widthTransportLaw_eq_coin_bind]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    apply Game.advantage_bind_le_of_support
    intro coin _
    have hcomp : def_test (t + c_bilateral_width P κ w) (D.comp (reduce coin)) :=
      (circuitSize_comp_le D (reduce coin)).trans (Nat.add_le_add hD (hsize coin))
    simpa only [def_adv, testGame, PMF.map_comp, Function.comp_def, Circuit.eval_comp,
      heval, observe] using h (D.comp (reduce coin)) hcomp
  have hslack : quadWidthSlack P κ = quadSingularSlack P κ + quadSingularSlack P κ := by
    unfold quadWidthSlack quadSingularSlack
    rw [← add_div]
    norm_num
  simp only [def_adv, testGame, PMF.map_comp]
  change Game.advantage (W true) (W false) ≤ _
  calc
    _ ≤ Game.advantage (W true) (T true) + Game.advantage (T true) (W false) :=
      Game.advantage_triangle _ _ _
    _ ≤ quadSingularSlack P κ + (Game.advantage (T true) (T false) +
        Game.advantage (T false) (W false)) :=
      add_le_add htrue (Game.advantage_triangle _ _ _)
    _ ≤ quadSingularSlack P κ + (eps + quadSingularSlack P κ) :=
      add_le_add le_rfl (add_le_add hmid hfalse)
    _ = _ := by rw [hslack]; ac_rfl

theorem lem_bilateral_width : Statements.lem_bilateral_width := by
  intro P κ w t eps
  refine ⟨asm_bilateral_row_iff_column P κ w t eps, ?_, ?_, ?_⟩
  · intro H
    apply (asm_bilateral_row_iff_column P κ w t (eps + quadWidthSlack P κ)).mpr
    exact indist_widthTransport P κ w t eps (encodeBilateralChallenge P κ 2 3 1)
      (encodeBilateralChallenge P κ 2 w 1) (bilateralColumnWidthCircuit P κ w)
      (circuitSize_bilateralColumnWidthCircuit_le P κ w) (eval_bilateralColumnWidthCircuit P κ w)
      ((asm_bilateral_row_iff_column P κ 3 _ eps).mp H)
  · intro s H
    exact indist_widthTransport P κ w t eps (encodeMDDHChallenge P κ s 2 3 1)
      (encodeMDDHChallenge P κ s 2 w 1) (mddhWidthCircuit P κ w s)
      (circuitSize_mddhWidthCircuit_le P κ w s) (eval_mddhWidthCircuit P κ w s) H
  · exact asm_bilateral_row_project P κ w t eps

/-- Discard either source at width three, then transport only the retained source. -/
theorem asm_bilateral_row_width_project (P : def_pairing) (κ w t : ℕ) (eps : ℝ≥0) (s : SourceSide)
    (h : Statements.asm_bilateral_row P κ 3
      (t + c_bilateral_width P κ w + c_bilateral_projection P κ 3) eps) :
    Statements.asm_mddh P κ s 2 w 1 t (eps + quadWidthSlack P κ) :=
  (lem_bilateral_width P κ w t eps).2.2.1 s
    (asm_bilateral_row_project P κ 3 (t + c_bilateral_width P κ w) eps s h)

end Obfuscation

end
