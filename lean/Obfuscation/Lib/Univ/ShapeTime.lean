module

public import Obfuscation.Defs.UnivConstruction
public import Obfuscation.Lib.Univ.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic.Ring

@[expose] public section

namespace Obfuscation.Universal

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount benesSwitchCount_succ)

theorem bypassWidth_eq (d : ℕ) : bypassWidth (d + 1) = (d + 1) * 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bypassWidth, ih, pow_succ]
    ring

theorem routerControlWidth_eq (d : ℕ) : routerControlWidth d = (3 * d + 2) * 2 ^ d := by
  unfold routerControlWidth
  rw [benesSwitchCount_succ, bypassWidth_eq]
  ring

theorem programWidthAtDepth_eq (d : ℕ) : programWidthAtDepth d = (3 * d + 6) * 2 ^ d := by
  rw [programWidthAtDepth, routerControlWidth_eq]
  ring

/-- A unary site cap gives the frozen evaluator depth in polynomial time. -/
theorem bridgeDepth_polyTime : ComputableInPolyTime bridgeDepth encUnary encUnary :=
  (unary_clog_const 2).comp (unary_mul' (const 16) id')

/-- The power-of-two site count can be printed in unary in polynomial time. -/
theorem bridgeSiteCount_polyTime : ComputableInPolyTime bridgeSiteCount encUnary encUnary :=
  unary_pow_clog_const (unary_mul' (const 16) id') 2 2

theorem bridgeProgramWidth_polyTime : ComputableInPolyTime bridgeProgramWidth encUnary encUnary := by
  have h := unary_mul' (unary_add' (unary_mul' (const 3) bridgeDepth_polyTime) (const 6))
    bridgeSiteCount_polyTime
  exact h.of_enc_eq fun s => by
    simp only [bridgeProgramWidth, programWidthAtDepth_eq]
    rfl

theorem bridgePaddedProgramWidth_polyTime :
    ComputableInPolyTime bridgePaddedProgramWidth encUnary encUnary :=
  unary_mul' (unary_mul' (const (2 ^ 20)) id')
    ((unary_clog_const 2).comp (unary_add' id' (const 2)))

theorem univParameters_sites_polyTime :
    ComputableInPolyTime (fun params : UnivParameters => bridgeSiteCount params.1)
      univParameterEncoding encUnary :=
  bridgeSiteCount_polyTime.comp (fst encUnary _)

theorem univParameters_depth_polyTime :
    ComputableInPolyTime (fun params : UnivParameters => bridgeDepth params.1)
      univParameterEncoding encUnary :=
  bridgeDepth_polyTime.comp (fst encUnary _)

theorem univParameters_rawProgramWidth_polyTime :
    ComputableInPolyTime (fun params : UnivParameters => bridgeProgramWidth params.1)
      univParameterEncoding encUnary :=
  bridgeProgramWidth_polyTime.comp (fst encUnary _)

theorem univParameters_paddedProgramWidth_polyTime :
    ComputableInPolyTime (fun params : UnivParameters => bridgePaddedProgramWidth params.1)
      univParameterEncoding encUnary :=
  bridgePaddedProgramWidth_polyTime.comp (fst encUnary _)

private def reverseStep (state : ℕ × ℕ) : ℕ × ℕ :=
  (state.1 / 2, 2 * state.2 + state.1 % 2)

private theorem reverseStep_iterate_snd (steps port accum : ℕ) :
    (reverseStep^[steps] (port, accum)).2 = accum * 2 ^ steps + reversePort steps port := by
  induction steps generalizing port accum with
  | zero => simp [reversePort]
  | succ steps ih =>
    rw [Function.iterate_succ_apply, show reverseStep (port, accum) =
      (port / 2, 2 * accum + port % 2) from rfl, ih, reversePort_succ, pow_succ]
    ring

/-- Port reversal can use unary state when the shape supplies a unary bound on the port interval. -/
theorem reversePort_polyTime {α : Type} {enc : α ↪ List Bool} {width port cap : α → ℕ}
    (hWidth : ComputableInPolyTime width enc encUnary)
    (hPort : ComputableInPolyTime port enc encUnary)
    (hCap : ComputableInPolyTime cap enc encUnary) (hPower : ∀ a, 2 ^ width a ≤ cap a) :
    ComputableInPolyTime (fun a => reversePort (width a) (port a)) enc encUnary := by
  let encState := encProd encUnary encUnary
  have hStep : ComputableInPolyTime reverseStep encState encState := by
    let first := fst encUnary encUnary
    let second := snd encUnary encUnary
    exact (unary_div' first (const 2)).prod
      (unary_add' (unary_mul' (const 2) second) (unary_mod' first (const 2)))
  have hSize : ComputableInPolyTime (fun a => 2 * port a + 1 + cap a) enc encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hPort) (const 1)) hCap
  obtain ⟨hIter, _⟩ := iterate_spec (encState := encState)
    hWidth (hPort.prod (const 0)) hStep
    (fun a i state => state.1 ≤ port a ∧ state.2 < 2 ^ i)
    (fun _ => ⟨le_rfl, Nat.zero_lt_one⟩) (fun a i state _ h => by
      rcases h with ⟨hPortState, hAcc⟩
      refine ⟨(Nat.div_le_self _ _).trans hPortState, ?_⟩
      have hbit : state.1 % 2 < 2 := Nat.mod_lt _ (by decide)
      change 2 * state.2 + state.1 % 2 < 2 ^ (i + 1)
      rw [pow_succ]
      omega)
    hSize.polyBounded (fun a i state hi h => by
      have hBound := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (hPower a)
      simp only [encState, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
      omega)
  exact hIter.snd'.of_enc_eq fun a => by rw [reverseStep_iterate_snd, Nat.zero_mul, Nat.zero_add]

end Obfuscation.Universal

end
