module

public import Obfuscation.Lib.Univ.RouterStripping
public import Obfuscation.Lib.Univ.NormalizationDemands

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds (benesRoute benesSwitchCount)

def routeInputSwitches (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2)))) :
    Vector Bool (2 ^ (k + 1)) :=
  Vector.ofFn fun j => benesRoute (k + 2) π (Fin.castAdd (2 ^ (k + 1))
    (Fin.castAdd (benesSwitchCount (k + 1) + benesSwitchCount (k + 1)) j))

def routeOutputSwitches (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2)))) :
    Vector Bool (2 ^ (k + 1)) :=
  Vector.ofFn fun j => benesRoute (k + 2) π (Fin.natAdd
    (2 ^ (k + 1) + (benesSwitchCount (k + 1) + benesSwitchCount (k + 1))) j)

/-- The two outer layers of the pinned setting leave a permutation within each child half
when removed. -/
def RouteStrippingLaw : Prop :=
  ∀ (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2)))) (p : Fin (2 ^ (k + 2))),
    halfSide (k := k + 1) (stripLayers π (routeOutputSwitches k π) (routeInputSwitches k π) p) =
      halfSide p

theorem routeForward_step (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2)))) (ds : Array WireDemand) :
    routeForward (k + 2) π ds = (do
      let i := routeInputSwitches k π
      let o := routeOutputSwitches k π
      let s := splitDemands i ds
      let πF ← childPermutation π o i false
      let πS ← childPermutation π o i true
      let f ← routeForward (k + 1) πF s.first
      let g ← routeForward (k + 1) πS s.second
      pure (i.toArray ++ f.1 ++ g.1 ++ o.toArray, s.bypasses ++ f.2 ++ g.2)) := by
  rw [routeForward]
  rfl

private theorem splitDemands_bypasses_size {k : ℕ} (cfg : Vector Bool (2 ^ k)) (ds : Array WireDemand) :
    (splitDemands cfg ds).bypasses.size = 2 ^ k := by
  unfold splitDemands
  rw [← Array.foldl_toList]
  generalize ds.toList = js
  suffices ∀ init : SplitDemands,
    (js.foldl (fun s w =>
      if w.source / 2 = w.target / 2 then
        { s with bypasses := s.bypasses.setIfInBounds (w.target / 2) true }
      else
        let switch := cfg.getD (reversePort k (w.source / 2)) false
        let child : WireDemand := ⟨w.source / 2, w.target / 2⟩
        if w.source.testBit 0 != switch then { s with second := s.second.push child }
        else { s with first := s.first.push child }) init).bypasses.size = init.bypasses.size by
    exact (this _).trans (by simp)
  intro init
  induction js generalizing init with
  | nil => rfl
  | cons w rest ih =>
    rw [List.foldl_cons, ih]
    split
    · simp
    · dsimp only
      split <;> rfl

theorem routeForward_length (h : RouteStrippingLaw) (order : ℕ)
    (π : Equiv.Perm (Fin (2 ^ order))) (ds : Array WireDemand) :
    ∃ sw bp, routeForward order π ds = some (sw, bp) ∧
      sw.size = benesSwitchCount order ∧ bp.size = bypassWidth order := by
  induction order using Nat.strong_induction_on generalizing ds with
  | ind order ih =>
    match order with
    | 0 => exact ⟨#[], #[], rfl, rfl, rfl⟩
    | 1 => exact ⟨_, _, rfl, by simp, rfl⟩
    | k + 2 =>
      let i := routeInputSwitches k π
      let o := routeOutputSwitches k π
      let s := splitDemands i ds
      obtain ⟨πF, hF, _⟩ := childPermutation_spec π o i false (h k π)
      obtain ⟨πS, hS, _⟩ := childPermutation_spec π o i true (h k π)
      obtain ⟨fSW, fBP, hFR, hfSW, hfBP⟩ := ih (k + 1) (by omega) πF s.first
      obtain ⟨sSW, sBP, hSR, hsSW, hsBP⟩ := ih (k + 1) (by omega) πS s.second
      refine ⟨i.toArray ++ fSW ++ sSW ++ o.toArray, s.bypasses ++ fBP ++ sBP, ?_, ?_, ?_⟩
      · rw [routeForward_step]
        change (do
          let a ← childPermutation π o i false
          let b ← childPermutation π o i true
          let f ← routeForward (k + 1) a s.first
          let g ← routeForward (k + 1) b s.second
          pure (i.toArray ++ f.1 ++ g.1 ++ o.toArray, s.bypasses ++ f.2 ++ g.2)) = _
        simp only [hF, hS, hFR, hSR, bind, Option.bind_some, pure]
      · simp only [Array.size_append, Vector.size_toArray, hfSW, hsSW]
        rw [show benesSwitchCount (k + 2) =
          2 ^ (k + 1) + (benesSwitchCount (k + 1) + benesSwitchCount (k + 1)) +
          2 ^ (k + 1) from rfl]
        omega
      · simp [hfBP, hsBP, s, splitDemands_bypasses_size, bypassWidth]
        omega

/-- Once the layer property is supplied, the frozen compiler succeeds on every valid set of
root demands and produces its declared number of controls. -/
theorem routerProgram_length (law : RouteStrippingLaw) {depth : ℕ} {ds : Array WireDemand}
    (hDs : validDemands depth ds = true) :
    ∃ switches, routerProgram depth ds = some switches ∧ switches.size = routerControlWidth depth := by
  obtain ⟨π, hPerm, _⟩ := completePermutation_spec hDs
  obtain ⟨sw, bp, hR, hSW, hBP⟩ := routeForward_length law (depth + 1) π ds
  exact ⟨sw ++ bp, by simp [routerProgram, hDs, hPerm, hR],
    by simp [routerControlWidth, hSW, hBP]⟩

theorem programAtDepth_isSome (law : RouteStrippingLaw)
    {depth n o : ℕ} (C : Obfuscation.def_circuit n o)
    (hCap : Obfuscation.circuitSize C ≤ 2 ^ depth) :
    (programAtDepth depth C).isSome := by
  obtain ⟨norm, hNorm, hTables⟩ := normalizeCircuit_some C hCap
  obtain ⟨ctrl, hCtrl, hSize⟩ := routerProgram_length law (normalizeCircuit_validDemands C hCap hNorm)
  simp [programAtDepth, hNorm, hCtrl, hSize, hTables, programWidthAtDepth]

end Obfuscation.Universal

end
