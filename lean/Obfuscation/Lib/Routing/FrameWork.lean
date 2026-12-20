module

public import Obfuscation.Lib.Routing.ForwardDemands
public import Obfuscation.Lib.Routing.Shape
public import Mathlib.Tactic.Ring
public import Obfuscation.Lib.Routing.EulerWork

/-!
Outside Lean: Lean's `Option.bind_eq_some_iff`, `Array.foldlM_toList`,
`Array.size_push` and `Nat.pow_succ`, and `Mathlib.Tactic.Ring` (`ring`).

Each frame charges one scan and one colouring. A crossing occurrence belongs
to exactly one child list, and the two child site counts sum to the parent
site count. This gives the work bound for every successful frame.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal (WireDemand)

private theorem foldWork {α β : Type} (step : β → α → Option β)
    (work measure : β → ℕ)
    (bound : ∀ s a t, step s a = some t → work t = work s ∧ measure t ≤ measure s + 1)
    (xs : List α) {before after : β} (run : xs.foldlM step before = some after) :
    work after = work before ∧ measure after ≤ measure before + xs.length := by
  induction xs generalizing before with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at run
    subst after
    simp
  | cons a rest ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨same, increase⟩ := bound before a s hs
    obtain ⟨sameTail, increaseTail⟩ := ih ht
    refine ⟨sameTail.trans same, ?_⟩
    simp only [List.length_cons]
    omega

private theorem routeTurn_work {q : ℕ} (level : Fin (bM q)) (residue : ℕ)
    (before : PortRouting q × Array WireDemand) (wire : WireDemand)
    (after : PortRouting q × Array WireDemand) (run : routeTurn level residue before wire = some after) :
    after.1.wordWork = before.1.wordWork ∧ after.2.size ≤ before.2.size + 1 := by
  rcases before with ⟨routing, crossing⟩
  by_cases same : wire.source / 4 = wire.target / 4
  · simp only [routeTurn, same, ite_true] at run
    obtain ⟨u, _, inner⟩ := Option.bind_eq_some_iff.1 run
    obtain ⟨v, _, done⟩ := Option.bind_eq_some_iff.1 inner
    change some (routing.connect u v, crossing) = some after at done
    obtain rfl := Option.some.inj done
    simp [PortRouting.connect]
  · simp only [routeTurn, same, ite_false, Option.pure_def, Option.some.injEq] at run
    subst after
    simp

theorem routeTurns_work {q : ℕ} (level : Fin (bM q)) (residue : ℕ)
    (demands : Array WireDemand) {before after : PortRouting q} {crossing : Array WireDemand}
    (run : routeTurns level residue demands before = some (after, crossing)) :
    after.wordWork = before.wordWork ∧ crossing.size ≤ demands.size := by
  rw [routeTurns, ← Array.foldlM_toList] at run
  simpa using foldWork (routeTurn level residue) (fun s => s.1.wordWork) (fun s => s.2.size)
    (routeTurn_work level residue) _ run

private theorem routeCrossing_work {q : ℕ} (level next : Fin (bM q)) (residue : ℕ)
    (colors : Array ℕ) (before : PortRouting q × Array WireDemand × Array WireDemand)
    (wire : WireDemand × ℕ) (after : PortRouting q × Array WireDemand × Array WireDemand)
    (run : routeCrossing level next residue colors before wire = some after) :
    after.1.wordWork = before.1.wordWork ∧
      after.2.1.size + after.2.2.size ≤ before.2.1.size + before.2.2.size + 1 := by
  rcases before with ⟨routing, low, high⟩
  rcases wire with ⟨wire, i⟩
  simp only [routeCrossing] at run
  obtain ⟨u, _, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨ascent, _, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨descent, _, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨v, _, run⟩ := Option.bind_eq_some_iff.1 run
  split at run <;> simp only [Option.pure_def, Option.some.injEq] at run <;> subst after
  all_goals
    dsimp only [PortRouting.connect]
    simp only [Array.size_push]
    exact ⟨trivial, by omega⟩

theorem routeCrossings_work {q : ℕ} (level next : Fin (bM q)) (residue : ℕ)
    (crossing : Array WireDemand) (colors : Array ℕ) {before after : PortRouting q}
    {low high : Array WireDemand}
    (run : routeCrossings level next residue crossing colors before = some (after, low, high)) :
    after.wordWork = before.wordWork ∧ low.size + high.size ≤ crossing.size := by
  rw [routeCrossings, ← Array.foldlM_toList] at run
  simpa using foldWork (routeCrossing level next residue colors) (fun s => s.1.wordWork)
    (fun s => s.2.1.size + s.2.2.size) (routeCrossing_work level next residue colors) _ run

theorem routeFrame_work {q : ℕ} (layers r residue : ℕ) (demands : Array WireDemand)
    {before after : PortRouting q} (run : routeFrame q layers r residue demands before = some after) :
    after.wordWork ≤ before.wordWork + 4096 * layers * (demands.size + 2 ^ layers) := by
  induction layers generalizing r residue demands before after with
  | zero =>
    unfold routeFrame at run
    split at run
    · obtain rfl := Option.some.inj run
      simp
    · contradiction
  | succ layers ih =>
    simp only [routeFrame] at run
    split at run
    · rename_i hr
      obtain ⟨⟨routed, crossing⟩, turns, run⟩ := Option.bind_eq_some_iff.1 run
      obtain ⟨turnWork, crossingSize⟩ := routeTurns_work ⟨r, hr⟩ residue demands turns
      change routed.wordWork = before.wordWork + 64 * (demands.size + 1) at turnWork
      by_cases empty : crossing.isEmpty = true
      · simp only [empty, ite_true, Option.pure_def, Option.some.injEq] at run
        subst after
        have count : 0 < 2 ^ (layers + 1) := Nat.two_pow_pos _
        have bound : 64 * (demands.size + 1) ≤ 4096 * (demands.size + 2 ^ (layers + 1)) := by omega
        rw [turnWork]
        apply Nat.add_le_add_left
        exact bound.trans (by
          rw [Nat.mul_succ, Nat.add_mul]
          omega)
      · rw [ite_eq_right empty] at run
        split at run
        · rename_i next
          let colors := colorPairs (2 ^ layers)
            (crossing.map fun wire => (wire.source / 4, wire.target / 4))
          have cost : colors.2 ≤ 2240 * (crossing.size + 2 ^ layers + 1) := by
            simpa [colors] using colorPairs_work (2 ^ layers)
              (crossing.map fun wire => (wire.source / 4, wire.target / 4))
          obtain ⟨⟨splitRoute, low, high⟩, splitRun, run⟩ := Option.bind_eq_some_iff.1 run
          obtain ⟨lower, lowerRun, higherRun⟩ := Option.bind_eq_some_iff.1 run
          obtain ⟨splitWork, childSize⟩ := routeCrossings_work ⟨r, hr⟩ ⟨r + 1, next⟩ residue crossing colors.1 splitRun
          change splitRoute.wordWork = routed.wordWork + colors.2 + 128 * crossing.size at splitWork
          have lowerBound := ih (r + 1) residue low lowerRun
          change lower.wordWork ≤ splitRoute.wordWork + _ at lowerBound
          have higherBound := ih (r + 1) (residue + 2 ^ r) high higherRun
          have childBudget :
              low.size + 2 ^ layers + (high.size + 2 ^ layers) ≤ demands.size + 2 ^ (layers + 1) := by
            rw [Nat.pow_succ]
            omega
          have childWork := Nat.mul_le_mul_left (4096 * layers) childBudget
          rw [Nat.mul_add] at childWork
          have pos : 0 < 2 ^ layers := Nat.two_pow_pos _
          have hereCost : 64 * (demands.size + 1) + colors.2 + 128 * crossing.size ≤
              4096 * (demands.size + 2 ^ (layers + 1)) := by
            rw [Nat.pow_succ]
            omega
          rw [Nat.mul_succ, Nat.add_mul]
          omega
        · contradiction
    · contradiction

private theorem connectSource_work {q : ℕ} (hq : 0 < bM q)
    (before : PortRouting q) (wire : WireDemand) (after : PortRouting q)
    (run : connectSource hq before wire = some after) : after.wordWork = before.wordWork := by
  unfold connectSource at run
  obtain ⟨u, _, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨v, _, done⟩ := Option.bind_eq_some_iff.1 run
  obtain rfl := Option.some.inj done
  rfl

theorem compile_work {q n o : ℕ} (C : NormalCircuit n o) {compiled : Compilation q n o}
    (run : compile q C = some compiled) :
    compiled.wordWork ≤ 15360 * (siteCount q * bM q + C.size) := by
  unfold compile at run
  by_cases hq : 0 < bM q
  · rw [dite_eq_left hq] at run
    by_cases fits : o ≤ siteCount q
    · rw [dite_eq_left fits] at run
      obtain ⟨⟨cells, requests⟩, _, run⟩ := Option.bind_eq_some_iff.1 run
      by_cases matching : forwardMatching (siteCount q) requests = true
      · simp only [matching, ite_true] at run
        obtain ⟨routed, route, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨routing, topEdges, run⟩ := Option.bind_eq_some_iff.1 run
        obtain ⟨⟨selected, complete⟩, _, run⟩ := Option.bind_eq_some_iff.1 run
        have requestsBound := ((forwardMatching_iff requests).1 matching).length_le
        rw [Array.length_toList] at requestsBound
        have frameBound := routeFrame_work (bM q) 0 0 requests route
        simp only [Nat.zero_add] at frameBound
        change routed.wordWork ≤ 4096 * bM q * (requests.size + siteCount q) at frameBound
        rw [← Array.foldlM_toList] at topEdges
        have same := (foldWork (connectSource hq) PortRouting.wordWork (fun _ => 0)
          (fun s w t h => ⟨connectSource_work hq s w t h, by decide⟩) _ topEdges).1
        obtain rfl := Option.some.inj run
        change routing.wordWork + 512 * ((positions q).length + requests.size + C.size + siteCount q) ≤ _
        rw [same, positions_length, D]
        have hb : 2 ≤ bM q := by change 2 ≤ 2 * q; change 0 < 2 * q at hq; omega
        calc
          _ ≤ 4096 * bM q * (2 * siteCount q + siteCount q) +
              512 * ((1 + 4 * bM q) * siteCount q + 2 * siteCount q + C.size + siteCount q) :=
            Nat.add_le_add (frameBound.trans (Nat.mul_le_mul_left _ (by omega)))
              (Nat.mul_le_mul_left _ (by omega))
          _ = 12288 * (siteCount q * bM q) + 512 * ((4 + 4 * bM q) * siteCount q + C.size) := by ring
          _ ≤ 12288 * (siteCount q * bM q) + 512 * (6 * bM q * siteCount q + C.size) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (by omega)) _)) _
          _ = 15360 * (siteCount q * bM q) + 512 * C.size := by ring
          _ ≤ _ := by rw [Nat.mul_add]; omega
      · simp [matching] at run
    · simp [fits] at run
  · simp [hq] at run

end Obfuscation.Routing

end
