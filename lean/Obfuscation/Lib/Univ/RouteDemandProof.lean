module

public import Obfuscation.Lib.Univ.RouteDemandData
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

theorem halfPort_val {k : ℕ} (side : Bool) (i : Fin (2 ^ k)) :
    (halfPort side i).val = i.val + if side then 2 ^ k else 0 := by
  unfold halfPort switchPort
  cases side <;> simp [Vector.get]

theorem slotIndex_succ {k : ℕ} (p : ℕ) :
    slotIndex (k + 1) p = halfPort (p.testBit 0) (slotIndex k (p / 2)) := by
  apply Fin.ext
  rw [slotIndex_val, halfPort_val, slotIndex_val, reversePort_succ, Nat.testBit_zero]
  have h := Nat.mod_lt p (by decide : 0 < 2)
  have hMod : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases hMod with h | h <;> simp [h]

theorem slotIndex_halfIndex {k : ℕ} (p : ℕ) :
    halfIndex (slotIndex (k + 1) p) = slotIndex k (p / 2) := by rw [slotIndex_succ, halfPort_halfIndex]

theorem slotIndex_halfSide {k : ℕ} (p : ℕ) :
    halfSide (slotIndex (k + 1) p) = p.testBit 0 := by rw [slotIndex_succ, halfPort_halfSide]

theorem vector_getD_slotIndex {k : ℕ} (cfg : Vector Bool (2 ^ k)) (p : ℕ) :
    cfg.getD (reversePort k p) false = cfg.get (slotIndex k p) := by
  simp [Vector.getD, Vector.get, Array.getD, slotIndex_val, reversePort_lt]

theorem demandLane_eq_halfSide {k : ℕ} (cfg : Vector Bool (2 ^ k)) (w : WireDemand) :
    demandLane cfg w = halfSide (applyHalfLayer cfg (slotIndex (k + 1) w.source)) := by
  rw [demandLane, applyHalfLayer, switchPort_halfSide, slotIndex_halfSide, slotIndex_halfIndex,
    vector_getD_slotIndex]

def targetLane {k : ℕ} (cfg : Vector Bool (2 ^ k)) (w : WireDemand) : Bool :=
  w.target.testBit 0 != cfg.getD (reversePort k (w.target / 2)) false

theorem targetLane_eq_halfSide {k : ℕ} (cfg : Vector Bool (2 ^ k)) (w : WireDemand) :
    targetLane cfg w = halfSide (applyHalfLayer cfg (slotIndex (k + 1) w.target)) := by
  rw [targetLane, applyHalfLayer, switchPort_halfSide, slotIndex_halfSide, slotIndex_halfIndex,
    vector_getD_slotIndex]

theorem stripLayers_after_out {k : ℕ} (π : Equiv.Perm (Fin (2 ^ (k + 1))))
    (outSwitches inSwitches : Vector Bool (2 ^ k)) (p : Fin (2 ^ (k + 1))) :
    stripLayers π outSwitches inSwitches (applyHalfLayer outSwitches p) =
      applyHalfLayer inSwitches (π p) := by
  change applyHalfLayer inSwitches (π (applyHalfLayer outSwitches (applyHalfLayer outSwitches p))) = _
  rw [applyHalfLayer_self]

/-- The partial matching respects logical forward order and the completed permutation. -/
def RoutedDemands {order : ℕ} (π : Equiv.Perm (Fin (2 ^ order))) (ds : Array WireDemand) : Prop :=
  ∀ w ∈ ds, w.source < w.target ∧ w.target < 2 ^ order ∧
    π (slotIndex order w.target) = slotIndex order w.source

theorem RoutedDemands.of_valid {depth : ℕ} {ds : Array WireDemand}
    (h : validDemands depth ds = true) {π : Equiv.Perm (Fin (2 ^ (depth + 1)))}
    (hSpec : ∀ w ∈ ds, π (slotIndex (depth + 1) w.target) = slotIndex (depth + 1) w.source) :
    RoutedDemands π ds := by
  intro w hw
  have hW := (validDemands_iff depth ds).mp h |>.1 w hw
  exact ⟨by omega, hW.2, hSpec w hw⟩

theorem routedDemand_lanes_eq {k : ℕ} {π : Equiv.Perm (Fin (2 ^ (k + 1)))}
    {o i : Vector Bool (2 ^ k)} {w : WireDemand}
    (hSplit : ∀ p, halfSide (stripLayers π o i p) = halfSide p)
    (hMatch : π (slotIndex (k + 1) w.target) = slotIndex (k + 1) w.source) :
    demandLane i w = targetLane o w := by
  rw [demandLane_eq_halfSide, targetLane_eq_halfSide, ← hMatch, ← stripLayers_after_out]
  exact hSplit _

theorem childRoutedDemands {k : ℕ} {π : Equiv.Perm (Fin (2 ^ (k + 1)))}
    {o i : Vector Bool (2 ^ k)} {ds : Array WireDemand} {side : Bool}
    {πChild : Equiv.Perm (Fin (2 ^ k))} (hParent : RoutedDemands π ds)
    (hSplit : ∀ p, halfSide (stripLayers π o i p) = halfSide p)
    (hChild : ∀ j, halfPort side (πChild j) =
      stripLayers π o i (halfPort side j)) :
    RoutedDemands πChild (childDemands (splitDemands i ds) side) := by
  intro w hw
  obtain ⟨v, hv, hNe, hLane, rfl⟩ := (splitDemands_child_mem i ds side w).mp hw
  obtain ⟨hvF, hvCap, hvMatch⟩ := hParent v hv
  have hParentWidth : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
  have hStrip :
      stripLayers π o i (applyHalfLayer o (slotIndex (k + 1) v.target)) =
        applyHalfLayer i (slotIndex (k + 1) v.source) := by
    rw [stripLayers_after_out, hvMatch]
  have hSideSource : halfSide (applyHalfLayer i (slotIndex (k + 1) v.source)) = side := by
    rw [← demandLane_eq_halfSide, hLane]
  have hSideTarget : halfSide (applyHalfLayer o (slotIndex (k + 1) v.target)) = side := by
    rw [← targetLane_eq_halfSide, ← routedDemand_lanes_eq hSplit hvMatch]
    exact hLane
  have H (cfg : Vector Bool (2 ^ k)) (p : ℕ)
      (hp : halfSide (applyHalfLayer cfg (slotIndex (k + 1) p)) = side) :
      halfPort side (slotIndex k (p / 2)) = applyHalfLayer cfg (slotIndex (k + 1) p) := by
    simpa only [hp, applyHalfLayer_index, slotIndex_halfIndex] using
      halfPort_eta (applyHalfLayer cfg (slotIndex (k + 1) p))
  have hEq := hChild (slotIndex k (v.target / 2))
  rw [H o v.target hSideTarget, hStrip, ← H i v.source hSideSource] at hEq
  simpa only [halfPort_halfIndex] using congrArg halfIndex hEq

theorem splitDemands_local_iff {k : ℕ} {π : Equiv.Perm (Fin (2 ^ (k + 1)))}
    {ds : Array WireDemand} {cfg : Vector Bool (2 ^ k)} (hDs : RoutedDemands π ds)
    {p : ℕ} (hp : p < 2 ^ k) :
    (splitDemands cfg ds).bypasses[p]?.getD false = true ↔
      ∃ w ∈ ds, w.source = 2 * p ∧ w.target = 2 * p + 1 := by
  rw [splitDemands_bypass_iff cfg ds hp]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have h := (hDs w hw).1
  omega

end Obfuscation.Universal

end
