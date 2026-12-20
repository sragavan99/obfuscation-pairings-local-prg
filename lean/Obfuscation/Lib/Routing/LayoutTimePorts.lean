module

public import Obfuscation.Lib.Routing.LayoutTimePlacement
public import Obfuscation.Lib.Routing.NetworkTimeData
public import Obfuscation.Lib.Routing.PortUpdates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
Outside Lean: cslib-frontier's `Complexity.PolyTime.Nat.Div` (`unary_div`,
`unary_mod`), `Nat.Binary` (`binary_two_pow`, `binary_min_unary`),
`Option` (`optionSome`), `Captured` (`listSetWithInput`) and `FoldBounds`
(`foldlWith_inv`, `length_encList_le_mul`, `length_encOption_le`).
Lean's `Array.toList_setIfInBounds` and `List.map_set` relate the two tables.

This file checks port numbering and predecessor-list updates for the routing
layout machine.
-/

@[expose] public section

namespace Obfuscation.Routing

open Obfuscation.Universal
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Level and low address bits of the frame. -/
abbrev FramePoint := ℕ × ℕ

abbrev encFramePoint : FramePoint ↪ List Bool := encProd encUnary encUnary

abbrev FrameContext := NetworkTime.Dimensions × FramePoint

abbrev encFrameContext : FrameContext ↪ List Bool :=
  encProd NetworkTime.encDimensions encFramePoint

def cappedFramePower (sites level : ℕ) : ℕ := min sites (2 ^ level)

theorem cappedFramePower_polyTime : ComputableInPolyTime
    (fun p : ℕ × ℕ => cappedFramePower p.1 p.2) (encProd encUnary encUnary) encUnary :=
  binary_min_unary' (fst encUnary encUnary) (binary_two_pow.comp (snd encUnary encUnary))

theorem cappedFramePower_eq (q level : ℕ) (h : level ≤ bM q) :
    cappedFramePower (siteCount q) level = 2 ^ level :=
  Nat.min_eq_right (Nat.pow_le_pow_right (by omega) h)

def framePositionCount (dimensions : NetworkTime.Dimensions) : ℕ :=
  (1 + 4 * dimensions.1) * dimensions.2

theorem framePositionCount_polyTime :
    ComputableInPolyTime framePositionCount NetworkTime.encDimensions encUnary :=
  unary_mul' (unary_add' (const 1) (unary_mul' (const 4) (fst encUnary encUnary)))
    (snd encUnary encUnary)

def framePortNumber (context : FrameContext) (slot : ℕ) (isOut : Bool) : ℕ :=
  let (dimensions, level, residue) := context
  let track := (if isOut then 1 else 3) + 4 * level + slot % 2
  track * dimensions.2 + (slot / 2) * cappedFramePower dimensions.2 level + residue

abbrev encFramePortInput : (FrameContext × ℕ × Bool) ↪ List Bool :=
  encProd encFrameContext (encProd encUnary encBool)

theorem framePortNumber_polyTime : ComputableInPolyTime
    (fun p : FrameContext × ℕ × Bool => framePortNumber p.1 p.2.1 p.2.2)
    encFramePortInput encUnary := by
  let h := fst encFrameContext (encProd encUnary encBool)
  let hSlot := (snd encFrameContext (encProd encUnary encBool)).fst'
  let hDir := (snd encFrameContext (encProd encUnary encBool)).snd'
  let hStart := ite' (encMid := encUnary) hDir (const 1) (const 3)
  let hLevel := h.snd'.fst'
  let hSites := h.fst'.snd'
  let hPow := cappedFramePower_polyTime.comp (hSites.prod hLevel)
  let hTrack := unary_add' (unary_add' hStart (unary_mul' (const 4) hLevel))
    (unary_mod' hSlot (const 2))
  exact unary_add' (unary_add' (unary_mul' hTrack hSites)
    (unary_mul' (unary_div' hSlot (const 2)) hPow)) h.snd'.snd'

theorem framePortNumber_eq {q : ℕ} {level : Fin (bM q)} {residue slot : ℕ}
    {isOut : Bool} {v : Position q} (run : framePort level residue slot isOut = some v) :
    framePortNumber ((bM q, siteCount q), level.val, residue) slot isOut = v.number.val := by
  obtain ⟨address, track⟩ := framePort_coordinates run
  change _ = v.track.number.val * siteCount q + v.site.val
  rw [track, address]
  cases isOut <;> simp [framePortNumber, Track.number, cappedFramePower_eq q level.val level.isLt.le,
    frameAddress, Nat.add_assoc]

abbrev PortTable := List (Option ℕ)

abbrev encPortTable : PortTable ↪ List Bool := encList (encSilentOption encUnary)

def PortRouting.numbered {q : ℕ} (routing : PortRouting q) : PortTable :=
  routing.previous.toList.map (Option.map fun p => p.number.val)

def routeWrite (cap : ℕ) (table : PortTable) (wire : DemandData) : PortTable :=
  table.set wire.2 (some (min cap wire.1))

theorem routeWrite_polyTime : ComputableInPolyTime
    (fun p : (ℕ × PortTable) × DemandData => routeWrite p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary encPortTable) encDemandData) encPortTable := by
  let hTable := fst (encProd encUnary encPortTable) encDemandData
  let hWire := snd (encProd encUnary encPortTable) encDemandData
  exact listSetWithInput (encSilentOption encUnary) hTable.snd' hWire.snd'
    ((optionSome encUnary).comp (unary_min.comp (hTable.fst'.prod hWire.fst')))

theorem routeWrite_length (cap : ℕ) (table : PortTable) (w : DemandData) :
    (routeWrite cap table w).length = table.length := by
  simp [routeWrite]

theorem routeWrite_entry_bound {cap bound : ℕ} {table : PortTable} {w : DemandData}
    (hcap : cap ≤ bound) (hprev : ∀ n, some n ∈ table → n ≤ bound) :
    ∀ n, some n ∈ routeWrite cap table w → n ≤ bound := by
  intro n hn
  rcases List.mem_or_eq_of_mem_set hn with old | new
  · exact hprev n old
  · cases new
    exact (Nat.min_le_left ..).trans hcap

theorem routeWrite_eq {q : ℕ} (routing : PortRouting q) (u v : Position q) :
    routeWrite (framePositionCount (bM q, siteCount q)) routing.numbered (u.number.val, v.number.val) =
      (routing.connect u v).numbered := by
  simp [routeWrite, PortRouting.numbered, PortRouting.connect, List.map_set, framePositionCount]

def routeWrites (p : ℕ × PortTable × List DemandData) : PortTable :=
  p.2.2.foldl (routeWrite p.1) p.2.1

private theorem optionUnary_mem_le {t : PortTable} {n : ℕ} (h : some n ∈ t) :
    n ≤ (encPortTable t).length := by
  have hLen := SizedListEncoding.length_elem_le (encA := encSilentOption encUnary)
    (encL := encPortTable) t (some n) h
  simpa using Nat.le_trans (by simp : n ≤ (encSilentOption encUnary (some n)).length) hLen

theorem routeWrites_polyTime : ComputableInPolyTime routeWrites
    (encProd encUnary (encProd encPortTable (encList encDemandData))) encPortTable := by
  let e := encProd encUnary (encProd encPortTable (encList encDemandData))
  let h := snd encUnary (encProd encPortTable (encList encDemandData))
  let hCap := fst encUnary (encProd encPortTable (encList encDemandData))
  let hBound := unary_add' hCap (encoding_length encPortTable |>.comp h.fst')
  let hSize := unary_mul' (length_list' h.fst')
    (unary_add' (unary_mul' (const 2) (unary_add' hBound (const 1))) (const 1))
  refine foldlWith_inv hCap h.snd' h.fst' routeWrite_polyTime
    (fun p t => t.length = p.2.1.length ∧ ∀ n, some n ∈ t →
      n ≤ p.1 + (encPortTable p.2.1).length) ?_ ?_ hSize.polyBounded_length ?_
  · exact fun p => ⟨rfl, fun n hn => (optionUnary_mem_le hn).trans (Nat.le_add_left ..)⟩
  · intro p t w _ ht
    exact ⟨(routeWrite_length ..).trans ht.1, routeWrite_entry_bound (Nat.le_add_right ..) ht.2⟩
  · intro p t ht
    simp only [encUnary_apply, List.length_replicate, Function.comp_def]
    apply length_encList_le_mul (encSilentOption encUnary) ht.1.le
    intro a ha
    apply length_encOption_le
    intro n hn
    subst a
    simpa using ht.2 n ha

end Obfuscation.Routing

end
