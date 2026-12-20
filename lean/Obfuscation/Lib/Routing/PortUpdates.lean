module

public import Obfuscation.Lib.Routing.FramePorts

/-!
Outside Lean: Lean's `Array.getElem?_setIfInBounds_self_of_lt`,
`Array.getElem?_setIfInBounds`, `Nat.mod_mod_of_dvd` and `Nat.pow_dvd_pow`.

The routing buffer records at most one predecessor per port. Updating distinct
heads preserves the earlier edges. A subnetwork writes incoming tracks at and
above its level and outgoing tracks strictly above its level. Dually, it reads
outgoing tracks at and above its level and incoming tracks strictly above it.
This is the boundary used when composing the parent and child updates.
-/

@[expose] public section

namespace Obfuscation.Routing

abbrev PortRelation (q : ℕ) := Position q → Position q → Prop

def PortRelation.union {q : ℕ} (a b : PortRelation q) : PortRelation q :=
  fun u v => a u v ∨ b u v

def PortRelation.singleton {q : ℕ} (u v : Position q) : PortRelation q :=
  fun s t => s = u ∧ t = v

def PortRelation.empty {q : ℕ} : PortRelation q := fun _ _ => False

def PortRelation.SeparateHeads {q : ℕ} (a b : PortRelation q) : Prop :=
  ∀ u w v, a u v → b w v → False

def PortRelation.SeparateTails {q : ℕ} (a b : PortRelation q) : Prop :=
  ∀ u v w, a u v → b u w → False

def PortRelation.UniqueTails {q : ℕ} (edges : PortRelation q) : Prop :=
  ∀ u v w, edges u v → edges u w → v = w

theorem PortRelation.UniqueTails.union {q : ℕ} {a b : PortRelation q}
    (left : a.UniqueTails) (right : b.UniqueTails) (disjoint : a.SeparateTails b) :
    (a.union b).UniqueTails := by
  intro u v w hv hw
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact left u v w hv hw
  · exact (disjoint u v w hv hw).elim
  · exact (disjoint u w v hw hv).elim
  · exact right u v w hv hw

/-- The stored predecessor of a port. -/
def PortRouting.predecessor {q : ℕ} (routing : PortRouting q) (v : Position q) : Option (Position q) :=
  routing.previous.getD v.number.val none

/-- Exact effect of one pass, with reads outside the written ports preserved. -/
structure PortUpdate {q : ℕ} (before after : PortRouting q) (edges : PortRelation q) : Prop where
  size : after.previous.size = before.previous.size
  writes : ∀ u v, edges u v → after.predecessor v = some u
  preserves : ∀ v, (∀ u, ¬ edges u v) → after.predecessor v = before.predecessor v

theorem PortUpdate.same {q : ℕ} {before after : PortRouting q} (same : after.previous = before.previous) :
    PortUpdate before after .empty := by
  refine ⟨congrArg Array.size same, fun _ _ h => h.elim, ?_⟩
  intro v _
  change after.previous.getD v.number.val none = before.previous.getD v.number.val none
  rw [same]

theorem PortUpdate.connect {q : ℕ} (before : PortRouting q) (u v : Position q)
    (size : before.previous.size = D q * siteCount q) :
    PortUpdate before (before.connect u v) (.singleton u v) := by
  have within : v.number.val < before.previous.size := by rw [size]; exact v.number.isLt
  refine ⟨by simp [PortRouting.connect], ?_, ?_⟩
  · rintro s t ⟨rfl, rfl⟩
    simp [PortRouting.predecessor, PortRouting.connect, Array.getD_eq_getD_getElem?, within]
  · intro t avoids
    have distinct : v ≠ t := fun eq => avoids u ⟨rfl, eq.symm⟩
    have different : v.number.val ≠ t.number.val := fun eq => distinct (Position.number_injective (Fin.ext eq))
    simp [PortRouting.predecessor, PortRouting.connect, Array.getD_eq_getD_getElem?, different]

theorem PortUpdate.union {q : ℕ} {before mid after : PortRouting q} {a b : PortRelation q}
    (first : PortUpdate before mid a) (second : PortUpdate mid after b) (disjoint : a.SeparateHeads b) :
    PortUpdate before after (a.union b) := by
  refine ⟨second.size.trans first.size, ?_, ?_⟩
  · intro u v edge
    rcases edge with firstEdge | secondEdge
    · rw [second.preserves v (fun w => disjoint u w v firstEdge), first.writes u v firstEdge]
    · exact second.writes u v secondEdge
  · intro v ignores
    rw [second.preserves v (fun w h => ignores w (Or.inr h)),
      first.preserves v (fun w h => ignores w (Or.inl h))]

theorem PortUpdate.congr {q : ℕ} {before after : PortRouting q} {a b : PortRelation q}
    (update : PortUpdate before after a) (same : ∀ u v, a u v ↔ b u v) : PortUpdate before after b :=
  ⟨update.size, fun u v h => update.writes u v ((same u v).2 h),
    fun v h => update.preserves v (fun u m => h u ((same u v).1 m))⟩

/-- The tracks a frame can use as a tail (`true`) or head (`false`). -/
def FrameScope {q : ℕ} (r residue : ℕ) (tail : Bool) (v : Position q) : Prop :=
  v.site.val % 2 ^ r = residue ∧ match v.track with
  | .outgoing k _ => if tail then r ≤ k.val else r < k.val
  | .incoming k _ => if tail then r < k.val else r ≤ k.val
  | .computation => False

theorem frameScope_child {q r residue child : ℕ} {tail : Bool} {v : Position q}
    (inside : residue < 2 ^ r) (here : FrameScope (r + 1) (residue + child * 2 ^ r) tail v) :
    FrameScope r residue tail v := by
  refine ⟨?_, ?_⟩
  · have reduce := Nat.mod_mod_of_dvd v.site.val (Nat.pow_dvd_pow 2 (show r ≤ r + 1 by omega))
    rw [here.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt inside] at reduce
    exact reduce.symm
  · have track := here.2
    cases t : v.track with
    | computation => simp [t] at track
    | outgoing k p => cases tail <;> simp [t] at track ⊢ <;> omega
    | incoming k p => cases tail <;> simp [t] at track ⊢ <;> omega

theorem frameScope_children_disjoint {q r residue : ℕ} {tail : Bool} {v : Position q}
    (low : FrameScope (r + 1) residue tail v) (high : FrameScope (r + 1) (residue + 2 ^ r) tail v) : False := by
  have eq := low.1.symm.trans high.1
  have pos := Nat.two_pow_pos r
  omega

theorem framePort_coordinates {q : ℕ} {r : Fin (bM q)} {residue slot : ℕ} {isOut : Bool} {v : Position q}
    (atPort : framePort r residue slot isOut = some v) :
    v.site.val = frameAddress r.val residue slot ∧
      v.track = if isOut then .outgoing r ⟨slot % 2, Nat.mod_lt _ (by decide)⟩
        else .incoming r ⟨slot % 2, Nat.mod_lt _ (by decide)⟩ := by
  rw [framePort_at r residue slot isOut (framePort_bound atPort)] at atPort
  have eq := Option.some.inj atPort
  exact ⟨(congrArg (fun w : Position q => w.site.val) eq).symm, (congrArg Position.track eq).symm⟩

theorem framePort_has_scope {q : ℕ} {r : Fin (bM q)} {residue slot : ℕ} {isOut : Bool} {v : Position q}
    (inside : residue < 2 ^ r.val) (atPort : framePort r residue slot isOut = some v) :
    FrameScope r.val residue isOut v := by
  obtain ⟨address, track⟩ := framePort_coordinates atPort
  refine ⟨address ▸ frameAddress_mod inside, ?_⟩
  cases isOut <;> simp [track]

end Obfuscation.Routing

end
