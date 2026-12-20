module

public import Obfuscation.Lib.Routing.Address
public import Obfuscation.Lib.Routing.Incidence

/-!
Outside Lean: Lean's `Nat.testBit_eq_decide_div_mod_eq`, `Nat.pow_add`,
`Nat.div_div_eq_div_mul`, `Nat.xor_div_two_pow`, `Nat.xor_mod_two_pow` and
`Nat.pow_lt_pow_right`.

The compiler's slot arithmetic gives the routing coordinates.
Dropping a pair number keeps its high address bits. The child bit is placed
immediately above the fixed residue, so the two child subcubes are disjoint.
-/

@[expose] public section

namespace Obfuscation.Routing

/-- The low `r` bits of all sites in one recursion frame equal `residue`. -/
def frameAddress (r residue slot : ℕ) : ℕ := (slot / 2) * 2 ^ r + residue

theorem framePort_at {q : ℕ} (r : Fin (bM q)) (residue slot : ℕ) (isOut : Bool)
    (bound : frameAddress r.val residue slot < siteCount q) :
    framePort r residue slot isOut = some
      ⟨if isOut then .outgoing r ⟨slot % 2, Nat.mod_lt _ (by decide)⟩
        else .incoming r ⟨slot % 2, Nat.mod_lt _ (by decide)⟩, ⟨_, bound⟩⟩ := by
  have h : slot / 2 * 2 ^ r.val + residue < siteCount q := bound
  rw [framePort, dite_eq_left h]
  rfl

theorem framePort_bound {q : ℕ} {r : Fin (bM q)} {residue slot : ℕ} {isOut : Bool} {v : Position q}
    (run : framePort r residue slot isOut = some v) : frameAddress r.val residue slot < siteCount q := by
  by_contra noFit
  change ¬(slot / 2 * 2 ^ r.val + residue < siteCount q) at noFit
  simp [framePort, noFit] at run

theorem frameAddress_bound {q r layers residue slot : ℕ} (width : r + layers = bM q)
    (inside : residue < 2 ^ r) (slotBound : slot < 2 * 2 ^ layers) :
    frameAddress r residue slot < siteCount q := by
  have site : slot / 2 < 2 ^ layers := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
    (by simpa only [Nat.mul_comm] using slotBound)
  rw [frameAddress]
  calc
    _ < (slot / 2 + 1) * 2 ^ r := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left inside _
    _ ≤ 2 ^ layers * 2 ^ r := Nat.mul_le_mul_right _ site
    _ = _ := by rw [Nat.mul_comm, ← Nat.pow_add, width]

theorem frameAddress_mod {r residue slot : ℕ} (inside : residue < 2 ^ r) :
    frameAddress r residue slot % 2 ^ r = residue := by
  exact Nat.mul_add_mod_of_lt inside

theorem frameAddress_div {r residue slot : ℕ} (inside : residue < 2 ^ r) :
    frameAddress r residue slot / 2 ^ r = slot / 2 := by
  rw [frameAddress, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt inside, Nat.add_zero]

theorem frameAddress_bit {r residue slot : ℕ} (inside : residue < 2 ^ r) :
    (frameAddress r residue slot).testBit r = decide ((slot / 2) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, frameAddress_div inside]

theorem frameAddress_pair {r residue slot : ℕ} (inside : residue < 2 ^ r) :
    frameAddress r residue slot / 2 ^ (r + 1) = slot / 4 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, frameAddress_div inside]
  omega

theorem framePort_injective {q : ℕ} {r : Fin (bM q)} {residue slotI slotJ : ℕ}
    {isOut : Bool} {v : Position q} (inside : residue < 2 ^ r.val)
    (i : framePort r residue slotI isOut = some v) (j : framePort r residue slotJ isOut = some v) :
    slotI = slotJ := by
  unfold framePort at i j
  have boundI : frameAddress r.val residue slotI < siteCount q := by
    by_contra bad
    simp [frameAddress] at bad
    simp [bad] at i
  have boundJ : frameAddress r.val residue slotJ < siteCount q := by
    by_contra bad
    simp [frameAddress] at bad
    simp [bad] at j
  change slotI / 2 * 2 ^ r.val + residue < siteCount q at boundI
  change slotJ / 2 * 2 ^ r.val + residue < siteCount q at boundJ
  simp only [dite_eq_left boundI, Option.some.injEq] at i
  simp only [dite_eq_left boundJ, Option.some.injEq] at j
  have equal := i.trans j.symm
  have addresses := congrArg (fun u : Position q => u.site.val / 2 ^ r.val) equal
  change frameAddress r.val residue slotI / 2 ^ r.val = frameAddress r.val residue slotJ / 2 ^ r.val at addresses
  rw [frameAddress_div inside, frameAddress_div inside] at addresses
  have tracks := congrArg Position.track equal
  cases isOut <;> simp at tracks <;> omega

private theorem site_eq_of_pair_coordinates {q : ℕ} (r : Fin (bM q)) {u v : Site q}
    (low : u.val % 2 ^ r.val = v.val % 2 ^ r.val)
    (high : u.val / 2 ^ (r.val + 1) = v.val / 2 ^ (r.val + 1))
    (bit : u.val.testBit r.val = v.val.testBit r.val) : u = v := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at high
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at bit
  have mid : u.val / 2 ^ r.val % 2 = v.val / 2 ^ r.val % 2 := by
    by_cases hu : u.val / 2 ^ r.val % 2 = 1 <;> by_cases hv : v.val / 2 ^ r.val % 2 = 1 <;>
      simp [hu, hv] at bit <;> omega
  have quotient : u.val / 2 ^ r.val = v.val / 2 ^ r.val := by omega
  apply Fin.ext
  calc
    u.val = u.val / 2 ^ r.val * 2 ^ r.val + u.val % 2 ^ r.val := (Nat.div_add_mod' ..).symm
    _ = _ := by rw [low, quotient, Nat.div_add_mod']

/-- Within one pair of sites, the bit at the pair's level identifies the member. -/
theorem pairSite_of_coordinates {q : ℕ} (r : Fin (bM q)) {u v : Site q}
    (low : u.val % 2 ^ r.val = v.val % 2 ^ r.val)
    (high : u.val / 2 ^ (r.val + 1) = v.val / 2 ^ (r.val + 1)) :
    pairSite r (v.val.testBit r.val) u = v := by
  have higherPow : 2 ^ r.val < 2 ^ (r.val + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  apply site_eq_of_pair_coordinates r
  · rcases pairSite_eq_or_flip r (v.val.testBit r.val) u with same | flipped
    · rwa [same]
    · rw [flipped, show (flipSite r u).val = u.val ^^^ 2 ^ r.val from rfl, Nat.xor_mod_two_pow,
        Nat.mod_self, Nat.xor_zero, low]
  · rcases pairSite_eq_or_flip r (v.val.testBit r.val) u with same | flipped
    · rwa [same]
    · rw [flipped, show (flipSite r u).val = u.val ^^^ 2 ^ r.val from rfl, Nat.xor_div_two_pow,
        Nat.div_eq_of_lt higherPow, Nat.xor_zero, high]
  · exact pairSite_bit ..

/-- The lower pair member for a source and target in the same pair is the source. -/
theorem frameTurn_candidate {q : ℕ} (r : Fin (bM q)) {residue source target : ℕ}
    (inside : residue < 2 ^ r.val) (forward : source / 2 < target / 2) (samePair : source / 4 = target / 4)
    {u v : Position q} (atSource : framePort r residue source true = some u)
    (atTarget : framePort r residue target false = some v) : Candidate u v := by
  have su := framePort_bound atSource
  have sv := framePort_bound atTarget
  rw [framePort_at r residue source true su] at atSource
  rw [framePort_at r residue target false sv] at atTarget
  obtain rfl := Option.some.inj atSource
  obtain rfl := Option.some.inj atTarget
  have half : source / 2 / 2 = target / 2 / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact samePair
  have low : (frameAddress r.val residue source).testBit r.val = false := by
    rw [frameAddress_bit inside, decide_eq_false_iff_not]
    omega
  have high : (frameAddress r.val residue target).testBit r.val = true := by
    rw [frameAddress_bit inside, decide_eq_true_eq]
    omega
  let y : Site q := ⟨frameAddress r.val residue source, su⟩
  let z : Site q := ⟨frameAddress r.val residue target, sv⟩
  have hPair := pairSite_of_coordinates r (u := y) (v := z)
    (by change frameAddress _ _ _ % _ = frameAddress _ _ _ % _; rw [frameAddress_mod inside, frameAddress_mod inside])
    (by change frameAddress _ _ _ / _ = frameAddress _ _ _ / _; rwa [frameAddress_pair inside, frameAddress_pair inside])
  have zFlip : flipSite r y = z := by
    change y.val.testBit r.val = false at low
    change z.val.testBit r.val = true at high
    simpa [pairSite, low, high] using hPair
  change Candidate ⟨.outgoing r ⟨source % 2, _⟩, y⟩ ⟨.incoming r ⟨target % 2, _⟩, z⟩
  rw [← zFlip]
  exact (candidate_iff_edge ..).2 ⟨_, W6Edge.turn _ _ _ _ low⟩

/-- Moving a slot to a child keeps the pair index and sets the pair bit to `child`. -/
theorem frameAddress_child {r residue slot color : ℕ} (inside : residue < 2 ^ r) (col : color < 4) :
    let up := frameAddress (r + 1) (residue + (color / 2) * 2 ^ r) (2 * (slot / 4) + color % 2)
    up % 2 ^ r = residue ∧ up / 2 ^ (r + 1) = slot / 4 := by
  have port : (2 * (slot / 4) + color % 2) / 2 = slot / 4 := by omega
  have child : color / 2 < 2 := by omega
  have nextInside : residue + (color / 2) * 2 ^ r < 2 ^ (r + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    have h := Nat.mul_le_mul_right (2 ^ r) (show color / 2 ≤ 1 by omega)
    rw [Nat.one_mul] at h
    omega
  constructor
  · change ((2 * (slot / 4) + color % 2) / 2 * 2 ^ (r + 1) + (residue + (color / 2) * 2 ^ r)) % 2 ^ r = _
    rw [port, Nat.pow_succ, ← Nat.mul_assoc _ (2 ^ r), Nat.mul_right_comm (slot / 4), Nat.mul_add_mod',
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt inside]
  · rw [frameAddress_div nextInside, port]

theorem frameChild_residue_lt {r residue child : ℕ} (inside : residue < 2 ^ r) (bound : child < 2) :
    residue + child * 2 ^ r < 2 ^ (r + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  have h := Nat.mul_le_mul_right (2 ^ r) (show child ≤ 1 by omega)
  rw [Nat.one_mul] at h
  omega

private theorem halfOfBit_beq (b : Bool) : (halfOfBit b == 1) = b := by cases b <;> rfl

theorem frameCrossing_candidate {q : ℕ} (r : Fin (bM q)) (hn : r.val + 1 < bM q)
    {residue slot color : ℕ} (inside : residue < 2 ^ r.val) (colourBound : color < 4)
    {isOut : Bool} {u v : Position q}
    (atParent : framePort r residue slot isOut = some u)
    (atChild : framePort ⟨r.val + 1, hn⟩ (residue + (color / 2) * 2 ^ r.val)
      (2 * (slot / 4) + color % 2) isOut = some v) :
    if isOut then Candidate u v else Candidate v u := by
  let res := residue + (color / 2) * 2 ^ r.val
  let childSlot := 2 * (slot / 4) + color % 2
  have parBound := framePort_bound atParent
  have childBound := framePort_bound atChild
  rw [framePort_at r residue slot isOut parBound] at atParent
  rw [framePort_at ⟨r.val + 1, hn⟩ res childSlot isOut childBound] at atChild
  obtain rfl := Option.some.inj atParent
  obtain rfl := Option.some.inj atChild
  let y : Site q := ⟨frameAddress r.val residue slot, parBound⟩
  let z : Site q := ⟨frameAddress (r.val + 1) res childSlot, childBound⟩
  have childCoord := frameAddress_child (slot := slot) inside colourBound
  have inPair : pairSite r (z.val.testBit r.val) y = z := pairSite_of_coordinates r
    ((frameAddress_mod inside).trans childCoord.1.symm) ((frameAddress_pair inside).trans childCoord.2.symm)
  let e := halfOfBit (y.val.testBit r.val)
  let f := halfOfBit (z.val.testBit r.val)
  let home := pairSite r false y
  have homeLow : home.val.testBit r.val = false := pairSite_bit ..
  have parent : pairSite r (e == 1) home = y := by
    rw [show (e == 1) = y.val.testBit r.val from halfOfBit_beq _, pairSite_pairSite, pairSite_eq_self]
  have child : pairSite r (f == 1) home = z := by
    rw [show (f == 1) = z.val.testBit r.val from halfOfBit_beq _, pairSite_pairSite, inPair]
  cases isOut
  · change Candidate ⟨.incoming ⟨r.val + 1, hn⟩ ⟨childSlot % 2, _⟩, z⟩
      ⟨.incoming r ⟨slot % 2, _⟩, y⟩
    refine (candidate_iff_edge ..).2 ⟨pairUse e ⟨slot % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    simpa only [parent, child] using
      (W6Edge.descent r hn home e ⟨slot % 2, Nat.mod_lt _ (by decide)⟩
        f ⟨childSlot % 2, Nat.mod_lt _ (by decide)⟩ homeLow)
  · change Candidate ⟨.outgoing r ⟨slot % 2, _⟩, y⟩
      ⟨.outgoing ⟨r.val + 1, hn⟩ ⟨childSlot % 2, _⟩, z⟩
    refine (candidate_iff_edge ..).2 ⟨pairUse f ⟨childSlot % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    simpa only [parent, child] using
      (W6Edge.ascent r hn home e ⟨slot % 2, Nat.mod_lt _ (by decide)⟩
        f ⟨childSlot % 2, Nat.mod_lt _ (by decide)⟩ homeLow)

end Obfuscation.Routing

end
