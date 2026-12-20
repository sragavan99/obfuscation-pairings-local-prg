module

public import Obfuscation.Defs.Pairing
public import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n b w : ℕ} {s : Set (BooleanFunction n)}

/-- Field codecs used by the circuit proofs, with the same low-bit order as the frozen format. -/
def quadScalarWord (b : ℕ) {p : ℕ} (a : ZMod p) : BitVec b := BitVec.ofNat b a.val

theorem quadScalarWord_toNat {p : ℕ} [NeZero p] (hp : p ≤ 2 ^ b) (a : ZMod p) :
    (quadScalarWord b a).toNat = a.val := by
  simp [quadScalarWord, Nat.mod_eq_of_lt (a.val_lt.trans_le hp)]

theorem quadScalarWord_bit {p : ℕ} (a : ZMod p) (i : Fin b) :
    (quadScalarWord b a).getLsbD i = pairingNatWord b a.val i := by
  simp only [quadScalarWord, pairingNatWord, BitVec.getLsbD_ofNat, i.isLt, decide_true, Bool.true_and]

/-- Reduce a word already below twice the modulus. -/
def quadReduceOnce (p : BitVec b) (z : BitVec (b + 1)) : BitVec b :=
  let P := p.setWidth (b + 1)
  (if z.ult P then z else z - P).setWidth b

theorem quadReduceOnce_toNat (p : BitVec b) (z : BitVec (b + 1))
    (hz : z.toNat < 2 * p.toNat) :
    (quadReduceOnce p z).toNat = z.toNat % p.toNat := by
  have hp₂ : (p.setWidth (b + 1)).toNat = p.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact p.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  unfold quadReduceOnce
  simp only [BitVec.toNat_setWidth, BitVec.ult_eq_decide, hp₂, decide_eq_true_eq]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (h.trans p.isLt)]
  · have hle : p.toNat ≤ z.toNat := Nat.le_of_not_gt h
    have hlt : z.toNat - p.toNat < p.toNat := by omega
    have hle' : p.setWidth (b + 1) ≤ z := by
      change (p.setWidth (b + 1)).toNat ≤ z.toNat
      rw [hp₂]
      exact hle
    rw [BitVec.toNat_sub_of_le hle', hp₂,
      Nat.mod_eq_of_lt (hlt.trans p.isLt), Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]

theorem quadReduceOnce_synthesis (p : BitString n → BitVec b) (z : BitString n → BitVec (b + 1))
    (hp : wordWires p ⊆ s) (hz : wordWires z ⊆ s) (hfalse : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => quadReduceOnce (p x) (z x)) (22 * (b + 1) + 3) := by
  let P := fun x => (p x).setWidth (b + 1)
  let flag := fun x => (z x).ult (P x)
  let diff := fun x => z x - P x
  have hP : wordWires P ⊆ s := wordWires_setWidth_subset hp hfalse
  have hflag := Synthesis.word_ult z P (fun i => hz ⟨i, rfl⟩) (fun i => hP ⟨i, rfl⟩)
  have hdiff := Synthesis.word_sub (s := s ∪ {flag}) z P
    (fun i => Or.inl (hz ⟨i, rfl⟩)) (fun i => Or.inl (hP ⟨i, rfl⟩))
  have hmux := Synthesis.word_mux (s := (s ∪ {flag}) ∪ wordWires diff) z diff flag
    (Or.inl (Or.inr rfl)) (fun i => Or.inl (Or.inl (hz ⟨i, rfl⟩))) (fun i => Or.inr ⟨i, rfl⟩)
  have hset := wordWires_setWidth_subset (v := b) (s :=
    ((s ∪ {flag}) ∪ wordWires diff) ∪ wordWires (fun x => if flag x then z x else diff x))
    Set.subset_union_right (Or.inl (Or.inl (Or.inl hfalse)))
  exact ((hflag.trans (hdiff.trans (hmux.trans (Synthesis.of_subset hset)))).mono
    Set.Subset.rfl Set.Subset.rfl (by omega))

/-- Binary long division, retaining only the remainder, has one conditional subtraction per bit. -/
def quadRemainder (p : BitVec b) : {w : ℕ} → BitVec w → BitVec b
  | 0, _ => 0
  | w + 1, x => quadReduceOnce p
      ((quadRemainder p (x.extractLsb' 1 w)).concat (x.getLsbD 0))

theorem quadRemainder_toNat (p : BitVec b) (hp : 0 < p.toNat) :
    ∀ {w : ℕ} (x : BitVec w), (quadRemainder p x).toNat = x.toNat % p.toNat := by
  intro w
  induction w with
  | zero => intro x; simp [quadRemainder, BitVec.eq_nil x]
  | succ w ih =>
    intro x
    let high := x.extractLsb' 1 w
    let bit := x.getLsbD 0
    have hx : x = high.concat bit := BitVec.concat_extractLsb'_getLsb.symm
    have hhi := ih high
    have hbound : ((quadRemainder p high).concat bit).toNat < 2 * p.toNat := by
      rw [BitVec.toNat_concat, hhi]
      have hrem := Nat.mod_lt high.toNat hp
      have hbit := Bool.toNat_lt bit
      omega
    rw [quadRemainder, quadReduceOnce_toNat _ _ hbound, BitVec.toNat_concat, hhi]
    conv_rhs => rw [hx, BitVec.toNat_concat]
    rw [Nat.add_mod, Nat.add_mod (a := high.toNat * 2), Nat.mul_mod (a := high.toNat),
      Nat.mul_mod (a := high.toNat % p.toNat), Nat.mod_mod]

theorem quadRemainder_synthesis (p : BitString n → BitVec b) (x : BitString n → BitVec w)
    (hp : wordWires p ⊆ s) (hx : wordWires x ⊆ s) (hfalse : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun z => quadRemainder (p z) (x z))
      (b + w * (22 * (b + 1) + 3)) := by
  induction w with
  | zero =>
    simpa [quadRemainder] using (Synthesis.word_const (s := s) (0 : BitVec b))
  | succ w ih =>
    let high := fun z => (x z).extractLsb' 1 w
    let rem := fun z => quadRemainder (p z) (high z)
    have hhi : wordWires high ⊆ s := by
      rintro _ ⟨i, rfl⟩
      simp only [high, BitVec.getLsbD_extractLsb', i.isLt, decide_true, Bool.true_and]
      exact hx ⟨⟨1 + i.val, by omega⟩, rfl⟩
    have hbit : (fun z => (x z).getLsbD 0) ∈ s := hx ⟨0, rfl⟩
    have hstep : wordWires (fun z => (rem z).concat ((x z).getLsbD 0)) ⊆ s ∪ wordWires rem := by
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => simp only [Fin.val_zero, BitVec.getLsbD_concat_zero]; exact Or.inl hbit
      | succ j => simp only [Fin.val_succ, BitVec.getLsbD_concat_succ]; exact Or.inr ⟨j, rfl⟩
    have hrem := ih high hhi
    have h := hrem.trans (quadReduceOnce_synthesis p _ (fun _ hb => Or.inl (hp hb)) hstep (Or.inl hfalse))
    simpa only [quadRemainder, Nat.succ_mul, Nat.add_assoc] using h

/-- Addition over the public prime order. The carry bit is retained before reduction. -/
def quadWordAdd (p a c : BitVec b) : BitVec b :=
  quadReduceOnce p (a.setWidth (b + 1) + c.setWidth (b + 1))

private theorem quadWordAdd_toNat (p a c : BitVec b)
    (h : a.toNat + c.toNat < 2 * p.toNat) :
    (quadWordAdd p a c).toNat = (a.toNat + c.toNat) % p.toNat := by
  have h'a : (a.setWidth (b + 1)).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have h'c : (c.setWidth (b + 1)).toNat = c.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact c.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hsum : (a.setWidth (b + 1) + c.setWidth (b + 1)).toNat = a.toNat + c.toNat := by
    rw [BitVec.toNat_add, h'a, h'c, Nat.mod_eq_of_lt]
    rw [pow_succ]
    have := a.isLt
    have := c.isLt
    omega
  rw [quadWordAdd, quadReduceOnce_toNat _ _ (hsum ▸ h), hsum]

theorem quadWordAdd_synthesis (p a c : BitString n → BitVec b)
    (hp : wordWires p ⊆ s) (ha : wordWires a ⊆ s) (hc : wordWires c ⊆ s)
    (hfalse : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => quadWordAdd (p x) (a x) (c x)) (34 * (b + 1) + 4) := by
  let A := fun x => (a x).setWidth (b + 1)
  let C := fun x => (c x).setWidth (b + 1)
  have hA : wordWires A ⊆ s := wordWires_setWidth_subset ha hfalse
  have hC : wordWires C ⊆ s := wordWires_setWidth_subset hc hfalse
  have hadd := Synthesis.word_add A C (fun i => hA ⟨i, rfl⟩) (fun i => hC ⟨i, rfl⟩)
  exact (hadd.trans (quadReduceOnce_synthesis p _ (fun _ hi => Or.inl (hp hi))
    Set.subset_union_right (Or.inl hfalse))).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Subtraction over the public prime order. -/
def quadWordSub (p a c : BitVec b) : BitVec b := quadWordAdd p a (p - c)

theorem quadWordSub_synthesis (p a c : BitString n → BitVec b)
    (hp : wordWires p ⊆ s) (ha : wordWires a ⊆ s) (hc : wordWires c ⊆ s)
    (hfalse : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => quadWordSub (p x) (a x) (c x)) (47 * (b + 1) + 5) := by
  have hsub := Synthesis.word_sub p c (fun i => hp ⟨i, rfl⟩) (fun i => hc ⟨i, rfl⟩)
  exact (hsub.trans (quadWordAdd_synthesis p a _ (fun _ hi => Or.inl (hp hi))
    (fun _ hi => Or.inl (ha hi)) Set.subset_union_right (Or.inl hfalse))).mono
    Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Multiplication over the public prime order. -/
def quadWordMul (p a c : BitVec b) : BitVec b :=
  quadRemainder p (a.setWidth (b + b) * c.setWidth (b + b))

theorem quadWordMul_synthesis (p a c : BitString n → BitVec b)
    (hp : wordWires p ⊆ s) (ha : wordWires a ⊆ s) (hc : wordWires c ⊆ s)
    (hfalse : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => quadWordMul (p x) (a x) (c x))
      (304 * (b + 1) ^ 2) := by
  have hmul := Synthesis.word_mul_karatsuba a c (fun i => ha ⟨i, rfl⟩) (fun i => hc ⟨i, rfl⟩) hfalse
  refine (hmul.trans (quadRemainder_synthesis p _ (fun _ hi => Or.inl (hp hi))
    Set.subset_union_right (Or.inl hfalse))).mono Set.Subset.rfl Set.Subset.rfl ?_
  have hk := Karatsuba.gates_add_one_lt b
  nlinarith

private theorem quadWordMul_toNat (p a c : BitVec b) (hp : 0 < p.toNat) :
    (quadWordMul p a c).toNat = (a.toNat * c.toNat) % p.toNat := by
  have hpow : (2 : ℕ) ^ (b + b) = 2 ^ b * 2 ^ b := pow_add ..
  have bound : 2 ^ b ≤ (2 : ℕ) ^ (b + b) := (Nat.pow_le_pow_right (by decide) (by omega))
  have hmul : a.toNat * c.toNat < 2 ^ (b + b) := by
    rw [hpow]
    exact Nat.mul_lt_mul_of_lt_of_le a.isLt c.isLt.le (Nat.two_pow_pos b)
  rw [quadWordMul, quadRemainder_toNat p hp, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a.isLt.trans_le bound),
    Nat.mod_eq_of_lt (c.isLt.trans_le bound), Nat.mod_eq_of_lt hmul]

theorem quadWordAdd_correct {p : ℕ} [NeZero p] (hp : p < 2 ^ b) (a c : ZMod p) :
    quadWordAdd (BitVec.ofNat b p) (quadScalarWord b a) (quadScalarWord b c) =
      quadScalarWord b (a + c) := by
  have hp' : (BitVec.ofNat b p).toNat = p := by simp [Nat.mod_eq_of_lt hp]
  have ha := quadScalarWord_toNat hp.le a
  have hc := quadScalarWord_toNat hp.le c
  have hab : (quadScalarWord b a).toNat + (quadScalarWord b c).toNat < 2 * (BitVec.ofNat b p).toNat := by
    rw [hp', ha, hc]
    have := a.val_lt
    have := c.val_lt
    omega
  apply BitVec.eq_of_toNat_eq
  rw [quadWordAdd_toNat _ _ _ hab, hp', ha, hc, quadScalarWord_toNat hp.le,
    ZMod.val_add]

theorem quadWordSub_correct {p : ℕ} [NeZero p] (hp : p < 2 ^ b) (a c : ZMod p) :
    quadWordSub (BitVec.ofNat b p) (quadScalarWord b a) (quadScalarWord b c) =
      quadScalarWord b (a - c) := by
  let P := BitVec.ofNat b p
  let A := quadScalarWord b a
  let C := quadScalarWord b c
  have hp' : P.toNat = p := by simp [P, Nat.mod_eq_of_lt hp]
  have ha : A.toNat = a.val := quadScalarWord_toNat hp.le a
  have hc : C.toNat = c.val := quadScalarWord_toNat hp.le c
  have hdiff : (P - C).toNat = p - c.val := by
    rw [BitVec.toNat_sub_of_le, hp', hc]
    show C.toNat ≤ P.toNat
    rw [hc, hp']
    exact c.val_lt.le
  have hab : A.toNat + (P - C).toNat < 2 * P.toNat := by
    rw [ha, hdiff, hp']
    have := a.val_lt
    omega
  apply BitVec.eq_of_toNat_eq
  change (quadWordAdd P A (P - C)).toNat = _
  rw [quadWordAdd_toNat _ _ _ hab, ha, hdiff, hp', quadScalarWord_toNat hp.le]
  have hneg : (((p - c.val : ℕ) : ZMod p)) = -c := by
    rw [Nat.cast_sub c.val_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  have heq : ((a.val + (p - c.val) : ℕ) : ZMod p) = a - c := by
    simp only [Nat.cast_add, ZMod.natCast_zmod_val, hneg, sub_eq_add_neg]
  rw [← heq, ZMod.val_natCast]

theorem quadWordMul_correct {p : ℕ} [NeZero p] (hp : p < 2 ^ b) (a c : ZMod p) :
    quadWordMul (BitVec.ofNat b p) (quadScalarWord b a) (quadScalarWord b c) =
      quadScalarWord b (a * c) := by
  have hp' : (BitVec.ofNat b p).toNat = p := by simp [Nat.mod_eq_of_lt hp]
  have hpos : 0 < (BitVec.ofNat b p).toNat := hp'.symm ▸ NeZero.pos p
  apply BitVec.eq_of_toNat_eq
  rw [quadWordMul_toNat _ _ _ hpos, hp', quadScalarWord_toNat hp.le,
    quadScalarWord_toNat hp.le, quadScalarWord_toNat hp.le, ZMod.val_mul]

/-- Repeated squaring from the most significant exponent bit. -/
def quadWordPow (p a : BitVec b) : {w : ℕ} → BitVec w → BitVec b
  | 0, _ => BitVec.ofNat b 1
  | w + 1, e =>
    let r := quadWordPow p a (e.extractLsb' 1 w)
    let sq := quadWordMul p r r
    if e.getLsbD 0 then quadWordMul p sq a else sq

theorem quadWordPow_correct {p : ℕ} [Fact p.Prime] (hp : p < 2 ^ b) (a : ZMod p) :
    ∀ {w : ℕ} (e : BitVec w), quadWordPow (BitVec.ofNat b p) (quadScalarWord b a) e =
      quadScalarWord b (a ^ e.toNat) := by
  intro w
  induction w with
  | zero =>
    intro e
    rw [BitVec.eq_nil e]
    change BitVec.ofNat b 1 = quadScalarWord b (a ^ 0)
    rw [pow_zero, quadScalarWord, ZMod.val_one'' (Fact.out : p.Prime).ne_one]
  | succ w ih =>
    intro e
    let high := e.extractLsb' 1 w
    let low := e.getLsbD 0
    have he : e.toNat = high.toNat * 2 + low.toNat := by
      have h : high.concat low = e := BitVec.concat_extractLsb'_getLsb
      rw [← congrArg BitVec.toNat h, BitVec.toNat_concat]
    rw [quadWordPow, ih]
    dsimp only
    rw [quadWordMul_correct hp]
    change (if low then _ else _) = _
    rw [he, pow_add, pow_mul]
    split_ifs with h
    · rw [quadWordMul_correct hp, h, Bool.toNat_true, pow_one, pow_two]
    · have h' : low = false := Bool.eq_false_iff.mpr h
      rw [h', Bool.toNat_false, pow_zero, mul_one, pow_two]

theorem quadWordPow_synthesis (p a : BitString n → BitVec b) (e : BitString n → BitVec w)
    (hp : wordWires p ⊆ s) (ha : wordWires a ⊆ s) (he : wordWires e ⊆ s)
    (hfalse : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => quadWordPow (p x) (a x) (e x))
      (b + w * (608 * (b + 1) ^ 2 + 4 * b)) := by
  induction w with
  | zero => simpa [quadWordPow] using Synthesis.word_const (s := s) (BitVec.ofNat b 1)
  | succ w ih =>
    let high := fun x => (e x).extractLsb' 1 w
    let r := fun x => quadWordPow (p x) (a x) (high x)
    let sq := fun x => quadWordMul (p x) (r x) (r x)
    let prod := fun x => quadWordMul (p x) (sq x) (a x)
    let flag := fun x => (e x).getLsbD 0
    have hhi : wordWires high ⊆ s := by
      rintro _ ⟨i, rfl⟩
      simp only [high, BitVec.getLsbD_extractLsb', i.isLt, decide_true, Bool.true_and]
      exact he ⟨⟨1 + i.val, by omega⟩, rfl⟩
    have hflag : flag ∈ s := he ⟨0, rfl⟩
    have hr := ih high hhi
    have hs := quadWordMul_synthesis (s := s ∪ wordWires r) p r r (fun _ hi => Or.inl (hp hi))
      Set.subset_union_right Set.subset_union_right (Or.inl hfalse)
    have hm := quadWordMul_synthesis (s := (s ∪ wordWires r) ∪ wordWires sq) p sq a
      (fun _ hi => Or.inl (Or.inl (hp hi))) Set.subset_union_right
      (fun _ hi => Or.inl (Or.inl (ha hi))) (Or.inl (Or.inl hfalse))
    have hy := Synthesis.word_mux (s := ((s ∪ wordWires r) ∪ wordWires sq) ∪ wordWires prod)
      prod sq flag (Or.inl (Or.inl (Or.inl hflag))) (fun i => Or.inr ⟨i, rfl⟩)
      (fun i => Or.inl (Or.inr ⟨i, rfl⟩))
    refine (hr.trans (hs.trans (hm.trans hy))).mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- Inversion on nonzero inputs by Fermat's little theorem. -/
def quadWordInv (p a : BitVec b) : BitVec b := quadWordPow p a (p - BitVec.ofNat b 2)

theorem quadWordInv_correct {p : ℕ} [Fact p.Prime] (hp : p < 2 ^ b) {a : ZMod p} (ha : a ≠ 0) :
    quadWordInv (BitVec.ofNat b p) (quadScalarWord b a) = quadScalarWord b a⁻¹ := by
  have hp₂ : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2 : (BitVec.ofNat b 2).toNat = 2 := by simp [Nat.mod_eq_of_lt (hp₂.trans_lt hp)]
  have hP : (BitVec.ofNat b p).toNat = p := by simp [Nat.mod_eq_of_lt hp]
  have hle : BitVec.ofNat b 2 ≤ BitVec.ofNat b p := by
    change (BitVec.ofNat b 2).toNat ≤ (BitVec.ofNat b p).toNat
    rwa [h2, hP]
  rw [quadWordInv, quadWordPow_correct hp, BitVec.toNat_sub_of_le hle, hP, h2]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

theorem quadWordInv_synthesis (p a : BitString n → BitVec b)
    (hp : wordWires p ⊆ s) (ha : wordWires a ⊆ s) (hfalse : (fun _ => false) ∈ s) :
    Synthesis interpretation s (wordWires fun x => quadWordInv (p x) (a x)) (624 * (b + 1) ^ 3) := by
  let two := fun _ : BitString n => BitVec.ofNat b 2
  let exponent := fun x => p x - two x
  have htwo := Synthesis.word_const (s := s) (BitVec.ofNat b 2)
  have he := Synthesis.word_sub (s := s ∪ wordWires two) p two
    (fun i => Or.inl (hp ⟨i, rfl⟩)) (fun i => Or.inr ⟨i, rfl⟩)
  have hh := quadWordPow_synthesis (s := (s ∪ wordWires two) ∪ wordWires exponent) p a exponent
    (fun _ hi => Or.inl (Or.inl (hp hi))) (fun _ hi => Or.inl (Or.inl (ha hi)))
    Set.subset_union_right (Or.inl (Or.inl hfalse))
  exact (htwo.trans (he.trans hh)).mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)

end Obfuscation

end
