module

public import Obfuscation.Defs.FE1.CompileInstructions
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Checks reconstruction of a Boolean monomial by the compiler's one-zero probes.
Outside Lean: Mathlib.Data.List.Nodup (List.Nodup.sublist), Lean's
List.filter, List.filterMap, List.all and Array.toList equations, and
Mathlib.Algebra.BigOperators.Group.Finset.Basic (Finset.prod_insert).
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

/-- A function of the pointer readout is zero or is a product of listed bits. -/
def ProbeProduct (candidates : List BitPointer) (bound : ℕ) (f : (BitPointer → Bool) → ℤ) : Prop :=
  ∃ product : BitProduct, (∀ p ∈ product.pointers, p ∈ candidates) ∧
    product.pointers.length ≤ bound ∧ (∀ read, f read = if product.value read then 1 else 0)

namespace ProbeProduct

variable {candidates : List BitPointer} {bound a b : ℕ}
  {f g : (BitPointer → Bool) → ℤ}

theorem zero : ProbeProduct candidates bound (fun _ => 0) :=
  ⟨⟨false, []⟩, by simp, Nat.zero_le _, by simp [BitProduct.value]⟩

theorem one : ProbeProduct candidates bound (fun _ => 1) :=
  ⟨⟨true, []⟩, by simp, Nat.zero_le _, by simp [BitProduct.value]⟩

theorem bit {p : BitPointer} (hp : p ∈ candidates) :
    ProbeProduct candidates 1 (fun read => if read p then 1 else 0) :=
  ⟨⟨true, [p]⟩, by simpa only [List.mem_singleton, forall_eq] using hp, le_rfl,
    by simp [BitProduct.value]⟩

theorem mono {b : ℕ} (hf : ProbeProduct candidates a f) (h : a ≤ b) :
    ProbeProduct candidates b f := by
  obtain ⟨product, hp, hlen, he⟩ := hf
  exact ⟨product, hp, hlen.trans h, he⟩

theorem mul (hf : ProbeProduct candidates a f) (hg : ProbeProduct candidates b g) :
    ProbeProduct candidates (a + b) (fun read => f read * g read) := by
  obtain ⟨p, hp, lp, ep⟩ := hf
  obtain ⟨q, hq, lq, eq⟩ := hg
  refine ⟨⟨p.active && q.active, p.pointers ++ q.pointers⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (hp i) (hq i)
  · exact List.length_append.trans_le (Nat.add_le_add lp lq)
  · intro read
    change f read * g read = _
    rw [ep, eq]
    have hValue : (⟨p.active && q.active, p.pointers ++ q.pointers⟩ : BitProduct).value read =
        (p.value read && q.value read) := by
      simp only [BitProduct.value, List.all_append]
      ac_rfl
    rw [hValue]
    cases p.value read <;> cases q.value read <;> decide

theorem prod {ι : Type} (S : Finset ι) (fs : ι → (BitPointer → Bool) → ℤ)
    (d : ι → ℕ) (hf : ∀ i ∈ S, ProbeProduct candidates (d i) (fs i)) :
    ProbeProduct candidates (∑ i ∈ S, d i) (fun read => ∏ i ∈ S, fs i read) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using (one (candidates := candidates) (bound := 0))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end ProbeProduct

namespace DescentPlan

variable {n : ℕ}

theorem size_listProducts (candidates : List BitPointer) (entries : (BitPointer → Bool) → Fin n → ℤ) :
    (listProducts candidates entries).size = n := by
  simp [listProducts]

/-- When candidates enumerate the relevant pointers once, one-zero probes have the claimed
readout and do not increase the number of factors. -/
theorem listProducts_spec {candidates : List BitPointer} (hCandidates : candidates.Nodup)
    (entries : (BitPointer → Bool) → Fin n → ℤ) (i : Fin n) {bound : ℕ}
    (h : ProbeProduct candidates bound (fun read => entries read i)) :
    let product := ((listProducts candidates entries)[i.val]?).getD ⟨false, []⟩
    product.pointers.length ≤ bound ∧
      ∀ read, entries read i = if product.value read then 1 else 0 := by
  obtain ⟨p, hMem, hLength, hValue⟩ := h
  change ∀ read, entries read i = if p.value read then 1 else 0 at hValue
  have hGet : ((listProducts candidates entries)[i.val]?).getD ⟨false, []⟩ =
      if entries (fun _ => true) i = 0 then ⟨false, []⟩ else
        ⟨true, candidates.filter (fun bit => entries (fun key => decide (bit ≠ key)) i == 0)⟩ := by
    simp only [listProducts, List.getElem?_toArray, List.getElem?_ofFn, i.isLt, dite_eq_left,
      Option.getD_some, List.filterMap_map]
    split
    · rfl
    · congr 1
      rw [← List.filterMap_eq_filter]
      congr 1
      funext bit
      by_cases hz : entries (fun key => decide (bit ≠ key)) i = 0 <;> simp only [Option.guard, Function.comp_apply, hz, beq_iff_eq, ite_true, ite_false]
  rw [hGet]
  have hAll : entries (fun _ => true) i = if p.active then 1 else 0 := by
    rw [hValue]
    simp [BitProduct.value]
  cases hp : p.active
  · have hZero : ∀ read, entries read i = 0 := by
      intro read
      rw [hValue]
      simp [BitProduct.value, hp]
    simp [hAll, hp, BitProduct.value, hZero]
  · have hProbe (bit : BitPointer) :
        (entries (fun key => decide (bit ≠ key)) i == 0) = decide (bit ∈ p.pointers) := by
      have hNot : p.pointers.all (fun key => decide (bit ≠ key)) = !decide (bit ∈ p.pointers) := by
        rw [Bool.eq_iff_iff, List.all_eq_true]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨fun h hb => h _ hb rfl, fun hn b hb e => hn (e ▸ hb)⟩
      rw [hValue]
      simp only [BitProduct.value, hp, Bool.true_and, hNot]
      by_cases hs : bit ∈ p.pointers <;> simp [hs]
    have hFiltered : candidates.filter (fun bit => entries (fun key => decide (bit ≠ key)) i == 0) =
        candidates.filter (fun bit => decide (bit ∈ p.pointers)) := by
      congr 1
      exact funext hProbe
    simp only [hAll, hp, ite_true, Int.one_ne_zero, ite_false, hFiltered]
    let filtered := candidates.filter (fun bit => decide (bit ∈ p.pointers))
    have hFMem {bit} : bit ∈ filtered ↔ bit ∈ p.pointers := by
      simp only [filtered, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hb => ⟨hMem _ hb, hb⟩⟩
    have hNodup : filtered.Nodup := hCandidates.sublist (List.filter_sublist (l := candidates))
    have hLength' : filtered.length ≤ p.pointers.length :=
      hNodup.length_le_of_subset fun _ h => hFMem.mp h
    refine ⟨hLength'.trans hLength, fun read => ?_⟩
    rw [hValue]
    have hAllEq : filtered.all read = p.pointers.all read := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h b hb => h b (hFMem.mpr hb), fun h b hb => h b (hFMem.mp hb)⟩
    simp only [BitProduct.value, hp, Bool.true_and]
    rw [hAllEq]

end DescentPlan

end Obfuscation.FE1

end
