module

public import Obfuscation.Lib.FE1.TerminalProductTerms
import Obfuscation.Lib.FE1.InstructionProducts

/-!
Outside Lean: Lean's `List.all_eq_true`, `List.filterMap_eq_filter`,
`List.filter_map`, and finite array read laws. Checks canonical serialization
of an explicit monomial against the frozen one-zero probe computation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork

private theorem bitPointer_raw_injective : Function.Injective BitPointer.raw := by
  intro p q h
  cases p <;> cases q <;> simp_all [BitPointer.raw]

def terminalTypedProduct (candidates : List BitPointer) (term : TerminalMonomial) : BitProduct :=
  term.elim ⟨false, []⟩ (fun factors => ⟨true, candidates.filter (fun bit => decide (bit ∈ factors))⟩)

theorem terminalCanonicalProduct_eq (candidates : List BitPointer) (term : TerminalMonomial) :
    terminalCanonicalProduct (candidates.map BitPointer.raw) (terminalRawMonomial term) =
      (terminalTypedProduct candidates term).raw := by
  cases term with
  | none => rfl
  | some ps =>
    simp only [terminalCanonicalProduct, terminalRawMonomial, terminalTypedProduct, Option.map_some,
      Option.elim_some, BitProduct.raw, List.filter_map]
    congr 2
    apply List.filter_congr
    intro p _
    simp only [Function.comp_apply, decide_eq_decide]
    constructor
    · intro hp
      obtain ⟨q, hq, hEq⟩ := List.mem_map.mp hp
      exact (bitPointer_raw_injective hEq) ▸ hq
    · exact fun hp => List.mem_map_of_mem hp

theorem terminalTypedProduct_eq_listProducts {n : ℕ} (candidates : List BitPointer)
    (entries : (BitPointer → Bool) → Fin n → ℤ) (i : Fin n) (term : TerminalMonomial)
    (hValue : ∀ read, entries read i = term.value read) :
    ((DescentPlan.listProducts candidates entries)[i.val]?).getD ⟨false, []⟩ =
      terminalTypedProduct candidates term := by
  have hGet : ((DescentPlan.listProducts candidates entries)[i.val]?).getD ⟨false, []⟩ =
      if entries (fun _ => true) i = 0 then ⟨false, []⟩ else
        ⟨true, candidates.filter (fun bit => entries (fun key => decide (bit ≠ key)) i == 0)⟩ := by
    simp only [DescentPlan.listProducts, List.getElem?_toArray, List.getElem?_ofFn, i.isLt,
      dite_eq_left, Option.getD_some, List.filterMap_map]
    split
    · rfl
    · congr 1
      rw [← List.filterMap_eq_filter]
      congr 1
      funext bit
      by_cases hz : entries (fun key => decide (bit ≠ key)) i = 0 <;>
        simp only [Option.guard, Function.comp_apply, hz, beq_iff_eq, ite_true, ite_false]
  rw [hGet, hValue]
  cases term with
  | none => rfl
  | some ps =>
    have hTrue : ps.all (fun _ => true) = true := List.all_eq_true.mpr (fun _ _ => rfl)
    simp only [TerminalMonomial.value, Option.elim_some, hTrue, ite_true,
      Int.one_ne_zero, ite_false, terminalTypedProduct]
    congr 1
    apply List.filter_congr
    intro bit _
    rw [hValue]
    have hNot : ps.all (fun key => decide (bit ≠ key)) = !decide (bit ∈ ps) := by
      rw [Bool.eq_iff_iff, List.all_eq_true]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨fun h hb => h _ hb rfl, fun hn b hb e => hn (e ▸ hb)⟩
    simp only [TerminalMonomial.value, Option.elim_some, hNot]
    by_cases hb : bit ∈ ps <;> simp [hb]

end Obfuscation.FE1

end
