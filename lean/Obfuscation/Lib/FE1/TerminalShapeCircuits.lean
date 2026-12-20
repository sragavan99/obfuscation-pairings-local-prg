module

public import Obfuscation.Lib.TrackC.QuadCircuitCalculus

/-!
Outside Lean: Mathlib's finite-set induction, finite cardinalities, and
the equations for `Fin.append`.
Checks that a live finite shape can select from a polynomial number of
bounded circuits, with prefix-padded output words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

/-- Place a short word at the start of a common output block. -/
def terminalPadWord {w m : ℕ} (word : def_bits w) : def_bits m :=
  fun bit => if h : bit.val < w then word ⟨bit.val, h⟩ else false

theorem terminalPadWord_prefix {w m : ℕ} (fits : w ≤ m) (word : def_bits w) :
    terminalPadWord (m := m) word ∘ Fin.castLE fits = word := by
  funext i
  simp only [Function.comp_apply, terminalPadWord, Fin.val_castLE, dite_eq_left i.isLt]

theorem terminalPadWord_computes {α : Type} {n w m cost : ℕ} {src : α → def_bits n}
    {word : α → def_bits w} (h : QuadComputes src word cost) :
    QuadComputes src (fun x => terminalPadWord (m := m) (word x)) cost := by
  let wire : Fin m → Fin (w + 1) := fun i =>
    if hi : i.val < w then Fin.castAdd 1 ⟨i.val, hi⟩ else Fin.natAdd w 0
  have hJoined := h.append (QuadComputes.zero (src := src) (w := 1))
  refine ((hJoined.select wire).eq_output fun x => ?_).budget (Nat.add_zero _).le
  funext i
  by_cases hi : i.val < w
  · simp only [wire, terminalPadWord, dite_eq_left hi, bitsAppend, Fin.append_left]
  · simp only [wire, terminalPadWord, dite_eq_right hi, bitsAppend, Fin.append_right]

/-- Evaluate every branch using the same source, then select by the live index. -/
theorem terminalShape_computes {α ι : Type} [Fintype ι] [DecidableEq ι]
    {n w guardCost branchCost : ℕ} {src : α → def_bits n}
    (pick : α → ι) (branch : ι → α → def_bits w)
    (guard : ∀ i, QuadComputes src (fun x (_ : Fin 1) => decide (pick x = i)) guardCost)
    (compute : ∀ i, QuadComputes src (branch i) branchCost) :
    QuadComputes src (fun x => branch (pick x) x)
      (Fintype.card ι * (guardCost + branchCost + 4 * w)) := by
  let word (s : Finset ι) : α → def_bits w :=
    fun x => if pick x ∈ s then branch (pick x) x else fun _ => false
  let cap := guardCost + branchCost + 4 * w
  have hs (s : Finset ι) : QuadComputes src (word s) (s.card * cap) := by
    induction s using Finset.induction_on with
    | empty => simpa only [word, Finset.notMem_empty, ite_false, Finset.card_empty, Nat.zero_mul]
        using (QuadComputes.zero (src := src) (w := w))
    | @insert i s hi ih =>
      refine ((guard i).mux (compute i) ih |>.eq_output fun x => ?_).budget ?_
      · by_cases he : pick x = i
        · simp [word, he]
        · simp [word, he]
      · rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
        dsimp only [cap]
        omega
  simpa only [word, cap, Finset.mem_univ, ite_true, Finset.card_univ] using hs Finset.univ

end Obfuscation.FE1

end
