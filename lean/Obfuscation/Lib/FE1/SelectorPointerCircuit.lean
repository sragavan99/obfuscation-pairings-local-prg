module

public import Obfuscation.Lib.FE1.SelectorHonestCircuit
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Checks live-field weighted pointers and the Boolean products used in the base input lists.
Outside Lean: Mathlib's `ZMod.ringEquivCongr_val`, `ZMod.val_lt`, and `Nat.pow_le_pow_right`,
and Lean's `List.all_cons` and `Nat.testBit_lt_two_pow`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {α : Type} {n κ ell : ℕ} {F : def_pairing} {src : α → def_bits n}

namespace SelectorPointerCircuit

/-- Read an arbitrary bit of the canonical scalar residue. Out-of-width bits are zero. -/
theorem scalarBit (K : QuadProcessor F κ src) {a : (x : α) → K.Scalar x} {c : ℕ}
    (ha : K.ScalarComputes a c) (bit : ℕ) :
    QuadComputes src (fun x (_ : Fin 1) => (a x).val.testBit bit) c := by
  by_cases hbit : bit < F.scalarLength κ
  · exact (ha.select fun _ => ⟨bit, hbit⟩).eq_output (fun _ => rfl)
  · refine (QuadComputes.zero.budget (Nat.zero_le c)).eq_output ?_
    intro x
    funext _
    have hp : (a x).val < 2 ^ F.scalarLength κ := (a x).val_lt.trans ((F.format κ).orderFits (K.desc x))
    exact (Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hbit)))).symm

/-- Decode the public invocation and item coordinates before reading one repaired weight. -/
def weightOnTape (node : SelectionInstructions)
    (words : SelectorDrawWords F κ node.matchingCap ell (Fin node.grids) (Fin node.matchings))
    (next : F.Desc κ) (invocation item bit : ℕ) (grid : Bool) : Bool :=
  let index := selectorInvocationEquiv F κ node.matchingCap
  let tape := words.toCoins next next
  if hn : invocation < selectorInvocationCount (F.elementLength .one κ) (F.elementLength .two κ) node.matchingCap then
    let slot := index.symm ⟨invocation, hn⟩
    if grid then
      if hi : item < node.grids then (tape.matrix slot.2.1 ⟨item, hi⟩ slot.1.1 slot.2.2.1 slot.2.2.2).val.testBit bit
      else false
    else if hi : item < node.matchings then (tape.column slot.2.1 ⟨item, hi⟩ slot.1.2 slot.2.2.2).val.testBit bit
    else false
  else false

/-- A weighted pointer charges at most the two repair budgets. -/
def weightCost (F : def_pairing) (κ ell : ℕ) : ℕ :=
  SelectorHonestCircuit.matrixCost F κ ell + SelectorHonestCircuit.columnCost F κ ell

/-- One live-field Boolean output, for any valid or defaulting public address. -/
theorem weightOnTape_computes (K : QuadProcessor F κ src) (node : SelectionInstructions)
    (words : SelectorDrawWords F κ node.matchingCap ell (Fin node.grids) (Fin node.matchings))
    (invocation item bit : ℕ) (grid : Bool) :
    QuadComputes src (fun x (_ : Fin 1) => weightOnTape node words (K.desc x) invocation item bit grid)
      (weightCost F κ ell) := by
  let index := selectorInvocationEquiv F κ node.matchingCap
  by_cases hn : invocation < selectorInvocationCount (F.elementLength .one κ) (F.elementLength .two κ) node.matchingCap
  · let slot := index.symm ⟨invocation, hn⟩
    cases grid
    · by_cases hi : item < node.matchings
      · have h := scalarBit K (SelectorHonestCircuit.column K (words.column slot.2.1 ⟨item, hi⟩ slot.1.2)
          slot.2.2.2) bit
        exact (h.budget (Nat.le_add_left _ _)).eq_output fun x => by
          simp only [weightOnTape, dite_eq_left hn, Bool.false_eq_true, ite_false, dite_eq_left hi]
          rfl
      · exact (QuadComputes.zero.budget (Nat.zero_le _)).eq_output fun x => by
          simp only [weightOnTape, dite_eq_left hn, Bool.false_eq_true, ite_false, dite_eq_right hi]
    · by_cases hi : item < node.grids
      · have h := scalarBit K (SelectorHonestCircuit.matrix K (words.matrix slot.2.1 ⟨item, hi⟩ slot.1.1)
          slot.2.2.1 slot.2.2.2) bit
        exact (h.budget (Nat.le_add_right _ _)).eq_output fun x => by
          simp only [weightOnTape, dite_eq_left hn, ite_true, dite_eq_left hi]
          rfl
      · exact (QuadComputes.zero.budget (Nat.zero_le _)).eq_output fun x => by
          simp only [weightOnTape, dite_eq_left hn, ite_true, dite_eq_right hi]
  · exact (QuadComputes.zero.budget (Nat.zero_le _)).eq_output fun x => by
      simp only [weightOnTape, dite_eq_right hn]

private theorem bitAnd {f g : α → Bool} {a b : ℕ}
    (hf : QuadComputes src (fun x (_ : Fin 1) => f x) a)
    (hg : QuadComputes src (fun x (_ : Fin 1) => g x) b) :
    QuadComputes src (fun x (_ : Fin 1) => f x && g x) (a + b + 4) := by
  have h := hf.mux hg QuadComputes.zero
  refine (h.eq_output ?_).budget (by omega)
  intro x
  cases f x <;> rfl

private theorem pointerList (ps : List BitPointer) (read : α → BitPointer → Bool) (cap : ℕ)
    (h : ∀ p ∈ ps, QuadComputes src (fun x (_ : Fin 1) => read x p) cap) :
    QuadComputes src (fun x (_ : Fin 1) => ps.all (read x)) (ps.length * (cap + 4) + 1) := by
  induction ps with
  | nil => simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add, List.all_nil] using
      (QuadComputes.const (src := src) (fun _ : Fin 1 => true))
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine (bitAnd hp ht).budget ?_
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- A public bit product is compiled by conjunctions of its live pointers. -/
theorem bitProduct (p : BitProduct) (read : α → BitPointer → Bool) (cap : ℕ)
    (h : ∀ q ∈ p.pointers, QuadComputes src (fun x (_ : Fin 1) => read x q) cap) :
    QuadComputes src (fun x (_ : Fin 1) => p.value (read x)) (p.pointers.length * (cap + 4) + 1) := by
  by_cases hp : p.active
  · exact (pointerList p.pointers read cap h).eq_output fun x => by simp [BitProduct.value, hp]
  · exact (QuadComputes.zero.budget (Nat.zero_le _)).eq_output fun x => by
      cases hAct : p.active
      · simp [BitProduct.value, hAct]
      · exact (hp hAct).elim

end SelectorPointerCircuit

end Obfuscation.FE1

end
