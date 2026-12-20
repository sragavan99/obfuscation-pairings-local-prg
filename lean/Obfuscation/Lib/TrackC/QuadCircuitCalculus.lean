module

public import Obfuscation.Lib.TrackC.QuadScalarArithmetic
public import Obfuscation.Lib.TrackC.QuadHybridAlgebra
public import CslibFrontier.Foundations.Data.BitString.BitVec
import Obfuscation.Lib.CircuitSize

@[expose] public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Coordinate functions of a Boolean word computation. -/
def quadWordBits {n w : ℕ} (f : def_bits n → def_bits w) : Set (BooleanFunction n) :=
  Set.range fun j x => f x j

/-- Gate budget for a word computation on well-formed inputs, with a shared zero wire.
Inputs outside the range of `source` may produce any output. -/
def QuadComputes {α : Type} {n w : ℕ} (source : α → def_bits n)
    (output : α → def_bits w) (cost : ℕ) : Prop :=
  ∃ f : def_bits n → def_bits w,
    Synthesis interpretation (inputs n ∪ {fun _ => false}) (quadWordBits f) cost ∧
      ∀ x, f (source x) = output x

namespace QuadComputes

variable {α : Type} {n w : ℕ} {src : α → def_bits n} {f : α → def_bits w} {cost : ℕ}

theorem of_bits {F : def_bits n → def_bits w} (h : ∀ x, F (src x) = f x)
    (hF : Synthesis interpretation (inputs n ∪ {fun _ => false}) (quadWordBits F) cost) :
    QuadComputes src f cost := ⟨F, hF, h⟩

theorem budget (h : QuadComputes src f cost) {bound : ℕ} (hle : cost ≤ bound) :
    QuadComputes src f bound := by
  obtain ⟨F, hs, he⟩ := h
  exact ⟨F, hs.mono Set.Subset.rfl Set.Subset.rfl hle, he⟩

theorem eq_output (h : QuadComputes src f cost) {f' : α → def_bits w}
    (heq : ∀ x, f x = f' x) : QuadComputes src f' cost := by
  simpa only [show f = f' from funext heq] using h

theorem project (wires : Fin w → Fin n) :
    QuadComputes src (fun x i => src x (wires i)) 0 := by
  refine of_bits (F := fun x i => x (wires i)) (fun _ => rfl) (Synthesis.of_subset ?_)
  rintro _ ⟨i, rfl⟩
  exact Or.inl ⟨wires i, rfl⟩

theorem select (h : QuadComputes src f cost) {w' : ℕ} (wires : Fin w' → Fin w) :
    QuadComputes src (fun x i => f x (wires i)) cost := by
  obtain ⟨F, hs, he⟩ := h
  exact of_bits (F := fun x i => F x (wires i)) (fun x => by rw [he x])
    (hs.mono Set.Subset.rfl (by rintro _ ⟨i, rfl⟩; exact ⟨wires i, rfl⟩) le_rfl)

theorem zero : QuadComputes src (fun _ _ => false : α → def_bits w) 0 := by
  refine of_bits (F := fun _ _ => false) (fun _ => rfl) (Synthesis.of_subset ?_)
  rintro _ ⟨i, rfl⟩
  exact Or.inr rfl

theorem const (x : def_bits w) : QuadComputes src (fun _ => x) w := by
  refine of_bits (F := fun _ => x) (fun _ => rfl) ?_
  simpa only [quadWordBits, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_one] using Synthesis.family (I := interpretation) (fun j => fun _ : def_bits n => x j)
      (fun _ => 1) (fun _ => Synthesis.const _)

theorem append {w' c : ℕ} {g : α → def_bits w'} (hf : QuadComputes src f cost)
    (hg : QuadComputes src g c) : QuadComputes src (fun x => bitsAppend (f x) (g x)) (cost + c) := by
  obtain ⟨F, hF, hef⟩ := hf
  obtain ⟨G, hG, heg⟩ := hg
  refine of_bits (F := fun x => bitsAppend (F x) (G x)) (fun x => by rw [hef, heg]) ?_
  apply (hF.union hG).mono Set.Subset.rfl ?_ le_rfl
  rintro _ ⟨j, rfl⟩
  refine Fin.addCases (m := w) (n := w') (fun i => ?_) (fun i => ?_) j
  · exact Or.inl ⟨i, funext fun x => (Fin.append_left (F x) (G x) i).symm⟩
  · exact Or.inr ⟨i, funext fun x => (Fin.append_right (F x) (G x) i).symm⟩

theorem family {ι : Type} [Fintype ι] {o : ℕ}
    (words : ι → α → def_bits w) (wires : Fin o → ι × Fin w) (k : ι → ℕ)
    (h : ∀ i, QuadComputes src (words i) (k i)) :
    QuadComputes src (fun x j => words (wires j).1 x (wires j).2) (∑ i, k i) := by
  choose F hF hEq using h
  refine of_bits (F := fun x j => F (wires j).1 x (wires j).2) ?_ ?_
  · intro x
    funext j
    rw [hEq]
  · refine (Synthesis.iUnion _ _ hF).mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.mpr ⟨(wires j).1, (wires j).2, rfl⟩

theorem family_uniform {ι : Type} [Fintype ι] {o : ℕ}
    (words : ι → α → def_bits w) (wires : Fin o → ι × Fin w)
    (h : ∀ i, QuadComputes src (words i) cost) :
    QuadComputes src (fun x j => words (wires j).1 x (wires j).2) (Fintype.card ι * cost) := by
  simpa using family words wires (fun _ => cost) h

theorem via {w' : ℕ} (hf : QuadComputes src f cost) (C : def_circuit w w') :
    QuadComputes src (fun x => evalCircuit C (f x)) (cost + C.size) := by
  obtain ⟨F, hF, hEq⟩ := hf
  refine of_bits (F := fun x => evalCircuit C (F x)) (fun x => by rw [hEq]) ?_
  exact hF.trans (Synthesis.circuit C _ fun i => Or.inr ⟨i, rfl⟩)

theorem via_bounded {w' k : ℕ} {g : α → def_bits w'} (hf : QuadComputes src f cost)
    (C : def_circuit w w') (hk : C.size ≤ k) (hg : ∀ x, evalCircuit C (f x) = g x) :
    QuadComputes src g (cost + k) :=
  ((hf.via C).eq_output hg).budget (Nat.add_le_add_left hk _)

theorem exists_circuit (h : QuadComputes src f cost) :
    ∃ C : def_circuit n w, C.size ≤ cost + 1 ∧ ∀ x, evalCircuit C (src x) = f x := by
  obtain ⟨F, hF, hEq⟩ := h
  obtain ⟨C, hC, hs⟩ := ((Synthesis.const (s := inputs n) false).trans hF).exists_circuit_outputs
  exact ⟨C, by omega, fun x => (hC (src x)).trans (hEq x)⟩

theorem mux {i : α → Bool} {g : α → def_bits w} {k c : ℕ}
    (hi : QuadComputes src (fun x (_ : Fin 1) => i x) k)
    (hf : QuadComputes src f cost) (hg : QuadComputes src g c) :
    QuadComputes src (fun x => if i x then f x else g x) (k + cost + c + 4 * w) := by
  obtain ⟨I, hI, hei⟩ := hi
  obtain ⟨F, hF, hef⟩ := hf
  obtain ⟨G, hG, heg⟩ := hg
  refine of_bits (F := fun x => if I x 0 then F x else G x)
    (fun x => by rw [hei, hef, heg]) ?_
  let s := (inputs n ∪ {fun _ => false}) ∪ ((quadWordBits I ∪ quadWordBits F) ∪ quadWordBits G)
  have h : Synthesis interpretation s (quadWordBits (fun x => if I x 0 then F x else G x)) (4 * w) := by
    simpa only [quadWordBits, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_comm] using Synthesis.family (I := interpretation)
      (s := s) (fun j x => (if I x 0 then F x else G x) j) (fun _ => 4) fun j => by
        simpa only [apply_ite (fun a : def_bits w => a j)] using
          (Synthesis.mux (s := s) (Or.inr (Or.inl (Or.inl ⟨0, rfl⟩)))
            (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩))) (Or.inr (Or.inr ⟨j, rfl⟩)))
  exact ((hI.union hF).union hG).trans h

theorem sum {ι : Type} [Fintype ι] {E : α → Type} [∀ x, AddCommMonoid (E x)]
    (enc : (x : α) → E x → def_bits w) (term : ι → (x : α) → E x) {zeroCost termCost opCost : ℕ}
    (hz : QuadComputes src (fun x => enc x 0) zeroCost)
    (ht : ∀ j, QuadComputes src (fun x => enc x (term j x)) termCost)
    (hop : ∀ (v u : (x : α) → E x) {c₁ c₂ : ℕ},
      QuadComputes src (fun x => enc x (v x)) c₁ → QuadComputes src (fun x => enc x (u x)) c₂ →
      QuadComputes src (fun x => enc x (v x + u x)) (c₁ + c₂ + opCost)) :
    QuadComputes src (fun x => enc x (∑ j, term j x))
      (Fintype.card ι * (termCost + opCost) + zeroCost) := by
  classical
  have h (s : Finset ι) : QuadComputes src (fun x => enc x (∑ j ∈ s, term j x))
      (s.card * (termCost + opCost) + zeroCost) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      convert hop (term i) (fun x => ∑ j ∈ s, term j x) (ht i) ih using 1
      · simp only [Finset.sum_insert hi]
      · simp only [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
        omega
  simpa using h Finset.univ

end QuadComputes

/-- Convert the fixed-width natural word to its bit-vector reading. -/
theorem quadEquivBitVec_natWord {b value : ℕ} :
    BitString.equivBitVec (pairingNatWord b value) = BitVec.ofNat b value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitString.getLsbD_equivBitVec _ ⟨i, hi⟩, BitVec.getLsbD_ofNat]
  simp only [pairingNatWord, hi, decide_true, Bool.true_and]

private theorem quadBitVec_wordWires {n w : ℕ} (F : def_bits n → def_bits w) :
    wordWires (fun x => BitString.equivBitVec (F x)) = quadWordBits F := by
  unfold wordWires quadWordBits
  congr 1
  funext i x
  exact BitString.getLsbD_equivBitVec _ i

theorem quadCompute_scalarBinary {α : Type} {n b cp ca cc k : ℕ}
    {src : α → def_bits n} (wordP wordA wordC : α → def_bits b)
    (hp : QuadComputes src wordP cp) (ha : QuadComputes src wordA ca) (hc : QuadComputes src wordC cc)
    (op : BitVec b → BitVec b → BitVec b → BitVec b)
    (hop : ∀ (s : Set (BooleanFunction n)) (p a c : def_bits n → BitVec b),
      wordWires p ⊆ s → wordWires a ⊆ s → wordWires c ⊆ s → (fun _ => false) ∈ s →
        Synthesis interpretation s (wordWires fun x => op (p x) (a x) (c x)) k) :
    QuadComputes src (fun x (i : Fin b) => (op (BitString.equivBitVec (wordP x))
      (BitString.equivBitVec (wordA x)) (BitString.equivBitVec (wordC x))).getLsbD i)
      (cp + ca + cc + k) := by
  obtain ⟨p, hP, hep⟩ := hp
  obtain ⟨a, hA, hea⟩ := ha
  obtain ⟨c, hC, hec⟩ := hc
  let s := (inputs n ∪ {fun _ => false}) ∪ ((quadWordBits p ∪ quadWordBits a) ∪ quadWordBits c)
  have hs (f : def_bits n → def_bits b) (hf : quadWordBits f ⊆ s) :
      wordWires (fun x => BitString.equivBitVec (f x)) ⊆ s := by
    rw [quadBitVec_wordWires]
    exact hf
  have h := hop s _ _ _
    (hs p (fun _ h => Or.inr (Or.inl (Or.inl h))))
    (hs a (fun _ h => Or.inr (Or.inl (Or.inr h))))
    (hs c (fun _ h => Or.inr (Or.inr h))) (Or.inl (Or.inr rfl))
  refine QuadComputes.of_bits (F := fun x i =>
    (op (BitString.equivBitVec (p x)) (BitString.equivBitVec (a x))
      (BitString.equivBitVec (c x))).getLsbD i) (fun x => by rw [hep, hea, hec]) ?_
  exact ((hP.union hA).union hC).trans h

theorem quadCompute_scalarUnary {α : Type} {n b cp ca k : ℕ}
    {src : α → def_bits n} (wordP wordA : α → def_bits b)
    (hp : QuadComputes src wordP cp) (ha : QuadComputes src wordA ca)
    (op : BitVec b → BitVec b → BitVec b)
    (hop : ∀ (s : Set (BooleanFunction n)) (p a : def_bits n → BitVec b),
      wordWires p ⊆ s → wordWires a ⊆ s → (fun _ => false) ∈ s →
        Synthesis interpretation s (wordWires fun x => op (p x) (a x)) k) :
    QuadComputes src (fun x (i : Fin b) => (op (BitString.equivBitVec (wordP x))
      (BitString.equivBitVec (wordA x))).getLsbD i) (cp + ca + k) := by
  obtain ⟨p, hP, hep⟩ := hp
  obtain ⟨a, hA, hea⟩ := ha
  let s := (inputs n ∪ {fun _ => false}) ∪ (quadWordBits p ∪ quadWordBits a)
  have hs (f : def_bits n → def_bits b) (hf : quadWordBits f ⊆ s) :
      wordWires (fun x => BitString.equivBitVec (f x)) ⊆ s := by
    rw [quadBitVec_wordWires]
    exact hf
  have h := hop s _ _
    (hs p (fun _ h => Or.inr (Or.inl h)))
    (hs a (fun _ h => Or.inr (Or.inr h))) (Or.inl (Or.inr rfl))
  refine QuadComputes.of_bits (F := fun x i =>
    (op (BitString.equivBitVec (p x)) (BitString.equivBitVec (a x))).getLsbD i)
    (fun x => by rw [hep, hea]) ?_
  exact (hP.union hA).trans h

end Obfuscation

end
