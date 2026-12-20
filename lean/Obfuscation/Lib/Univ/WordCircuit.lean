module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Computability.Circuit.Boolean.BitBlast
public import CslibFrontier.Foundations.Data.BitString.BitVec
import Obfuscation.Lib.CircuitSize

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib Cslib.Circuits

/-- A register stores a fixed-width unsigned word. Each full-basis gate applies a
fixed unary or binary function to register values. -/
abbrev Register (width : ℕ) := BitVec width

abbrev RegisterFn (n width : ℕ) := (Fin n → Register width) → Register width

abbrev RegisterSynthesis {n width : ℕ} :=
  @Synthesis (fullSignature 2 (Register width)) (Register width) n fullInterpretation

namespace RegisterSynthesis

variable {n width : ℕ} {s : Set (RegisterFn n width)}

theorem const (c : Register width) : RegisterSynthesis s {fun _ => c} 1 :=
  Synthesis.nullary (I := fullInterpretation (k := 2)) (.con c) rfl

theorem map {f : RegisterFn n width} (hf : f ∈ s) (op : Register width → Register width) :
    RegisterSynthesis s {fun x => op (f x)} 1 := by
  let gate : FullOp 2 (Register width) := .fn fun z => op (z 0)
  exact Synthesis.gate (I := fullInterpretation (k := 2)) gate (fun _ => f) (fun _ => hf)

theorem map₂ {f g : RegisterFn n width} (hf : f ∈ s) (hg : g ∈ s)
    (op : Register width → Register width → Register width) :
    RegisterSynthesis s {fun x => op (f x) (g x)} 1 := by
  let gate : FullOp 2 (Register width) := .fn fun z => op (z 0) (z 1)
  exact Synthesis.gate (I := fullInterpretation (k := 2)) gate ![f, g] (by intro i; fin_cases i <;> assumption)

theorem choose {c f g : RegisterFn n width} (hc : c ∈ s) (hf : f ∈ s) (hg : g ∈ s) :
    RegisterSynthesis s {fun x => if c x = 0 then g x else f x} 3 := by
  have hThen := map₂ hc hf (fun c a => if c = 0 then 0 else a)
  have hElse := map₂ hc hg (fun c b => if c = 0 then b else 0)
  have hSum := map₂ (s := s ∪ ({fun x => if c x = 0 then 0 else f x} ∪
      {fun x => if c x = 0 then g x else 0}))
    (f := fun x => if c x = 0 then 0 else f x) (g := fun x => if c x = 0 then g x else 0)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (· + ·)
  refine ((hThen.union hElse).trans hSum).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
  have hEq : (fun x => if c x = 0 then g x else f x) =
        (fun x => (if c x = 0 then 0 else f x) + (if c x = 0 then g x else 0)) := by
    funext x
    split <;> simp [*]
  exact hEq ▸ Set.mem_singleton _

theorem family {ι : Type} [Fintype ι] (f : ι → RegisterFn n width) (bound : ℕ)
    (h : ∀ j, RegisterSynthesis s {f j} bound) :
    RegisterSynthesis s (Set.range f) (Fintype.card ι * bound) := by
  simpa using Synthesis.family f (fun _ => bound) h

theorem iterate {m : ℕ} (f : (Fin m → Register width) → Fin m → Register width)
    (bound : ℕ) (h : ∀ (T : Set (RegisterFn n width)) (regs : Fin m → RegisterFn n width),
      (∀ i, regs i ∈ T) →
      RegisterSynthesis T (Set.range fun j x => f (fun i => regs i x) j) bound)
    (regs : Fin m → RegisterFn n width) (hRegs : ∀ i, regs i ∈ s) (t : ℕ) :
    RegisterSynthesis s (Set.range fun j x => f^[t] (fun i => regs i x) j) (t * bound) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul]
    apply Synthesis.of_subset
    rintro _ ⟨i, rfl⟩
    exact hRegs i
  | succ t ih =>
    rw [Nat.succ_mul]
    convert ih.trans (h _ (fun j x => f^[t] (fun i => regs i x) j) (fun j => Or.inr ⟨j, rfl⟩)) using 1
    simp only [Function.iterate_succ_apply']

/-- A dynamic read checks each possible address and retains the last matching value.
The initial word supplies the default when the address lies outside the table. -/
def read {m : ℕ} (memory : Fin m → Register width) (address fallback : Register width) :
    Register width :=
  (List.range m).foldl (fun acc i => if h : i < m then
    if address.toNat = i then memory ⟨i, h⟩ else acc else acc) fallback

theorem read_eq {m : ℕ} (memory : Fin m → Register width) (address fallback : Register width) :
    read memory address fallback = if h : address.toNat < m then memory ⟨address.toNat, h⟩ else fallback := by
  unfold read
  by_cases hm : address.toNat < m
  · rw [dite_eq_left hm]
    -- Membership in the enumerated address range is the only relevant fact.
    suffices ∀ (js : List ℕ) (fallback : Register width),
        (js.foldl (fun acc i => if h : i < m then
          if address.toNat = i then memory ⟨i, h⟩ else acc else acc) fallback) =
        if address.toNat ∈ js then memory ⟨address.toNat, hm⟩ else fallback by
      rw [this]
      simp [hm]
    intro items initial
    induction items generalizing initial with
    | nil => simp
    | cons i rest ih =>
      rw [List.foldl_cons, ih]
      by_cases hr : address.toNat ∈ rest
      · simp [hr]
      · by_cases hi : address.toNat = i
        · subst i; simp [hm]
        · by_cases hb : i < m <;> simp [hr, hi, hb]
  · rw [dite_eq_right hm]
    generalize List.range m = js
    induction js generalizing fallback with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons, ih]
      by_cases hb : i < m
      · simp [hb, show address.toNat ≠ i from by omega]
      · simp [hb]

theorem read_bound {m : ℕ} (memory : Fin m → RegisterFn n width)
    (address fallback : RegisterFn n width) (hm : ∀ j, memory j ∈ s) (ha : address ∈ s) (hf : fallback ∈ s)
    (hWidth : 0 < width) :
    RegisterSynthesis s {fun x => read (fun i => memory i x) (address x) (fallback x)} (4 * m) := by
  have h (items : List ℕ) :
      RegisterSynthesis s {fun x => items.foldl (fun acc i => if h : i < m then
        if (address x).toNat = i then memory ⟨i, h⟩ x else acc else acc) (fallback x)}
        (4 * items.length) := by
    induction items using List.reverseRecOn with
    | nil => exact Synthesis.of_mem hf
    | append_singleton pre i ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      by_cases hi : i < m
      · let input (x : Fin n → Register width) := pre.foldl
            (fun acc j => if h : j < m then if (address x).toNat = j then memory ⟨j, h⟩ x else acc else acc)
            (fallback x)
        let test (x : Fin n → Register width) := if (address x).toNat = i then (1 : Register width) else 0
        have hTest : RegisterSynthesis s {test} 1 := map ha (fun w => if w.toNat = i then 1 else 0)
        have hNext := choose (s := s ∪ ({input} ∪ {test}))
          (c := test) (f := memory ⟨i, hi⟩) (g := input)
          (Or.inr (Or.inr rfl)) (Or.inl (hm _)) (Or.inr (Or.inl rfl))
        have hStep : (fun x => if test x = 0 then input x else memory ⟨i, hi⟩ x) =
            (fun x => if (address x).toNat = i then memory ⟨i, hi⟩ x else input x) := by
          funext x
          by_cases hAddress : (address x).toNat = i <;> simp [test, hAddress, hWidth.ne']
        rw [hStep] at hNext
        simpa only [dite_eq_left hi, input, show 4 * (pre.length + 1) = 4 * pre.length + 1 + 3 by omega] using
          (ih.union hTest).trans hNext
      · simpa only [dite_eq_right hi] using ih.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  simpa only [read, List.length_range] using h (List.range m)

end RegisterSynthesis

/-- Bit-blast a bounded register computation, taking input registers from individual Boolean
pins and returning the low bit of every selected register. One zero gate supplies all high
bits of encoded input pins. -/
theorem registerSynthesis_boolCircuit {n width m cost : ℕ} (hWidth : 0 < width)
    (outputs : Fin m → RegisterFn n width)
    (h : RegisterSynthesis (inputs n) (Set.range outputs) cost) :
    ∃ C : def_circuit n m, C.size ≤ cost * bitBlastCost width + 1 ∧
      ∀ x, evalCircuit C x = fun j => (outputs j (fun i => if x i then 1 else 0)).getLsbD 0 := by
  let encode : Register width → BitString width := BitString.equivBitVec.symm
  let input (i : Fin n) (x : def_bits n) : Register width := if x i then 1 else 0
  let s : Set ((Fin n → Bool) → Bool) := inputs n ∪ {fun _ => false}
  have hInputs (i : Fin n) (j : Fin width) : bitsOf encode (input i) j ∈ s := by
    have hRead (v : Register width) : encode v j = v.getLsbD j := by
      simpa only [encode, Equiv.apply_symm_apply] using
        (BitString.getLsbD_equivBitVec (encode v) j).symm
    by_cases hj : j.val = 0
    · refine Or.inl ⟨i, funext fun x => ?_⟩
      change x i = encode (input i x) j
      rw [hRead]
      cases hi : x i <;> simp [input, hi, hj, hWidth]
    · refine Or.inr (funext fun x => ?_)
      change encode (input i x) j = false
      rw [hRead]
      cases hi : x i <;> simp [input, hi, hj]
  have hBits := Synthesis.bitBlast_synthesis encode BitString.equivBitVec
    (fun v => BitString.equivBitVec.apply_symm_apply v) outputs h input hInputs
  have hSelected : Synthesis Boolean.interpretation s
      (Set.range fun j x => (outputs j (fun i => input i x)).getLsbD 0) (cost * bitBlastCost width) := by
    refine hBits.mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    refine ⟨(j, ⟨0, hWidth⟩), funext fun x => ?_⟩
    simpa only [bitsOf, encode, Equiv.apply_symm_apply] using
      (BitString.getLsbD_equivBitVec (encode (outputs j (fun i => input i x))) ⟨0, hWidth⟩).symm
  obtain ⟨C, hEval, hSize⟩ := ((Synthesis.const (s := inputs n) false).trans hSelected).exists_circuit_outputs
  exact ⟨C, by omega, hEval⟩

end Obfuscation.Universal

end
