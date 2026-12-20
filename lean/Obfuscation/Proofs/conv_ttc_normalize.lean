module

public import Obfuscation.Statements.conv_ttc_normalize
import Obfuscation.Lib.Routing.DemandBounds
import Obfuscation.Lib.Routing.NormalCounts
import CslibFrontier.Computability.Circuit.Program

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Encoding.Basic` (`Circuit.code`,
`Program.code_gate`, `Line.code`), `CslibFrontier.Computability.Circuit.Program`
(`Program.trace_gate_last`), and cslib's `Program.trace_gate_castSucc`. The array
proofs use Lean's `Array.getElem?_setIfInBounds`, `Array.foldl_push` and `List.finRange`.

The input scan records the compact number of every referenced input. The program
scan preserves the values of earlier wires and redirects constant gates to the
two reserved wires. Each successive gate therefore reads earlier compact wires.
-/

@[expose] public section

namespace Obfuscation

open Cslib.Circuits Routing

private theorem readAfterSet {α : Type} (a : Array α) (fallback value : α) (i j : ℕ)
    (valid : j < a.size) :
    (a.setIfInBounds j value).getD i fallback = if i = j then value else a.getD i fallback := by
  by_cases eq : i = j
  · subst j
    simp [Array.getD_eq_getD_getElem?, valid]
  · simp [Array.getD_eq_getD_getElem?, eq, Ne.symm eq]

private theorem readAfterSetOther {α : Type} (a : Array α) (fallback value : α) (i j : ℕ)
    (different : i ≠ j) :
    (a.setIfInBounds j value).getD i fallback = a.getD i fallback := by
  simp [Array.getD_eq_getD_getElem?, Ne.symm different]

private theorem readAfterPush {α : Type} (a : Array α) (fallback value : α) (i : ℕ)
    (early : i < a.size) : (a.push value).getD i fallback = a.getD i fallback := by
  simp [Array.getElem?_push_lt early, early]

private theorem flagFold (reads : List ℕ) (flags : Array Bool) {i : ℕ} (valid : i < flags.size) :
    (reads.foldl (fun a w => a.setIfInBounds w true) flags).getD i false = true ↔
      flags.getD i false = true ∨ i ∈ reads := by
  induction reads generalizing flags with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih _ (by simpa using valid)]
    by_cases eq : i = w
    · subst w
      simp [readAfterSet flags false true i i valid]
    · rw [readAfterSetOther flags false true i w eq]
      simp [List.mem_cons, eq]

private theorem recordInputs_spec {N : ℕ} (read : Array Bool) (pending : List (Fin N))
    (inputs : Array (Fin N)) (wireMap : Array ℕ) (capacity : N ≤ wireMap.size)
    (distinct : (inputs.toList ++ pending).Nodup)
    (mapped : ∀ (k : ℕ) (bound : k < inputs.size), wireMap.getD (inputs[k]'bound).val 0 = k) :
    let result := pending.foldl (recordInput read) (inputs, wireMap)
    result.1.toList = inputs.toList ++ pending.filter (fun i => read.getD i.val false) ∧
      result.2.size = wireMap.size ∧
      ∀ (k : ℕ) (bound : k < result.1.size), result.2.getD (result.1[k]'bound).val 0 = k := by
  induction pending generalizing inputs wireMap with
  | nil => simpa using mapped
  | cons i rest ih =>
    simp only [List.foldl_cons]
    by_cases keep : read.getD i.val false = true
    · let nextMap := wireMap.setIfInBounds i.val inputs.size
      have step : recordInput read (inputs, wireMap) i = (inputs.push i, nextMap) := by
        simp [recordInput, keep, nextMap]
      simp only [step, List.filter_cons, keep, ite_true]
      have fresh : i ∉ inputs.toList :=
        fun mem => (List.nodup_append.mp distinct).2.2 i mem i (List.mem_cons_self) rfl
      have preserves (k : ℕ) (bound : k < (inputs.push i).size) :
          nextMap.getD ((inputs.push i)[k]'bound).val 0 = k := by
        by_cases early : k < inputs.size
        · rw [Array.getElem_push_lt early]
          change (wireMap.setIfInBounds i.val inputs.size).getD (inputs[k]'early).val 0 = k
          rw [readAfterSetOther]
          · exact mapped k early
          · intro eq
            apply fresh
            rw [← Fin.ext eq]
            exact List.mem_iff_getElem.mpr ⟨k, by simpa using early, Array.getElem_toList _⟩
        · have last : k = inputs.size := by
            simp only [Array.size_push] at bound
            omega
          subst k
          simp only [Array.getElem_push_eq, nextMap]
          exact (readAfterSet wireMap 0 inputs.size i.val i.val (i.isLt.trans_le capacity)).trans
            (ite_eq_left rfl)
      obtain ⟨listEq, sizeEq, inverse⟩ := ih (inputs.push i) nextMap
        (by simpa [nextMap] using capacity)
        (by simpa [List.append_assoc] using distinct) preserves
      refine ⟨?_, sizeEq.trans (Array.size_setIfInBounds), inverse⟩
      simpa [List.append_assoc] using listEq
    · have step : recordInput read (inputs, wireMap) i = (inputs, wireMap) := by
        simp [recordInput, keep]
      have flagFalse : read.getD i.val false = false := Bool.eq_false_of_not_eq_true keep
      simpa only [step, List.filter_cons, flagFalse, Bool.false_eq_true, ite_false] using
        ih inputs wireMap capacity (distinct.sublist ((List.sublist_cons_self i rest).append_left _)) mapped

private theorem recordGate_spec {N k : ℕ} (line : Line Boolean.signature N k)
    (inputCount : ℕ) (wireMap : Array ℕ) (gates : Array NormalGate) (oldWire : ℕ) :
    (∃ bit, line.op = Boolean.Op.const bit ∧ line.code.2 = [] ∧
      recordGate inputCount (wireMap, gates, oldWire) line.code =
        (wireMap.setIfInBounds oldWire (inputCount + bit.toNat), gates, oldWire + 1)) ∨
    ∃ gate : NormalGate,
      recordGate inputCount (wireMap, gates, oldWire) line.code =
        (wireMap.setIfInBounds oldWire (inputCount + 2 + gates.size), gates.push gate, oldWire + 1) ∧
      gate.arguments = line.code.2.map (fun w => wireMap.getD w 0) ∧
      ∀ read : ℕ → Bool, gate.eval read = Boolean.interpretation line.op
        (fun j => read (wireMap.getD (line.wires j).toNat 0)) := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b => exact Or.inl ⟨b, rfl, rfl, rfl⟩
  | not =>
    exact Or.inr ⟨.unary (wireMap.getD (wires 0).toNat 0) Bool.not, rfl, rfl, fun _ => rfl⟩
  | and =>
    exact Or.inr ⟨.binary (wireMap.getD (wires 0).toNat 0) (wireMap.getD (wires 1).toNat 0)
      Bool.and, rfl, rfl, fun _ => rfl⟩
  | or =>
    exact Or.inr ⟨.binary (wireMap.getD (wires 0).toNat 0) (wireMap.getD (wires 1).toNat 0)
      Bool.or, rfl, rfl, fun _ => rfl⟩

private def gateValues {N : ℕ} (inputs : Array (Fin N)) (gates : Array NormalGate)
    (x : def_bits N) : Array Bool :=
  (⟨inputs, gates, Fin.elim0⟩ : NormalCircuit N 0).values x

private theorem gateValues_push {N : ℕ} (inputs : Array (Fin N)) (gates : Array NormalGate)
    (g : NormalGate) (x : def_bits N) :
    gateValues inputs (gates.push g) x = (gateValues inputs gates x).push
      (g.eval (fun w => (gateValues inputs gates x).getD w false)) := by
  unfold gateValues NormalCircuit.values
  exact Array.foldl_push

private theorem gateValues_sources {N : ℕ} (inputs : Array (Fin N)) (gates : Array NormalGate)
    (x : def_bits N) :
    (gateValues inputs gates x).size = inputs.size + 2 + gates.size ∧
      ∀ i < inputs.size + 2, (gateValues inputs gates x).getD i false =
        ((inputs.map x) ++ #[false, true]).getD i false := by
  cases gates with
  | mk gates =>
    change (gateValues inputs gates.toArray x).size = inputs.size + 2 + gates.toArray.size ∧ _
    induction gates using List.reverseRecOn with
    | nil => simp [gateValues, NormalCircuit.values]
    | append_singleton gates g ih =>
      rw [← List.push_toArray, gateValues_push, Array.size_push, Array.size_push, ih.1, Nat.add_assoc]
      refine ⟨rfl, ?_⟩
      intro i bound
      have earlier : i < (gateValues inputs gates.toArray x).size := by rw [ih.1]; omega
      change (gateValues inputs (gates ++ [g]).toArray x).getD i false = _
      rw [← List.push_toArray, gateValues_push, readAfterPush _ _ _ i earlier]
      exact ih.2 i bound

private theorem gateValues_input {N : ℕ} (inputs : Array (Fin N)) (gates : Array NormalGate)
    (x : def_bits N) {i : ℕ} (inRange : i < inputs.size) :
    (gateValues inputs gates x).getD i false = x (inputs[i]'inRange) := by
  rw [(gateValues_sources inputs gates x).2 i (by omega)]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by simpa using inRange : i < (inputs.map x).size),
    inRange]

private theorem gateValues_constant {N : ℕ} (inputs : Array (Fin N)) (gates : Array NormalGate)
    (x : def_bits N) (b : Bool) :
    (gateValues inputs gates x).getD (inputs.size + b.toNat) false = b := by
  cases b <;>
    rw [(gateValues_sources inputs gates x).2 _ (by simp)] <;>
    simp [Array.getD_eq_getD_getElem?]

private def wirePresent {N k : ℕ} (inputs : Array (Fin N)) : Wire N k → Prop
  | .input i => i ∈ inputs.toList
  | .gate _ => True

private theorem wirePresent_castSucc {N k : ℕ} (inputs : Array (Fin N)) (w : Wire N k) :
    wirePresent inputs w.castSucc = wirePresent inputs w := by cases w <;> rfl

private theorem wireLastCases {N k : ℕ} {P : Wire N (k + 1) → Prop}
    (earlier : ∀ w : Wire N k, P w.castSucc) (last : P (.gate (Fin.last k)))
    (w : Wire N (k + 1)) : P w := by
  cases w with
  | input i => exact earlier (.input i)
  | gate g => exact Fin.lastCases last (fun i => earlier (.gate i)) g

private theorem argumentNumber_lt {N k : ℕ} (line : Line Boolean.signature N k)
    {w : ℕ} (read : w ∈ line.code.2) : w < N + k := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp read
  exact (line.wires j).toNat_lt

private theorem programRead_lt {N k : ℕ} (p : Program Boolean.signature N k)
    {w : ℕ} (read : w ∈ p.code.flatMap Prod.snd) : w < N + k := by
  rw [Program.code_eq_ofFn_lines] at read
  obtain ⟨line, member, argument⟩ := List.mem_flatMap.mp read
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
  exact argumentNumber_lt (p.lines j) argument

private structure ProgramScan {N k : ℕ} (p : Program Boolean.signature N k)
    (inputs : Array (Fin N)) (state : Array ℕ × Array NormalGate × ℕ) : Prop where
  next : state.2.2 = N + k
  inputNumber : ∀ (i : ℕ) (bound : i < inputs.size), state.1.getD (inputs[i]'bound).val 0 = i
  wireBound : ∀ w : Wire N k, wirePresent inputs w →
    state.1.getD w.toNat 0 < inputs.size + 2 + state.2.1.size
  topological : ∀ (j : ℕ) (bound : j < state.2.1.size), ∀ w ∈ (state.2.1[j]'bound).arguments,
    w < inputs.size + 2 + j
  reads : ∀ w ∈ p.code.flatMap Prod.snd,
    state.1.getD w 0 ∈ state.2.1.toList.flatMap NormalGate.arguments
  evaluates : ∀ (x : def_bits N) (w : Wire N k), wirePresent inputs w →
    (gateValues inputs state.2.1 x).getD (state.1.getD w.toNat 0) false =
      p.trace Boolean.interpretation x w

private theorem ProgramScan.step {N k : ℕ} {p : Program Boolean.signature N k}
    {inputs : Array (Fin N)} {state : Array ℕ × Array NormalGate × ℕ}
    (old : ProgramScan p inputs state) (line : Line Boolean.signature N k)
    (capacity : N + k < state.1.size)
    (present : ∀ j, wirePresent inputs (line.wires j)) :
    ProgramScan (p.gate line) inputs (recordGate inputs.size state line.code) := by
  rcases state with ⟨wireMap, gates, next⟩
  have nextEq : next = N + k := old.next
  subst next
  have stable (target w : ℕ) (early : w < N + k) :
      (wireMap.setIfInBounds (N + k) target).getD w 0 = wireMap.getD w 0 :=
    readAfterSetOther _ _ _ _ _ (by omega)
  have argumentPresent {w : ℕ} (mem : w ∈ line.code.2) :
      wireMap.getD w 0 < inputs.size + 2 + gates.size := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    exact old.wireBound _ (present j)
  have extend (target : ℕ) (nextGates : Array NormalGate) (sizeLe : gates.size ≤ nextGates.size)
      (targetBound : target < inputs.size + 2 + nextGates.size)
      (topological : ∀ (j : ℕ) (bound : j < nextGates.size), ∀ w ∈ (nextGates[j]'bound).arguments,
        w < inputs.size + 2 + j)
      (keepReads : ∀ w ∈ gates.toList.flatMap NormalGate.arguments,
        w ∈ nextGates.toList.flatMap NormalGate.arguments)
      (addReads : ∀ w ∈ line.code.2, wireMap.getD w 0 ∈ nextGates.toList.flatMap NormalGate.arguments)
      (keepValues : ∀ (x : def_bits N) (i : ℕ), i < inputs.size + 2 + gates.size →
        (gateValues inputs nextGates x).getD i false = (gateValues inputs gates x).getD i false)
      (addValue : ∀ x, (gateValues inputs nextGates x).getD target false =
        Boolean.interpretation line.op (fun j => p.trace Boolean.interpretation x (line.wires j))) :
      ProgramScan (p.gate line) inputs (wireMap.setIfInBounds (N + k) target, nextGates, N + k + 1) := by
    refine ⟨Nat.add_assoc N k 1, ?_, ?_, topological, ?_, ?_⟩
    · intro i bound
      have lt := (inputs[i]'bound).isLt
      exact (stable _ _ (by omega)).trans (old.inputNumber i bound)
    · refine wireLastCases (fun w available => ?_) (fun _ => ?_)
      · change (wireMap.setIfInBounds (N + k) target).getD w.castSucc.toNat 0 <
          inputs.size + 2 + nextGates.size
        rw [Wire.toNat_castSucc, stable _ _ w.toNat_lt]
        rw [wirePresent_castSucc] at available
        have bound := old.wireBound w available
        dsimp at bound
        omega
      · change (wireMap.setIfInBounds (N + k) target).getD (N + k) 0 < _
        simpa [readAfterSet wireMap 0 target (N + k) (N + k) capacity] using targetBound
    · intro w mem
      simp only [Program.code_gate, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append] at mem
      rcases mem with oldRead | newRead
      · exact (stable target w (programRead_lt p oldRead)).symm ▸ keepReads _ (old.reads w oldRead)
      · exact (stable target w (argumentNumber_lt line newRead)).symm ▸ addReads w newRead
    · intro x
      refine wireLastCases (fun w available => ?_) (fun _ => ?_)
      · rw [wirePresent_castSucc] at available
        change (gateValues inputs nextGates x).getD
          ((wireMap.setIfInBounds (N + k) target).getD w.castSucc.toNat 0) false = _
        rw [Wire.toNat_castSucc, stable _ _ w.toNat_lt, keepValues x _ (old.wireBound w available),
          Program.trace_gate_castSucc]
        exact old.evaluates x w available
      · change (gateValues inputs nextGates x).getD
          ((wireMap.setIfInBounds (N + k) target).getD (N + k) 0) false = _
        rw [readAfterSet wireMap 0 target (N + k) (N + k) capacity, ite_eq_left rfl,
          Program.trace_gate_last]
        exact addValue x
  rcases recordGate_spec line inputs.size wireMap gates (N + k) with h | h
  · obtain ⟨b, const, noArgs, stepEq⟩ := h
    rw [stepEq]
    refine extend _ gates le_rfl (by cases b <;> simp <;> omega) old.topological
      (fun _ mem => mem) (fun w mem => ?_) (fun _ _ _ => rfl) ?_
    · rw [noArgs] at mem
      exact False.elim (List.not_mem_nil mem)
    · intro x
      rw [gateValues_constant]
      rcases line with ⟨op, wires⟩
      change op = Boolean.Op.const b at const
      subst op
      rfl
  · obtain ⟨gate, stepEq, args, value⟩ := h
    rw [stepEq]
    refine extend _ (gates.push gate) (by simp) (by simp [Nat.add_assoc]) ?_ ?_ ?_ ?_ ?_
    · intro j bound w mem
      by_cases early : j < gates.size
      · rw [Array.getElem_push_lt early] at mem
        exact old.topological j early w mem
      · have last : j = gates.size := by simp only [Array.size_push] at bound; omega
        subst j
        rw [Array.getElem_push_eq, args] at mem
        obtain ⟨original, h, rfl⟩ := List.mem_map.mp mem
        exact argumentPresent h
    · intro w mem
      simpa only [Array.toList_push, List.flatMap_append, List.mem_append] using Or.inl mem
    · intro w mem
      simp only [Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_append]
      exact Or.inr (args ▸ List.mem_map_of_mem mem)
    · intro x i early
      rw [gateValues_push]
      have valid : i < (gateValues inputs gates x).size :=
        (gateValues_sources inputs gates x).1 ▸ early
      exact readAfterPush _ _ _ i valid
    · intro x
      rw [gateValues_push, ← (gateValues_sources inputs gates x).1]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
      rw [value]
      congr 1
      funext j
      simpa only [Array.getD_eq_getD_getElem?] using old.evaluates x _ (present j)

private theorem wireMapSize (inputCount : ℕ) (lines : List (Boolean.Op × List ℕ))
    (state : Array ℕ × Array NormalGate × ℕ) :
    (lines.foldl (recordGate inputCount) state).1.size = state.1.size := by
  induction lines generalizing state with
  | nil => rfl
  | cons line lines ih =>
    rw [List.foldl_cons, ih]
    rcases state with ⟨wireMap, gates, next⟩
    rcases line with ⟨op, args⟩
    cases op <;> simp [recordGate]

private theorem scanProgram {N k : ℕ} (p : Program Boolean.signature N k)
    (inputs : Array (Fin N)) (sourceMap : Array ℕ) (capacity : N + k ≤ sourceMap.size)
    (selected : ∀ i : Fin N, i.val ∈ p.code.flatMap Prod.snd → i ∈ inputs.toList)
    (inputNumber : ∀ (j : ℕ) (bound : j < inputs.size), sourceMap.getD (inputs[j]'bound).val 0 = j) :
    ProgramScan p inputs (p.code.foldl (recordGate inputs.size) (sourceMap, #[], N)) := by
  induction p with
  | empty =>
    change ProgramScan Program.empty inputs (sourceMap, #[], N)
    have source (i : Fin N) (mem : i ∈ inputs.toList) :
        ∃ (j : ℕ) (bound : j < inputs.size), inputs[j]'bound = i := by
      obtain ⟨j, bound, same⟩ := List.mem_iff_getElem.mp mem
      exact ⟨j, by simpa using bound, (Array.getElem_toList bound).symm.trans same⟩
    refine ⟨(Nat.add_zero _).symm, inputNumber, ?_, ?_, ?_, ?_⟩
    · intro w present
      cases w with
      | gate j => exact j.elim0
      | input i =>
        obtain ⟨j, bound, same⟩ := source i present
        have index := inputNumber j bound
        rw [same] at index
        change sourceMap.getD i.val 0 < inputs.size + 2 + 0
        omega
    · intro j bound
      exact False.elim (Nat.not_lt_zero j bound)
    · intro w mem
      exact False.elim (List.not_mem_nil mem)
    · intro x w present
      cases w with
      | gate j => exact j.elim0
      | input i =>
        obtain ⟨j, bound, same⟩ := source i present
        have index := inputNumber j bound
        rw [same] at index
        change (gateValues inputs #[] x).getD (sourceMap.getD i.val 0) false = x i
        rw [index, gateValues_input inputs #[] x bound, same]
  | @gate k p line ih =>
    let state := p.code.foldl (recordGate inputs.size) (sourceMap, #[], N)
    have fits : N + k < state.1.size := by
      change N + k < (p.code.foldl (recordGate inputs.size) (sourceMap, #[], N)).1.size
      rw [wireMapSize]
      dsimp only
      omega
    have earlier : ProgramScan p inputs state := ih (by omega) (fun i mem => by
      apply selected i
      rw [Program.code_gate, List.flatMap_append]
      exact List.mem_append_left _ mem)
    have arguments (j : Fin (Boolean.signature.Arity line.op)) : wirePresent inputs (line.wires j) := by
      cases h : line.wires j with
      | gate => trivial
      | input i =>
        apply selected i
        simp only [Program.code_gate, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_append]
        exact Or.inr (List.mem_ofFn.mpr ⟨j, by rw [h]; rfl⟩)
    simpa only [Program.code_gate, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      earlier.step line fits arguments

private theorem demands_toList {N o : ℕ} (C : NormalCircuit N o) :
    C.demands.toList = (List.finRange C.wireCount).map C.demand := by
  apply List.ext_getElem
  · simp [C.demands_size]
  · intro i left right
    have valid : i < C.wireCount := by simpa [C.demands_size] using left
    have lookup := C.demands_read valid
    simpa [Array.getD_eq_getD_getElem?, NormalCircuit.demand, C.demands_size, valid] using lookup

theorem conv_ttc_normalize : Statements.conv_ttc_normalize := by
  intro N o τ C _ cap
  let reads := C.code.1.flatMap Prod.snd ++ C.code.2
  let flags := reads.foldl (fun a w => a.setIfInBounds w true) (Array.replicate N false)
  let sources := (List.finRange N).foldl (recordInput flags)
    (#[], Array.replicate (N + C.code.1.length) 0)
  let state := C.code.1.foldl (recordGate sources.1.size) (sources.2, #[], N)
  let norm := normalize C
  have inputsEq : norm.inputs = sources.1 := rfl
  have gatesEq : norm.gates = state.2.1 := rfl
  have outputEq (i : Fin o) : norm.output i = state.1.getD (C.outputs i).toNat 0 := by
    change state.1.getD (C.code.2.toArray.getD i.val 0) 0 = _
    simp [Circuit.code, Array.getD_eq_getD_getElem?, i.isLt]
  have mark (i : Fin N) : flags.getD i.val false = true ↔ Referenced C i := by
    change (reads.foldl (fun a w => a.setIfInBounds w true) (Array.replicate N false)).getD i.val false = true ↔ _
    rw [flagFold _ _ (by simp)]
    simp [reads, Referenced, Array.getD_eq_getD_getElem?]
  have initial := recordInputs_spec flags (List.finRange N) #[]
    (Array.replicate (N + C.code.1.length) 0) (by simp) (by simp [List.nodup_finRange])
    (fun j bound => False.elim (Nat.not_lt_zero j bound))
  have selectedList : sources.1.toList = (List.finRange N).filter (fun i => flags.getD i.val false) := by
    simpa only [sources, Array.toList_empty, List.nil_append] using initial.1
  have selected (i : Fin N) : i ∈ sources.1.toList ↔ Referenced C i := by
    rw [selectedList, List.mem_filter, mark]
    simp
  have space : N + C.size ≤ sources.2.size := by
    have size := initial.2.1
    change sources.2.size = (Array.replicate (N + C.code.1.length) (0 : ℕ)).size at size
    calc
      N + C.size = N + C.code.1.length := congrArg (N + ·) (Circuit.length_code_fst C).symm
      _ ≤ sources.2.size := Nat.le_of_eq (by simpa only [Array.size_replicate] using size.symm)
  have scan : ProgramScan C.program sources.1 state := scanProgram C.program _ _ space
    (fun i mem => (selected i).2 (Or.inl mem)) initial.2.2
  have outputPresent (i : Fin o) : wirePresent sources.1 (C.outputs i) := by
    cases eq : C.outputs i with
    | gate => trivial
    | input j =>
      apply (selected j).2
      right
      exact List.mem_ofFn.mpr ⟨i, by rw [eq]; rfl⟩
  have allInputsRead (j : Fin norm.inputs.size) : j.val ∈ norm.reads := by
    let index := norm.inputs[j]
    have selectedIndex : index ∈ sources.1.toList := by
      rw [← inputsEq]
      exact List.mem_iff_getElem.mpr ⟨j.val, by simp, Array.getElem_toList _⟩
    have jSource : j.val < sources.1.size := inputsEq ▸ j.isLt
    have jNumber : state.1.getD index.val 0 = j.val := by
      have same : index = sources.1[j.val]'jSource := by
        unfold index
        congr
      rw [same]
      exact scan.inputNumber j.val jSource
    rcases (selected index).1 selectedIndex with gateRead | outputRead
    · apply List.mem_append_left
      rw [gatesEq, ← jNumber]
      exact scan.reads index.val gateRead
    · obtain ⟨i, eq⟩ := List.mem_ofFn.mp outputRead
      apply List.mem_append_right
      exact List.mem_ofFn.mpr ⟨i, by rw [outputEq, eq, jNumber]⟩
  have formed : norm.WellFormed := by
    refine ⟨?_, allInputsRead, ?_, ?_⟩
    · rw [inputsEq, selectedList]
      exact (List.nodup_finRange N).filter _
    · intro j w mem
      have jGate : j.val < state.2.1.size := gatesEq ▸ j.isLt
      change w < norm.inputs.size + 2 + j.val
      rw [inputsEq]
      apply scan.topological j.val jGate w
      have same : (norm.gates[j.val]'j.isLt) = state.2.1[j.val]'jGate := by congr
      rw [← same]
      exact mem
    · intro i
      change norm.output i < norm.inputs.size + 2 + norm.gates.size
      rw [outputEq, inputsEq, gatesEq]
      exact scan.wireBound _ (outputPresent i)
  have evaluates (x : def_bits N) : norm.eval x = evalCircuit C x := by
    funext i
    change (gateValues norm.inputs norm.gates x).getD (norm.output i) false = _
    rw [inputsEq, gatesEq, outputEq]
    exact scan.evaluates x (C.outputs i) (outputPresent i)
  have ⟨inputCount, gateCount⟩ := normalized_counts C
  have ports := (ports_le_circuitSize C).trans cap
  have total := (gateCount_le_circuitSize C).trans cap
  refine ⟨formed, fun i => inputsEq ▸ selected i, le_min inputCount (by omega), by omega, evaluates,
    fun w => norm.demands_read w.isLt, ?_⟩
  rw [NormalCircuit.siteDemand, demands_toList, List.map_map]
  rfl

end Obfuscation

end
