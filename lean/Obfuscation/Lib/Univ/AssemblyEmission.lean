module

public import Obfuscation.Lib.Univ.Assembly
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

/-- The value of a signal before assigning it a wire number. -/
def Signal.value (programWidth : ℕ) (bits blocks : ℕ → Bool) : Signal → Bool
  | .zero => false
  | .input i => bits (programWidth + i)
  | .block i => blocks i

/-- The block poses a Boolean equation for every output it writes. -/
def Block.Equations (b : Block) (programWidth : ℕ) (bits blocks : ℕ → Bool) : Prop :=
  let first := b.first.value programWidth bits blocks
  let second := b.second.value programWidth bits blocks
  match b.kind with
  | .switch =>
    ∀ arm : Fin 2, blocks (2 * b.control + arm.val) =
      evalCircuit benesSwitch ![first, second, bits b.control] arm
  | .bypass => blocks (2 * b.control) = if bits b.control then second else first
  | .table => blocks (2 * b.control) = bits (b.control +
      (if first then 1 else 0) + (if second then 2 else 0))

/-- The control field fits entirely within the program inputs. -/
def Block.controlFits (b : Block) (programWidth : ℕ) : Prop :=
  b.control + (match b.kind with | .table => 3 | _ => 0) < programWidth

/-- The keys assigned to the wires produced by a block. -/
def Block.produces (b : Block) (key : ℕ) : Prop :=
  key = 2 * b.control ∨ (match b.kind with | .switch => True | _ => False) ∧
    key = 2 * b.control + 1

/-- The program and data lengths are fixed throughout emission. -/
def Assembly.sameInputs (a b : Assembly) : Prop :=
  a.programWidth = b.programWidth ∧ a.dataWidth = b.dataWidth

theorem Assembly.sameInputs.zeroWire {a b : Assembly} (h : a.sameInputs b) :
    a.zeroWire = b.zeroWire :=
  congrArg₂ (· + ·) h.1 h.2

theorem Assembly.sameInputs.trans {a b c : Assembly} (h : a.sameInputs b)
    (h' : b.sameInputs c) : a.sameInputs c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The typed program realizes every signal currently stored in the assembly. -/
structure Assembly.Consistent (a : Assembly) (bits blocks : ℕ → Bool) where
  code : a.ProgramCode
  nonempty : 0 < a.gates.size
  capacity : a.blockWires.size = 2 * a.programWidth
  zero : code.value bits a.zeroWire = false
  block : ∀ i w, a.lookup (.block i) = some w →
    w < a.zeroWire + a.gates.size ∧ code.value bits w = blocks i

theorem Assembly.Consistent.lookup {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) {s : Signal} {w : ℕ} (hw : a.lookup s = some w) :
    w < a.zeroWire + a.gates.size ∧
      h.code.value bits w = s.value a.programWidth bits blocks := by
  cases s with
  | zero =>
    have hw' : a.zeroWire = w := Option.some.inj hw
    subst w
    exact ⟨by have := h.nonempty; omega, h.zero⟩
  | input i =>
    have hh : i < a.dataWidth := by
      exact (by simpa [Assembly.lookup] using hw : i < a.dataWidth ∧ a.programWidth + i = w).1
    have hw' : a.programWidth + i = w := by simpa [Assembly.lookup, hh] using hw
    subst w
    have hi : a.programWidth + i < a.zeroWire := by
      unfold Assembly.zeroWire
      omega
    exact ⟨by omega, h.code.value_input bits hi⟩
  | block i => exact h.block i w hw

/-- Adding gates preserves the meaning of recorded signals while the storage is unchanged. -/
def Assembly.Consistent.continue {a b : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (nextCode : b.ProgramCode) (hInputs : a.sameInputs b)
    (hSize : a.gates.size ≤ b.gates.size) (hStorage : b.blockWires = a.blockWires)
    (hOld : ∀ i, i < a.zeroWire + a.gates.size → nextCode.value bits i = h.code.value bits i) :
    b.Consistent bits blocks := by
  have hZero := hInputs.zeroWire
  refine ⟨nextCode, Nat.lt_of_lt_of_le h.nonempty hSize, ?_, ?_, ?_⟩
  · rw [hStorage, h.capacity, hInputs.1]
  · have hz : a.zeroWire < a.zeroWire + a.gates.size := by have := h.nonempty; omega
    rw [← hZero, hOld _ hz, h.zero]
  · intro i w hw
    have hw' : a.lookup (.block i) = some w := by
      simpa [Assembly.lookup, hStorage] using hw
    obtain ⟨hb, hv⟩ := h.block i w hw'
    exact ⟨by omega, (hOld w hb).trans hv⟩

def Assembly.Consistent.start (programWidth dataWidth : ℕ) (bits blocks : ℕ → Bool) :
    (Assembly.start programWidth dataWidth).Consistent bits blocks := by
  refine ⟨Assembly.ProgramCode.start _ _, Nat.zero_lt_one, by simp [Assembly.start],
    Assembly.ProgramCode.start_value_zero _ _ _, ?_⟩
  intro i w hw
  by_cases hi : i < 2 * programWidth <;> simp [Assembly.lookup, Assembly.start, hi] at hw

private theorem lookup_record_block (a : Assembly) (control w arm key : ℕ)
    (hkey : 2 * control + arm < a.blockWires.size) :
    (a.record control w arm).lookup (.block key) =
      if key = 2 * control + arm then some w else a.lookup (.block key) := by
  by_cases h : key = 2 * control + arm
  · simp [Assembly.record, Assembly.lookup, hkey, h]
  · simp [Assembly.record, Assembly.lookup, h, Ne.symm h]

/-- Recording an output stores its verified value and preserves availability of older outputs. -/
theorem Assembly.Consistent.record {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (control w arm : ℕ)
    (hkey : 2 * control + arm < a.blockWires.size)
    (hw : w < a.zeroWire + a.gates.size)
    (hValue : h.code.value bits w = blocks (2 * control + arm)) :
    ∃ h' : (a.record control w arm).Consistent bits blocks,
      (∀ i, h'.code.value bits i = h.code.value bits i) ∧
      (a.record control w arm).lookup (.block (2 * control + arm)) = some w ∧
      ∀ s, (a.lookup s).isSome → ((a.record control w arm).lookup s).isSome := by
  let code' : (a.record control w arm).ProgramCode :=
    ⟨h.code.gateCount, h.code.program, h.code.code_eq⟩
  let h' : (a.record control w arm).Consistent bits blocks :=
    ⟨code', h.nonempty, by simp [Assembly.record, h.capacity], h.zero, by
      intro i w' hw'
      rw [lookup_record_block a control w arm i hkey] at hw'
      split at hw'
      · rename_i hi
        subst i
        have heq : w = w' := Option.some.inj hw'
        subst w'
        exact ⟨hw, hValue⟩
      · exact h.block i w' hw'⟩
  refine ⟨h', fun _ => rfl, by simp [lookup_record_block, hkey], ?_⟩
  intro s hs
  cases s with
  | zero => exact hs
  | input i => exact hs
  | block i =>
    rw [lookup_record_block a control w arm i hkey]
    split <;> simp_all

private theorem Assembly.lookup_eq {a b : Assembly} (hInputs : a.sameInputs b)
    (hStorage : b.blockWires = a.blockWires) (s : Signal) : b.lookup s = a.lookup s := by
  cases s <;> simp [Assembly.lookup, hInputs.zeroWire, ← hInputs.1, ← hInputs.2, hStorage]

private theorem Assembly.mux_sameInputs (a : Assembly) (c l r : ℕ) :
    a.sameInputs (a.mux c l r).1 := by
  unfold Assembly.mux
  split <;> exact ⟨rfl, rfl⟩

private theorem Assembly.mux_blockWires (a : Assembly) (c l r : ℕ) :
    (a.mux c l r).1.blockWires = a.blockWires := by
  unfold Assembly.mux
  split <;> rfl

private theorem Assembly.Consistent.mux {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (c l r : ℕ)
    (hc : c < a.zeroWire + a.gates.size) (hl : l < a.zeroWire + a.gates.size)
    (hr : r < a.zeroWire + a.gates.size) :
    let next := (a.mux c l r).1
    let output := (a.mux c l r).2
    a.gates.size ≤ next.gates.size ∧
      ∃ h' : next.Consistent bits blocks,
        (∀ i, i < a.zeroWire + a.gates.size → h'.code.value bits i = h.code.value bits i) ∧
        output < next.zeroWire + next.gates.size ∧
        h'.code.value bits output =
          if h.code.value bits c then h.code.value bits r else h.code.value bits l := by
  obtain ⟨hSize, code', hOld, hBound, hValue⟩ := h.code.mux c l r hc hl hr
  let h' := h.continue code' (a.mux_sameInputs c l r) hSize (a.mux_blockWires c l r) (hOld bits)
  exact ⟨hSize, h', hOld bits, hBound, hValue bits⟩

private theorem Assembly.Consistent.record_one {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (b : Block) (w : ℕ)
    (hc : b.control < a.programWidth)
    (hb : ∀ k, b.produces k → k = 2 * b.control)
    (hw : w < a.zeroWire + a.gates.size)
    (hv : h.code.value bits w = blocks (2 * b.control)) :
    Nonempty ((a.record b.control w).Consistent bits blocks) ∧
      (∀ s, (a.lookup s).isSome → ((a.record b.control w).lookup s).isSome) ∧
      (∀ k, b.produces k → ((a.record b.control w).lookup (.block k)).isSome) := by
  obtain ⟨h', _, hLookup, hKeep⟩ := h.record b.control w 0 (by rw [h.capacity]; omega) hw
    (by simpa using hv)
  refine ⟨⟨h'⟩, hKeep, fun k hk => ?_⟩
  have hs : (a.record b.control w).lookup (.block (2 * b.control)) = some w := by
    simpa only [Nat.add_zero] using hLookup
  simp [hb k hk, hs]

private theorem Block.produces_one (b : Block)
    (h : b.kind = .bypass ∨ b.kind = .table) :
    ∀ k, b.produces k → k = 2 * b.control := by
  rcases h with h | h <;> simp [Block.produces, h]

private theorem Assembly.Consistent.switch {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (control first second : ℕ)
    (hc : control < a.programWidth)
    (hf : first < a.zeroWire + a.gates.size) (hs : second < a.zeroWire + a.gates.size)
    (hvalues : ∀ arm : Fin 2, blocks (2 * control + arm.val) =
      evalCircuit benesSwitch ![h.code.value bits first, h.code.value bits second, bits control] arm) :
    let next := a.appendCircuit benesSwitch ![first, second, control]
    let recorded := ((next.1.record control (next.2 0)).record control (next.2 1) 1)
    a.sameInputs recorded ∧ Nonempty (recorded.Consistent bits blocks) ∧
      (∀ s, (a.lookup s).isSome → (recorded.lookup s).isSome) ∧
      (∀ arm : Fin 2, (recorded.lookup (.block (2 * control + arm.val))).isSome) := by
  let inputs : Fin 3 → ℕ := ![first, second, control]
  let next := a.appendCircuit benesSwitch inputs
  have hc' : control < a.zeroWire := by unfold Assembly.zeroWire; omega
  have hInputs : ∀ i, inputs i < a.zeroWire + a.gates.size := by
    intro i
    fin_cases i
    · exact hf
    · exact hs
    · change control < a.zeroWire + a.gates.size
      omega
  obtain ⟨nextCode, hOld, hOutput, hValue⟩ := h.code.appendCircuit benesSwitch inputs hInputs
  have hInputShape : a.sameInputs next.1 := ⟨rfl, rfl⟩
  have hStorage : next.1.blockWires = a.blockWires := rfl
  have hSize : a.gates.size ≤ next.1.gates.size := by simp [next, Assembly.appendCircuit]
  let h' := h.continue nextCode hInputShape hSize hStorage (hOld bits)
  have hOutValue (arm : Fin 2) :
      h'.code.value bits (next.2 arm) = blocks (2 * control + arm.val) := by
    have heval := hValue bits arm
    have hInputsValue : (fun i => h.code.value bits (inputs i)) =
        ![h.code.value bits first, h.code.value bits second, bits control] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact h.code.value_input bits hc'
    rw [hInputsValue, ← hvalues] at heval
    exact heval
  obtain ⟨recordedFirst, hFirstCode, hFirstLookup, hFirstKeep⟩ :=
    h'.record control (next.2 0) 0 (by rw [h'.capacity, ← hInputShape.1]; omega)
      (hOutput 0) (hOutValue 0)
  obtain ⟨recordedBoth, _, hSecondLookup, hSecondKeep⟩ :=
    recordedFirst.record control (next.2 1) 1
      (by rw [recordedFirst.capacity]; change 2 * control + 1 < 2 * a.programWidth; omega)
      (hOutput 1) (by rw [hFirstCode]; exact hOutValue 1)
  refine ⟨⟨rfl, rfl⟩, ⟨recordedBoth⟩, fun s hs' => ?_, fun arm => ?_⟩
  · apply hSecondKeep s
    apply hFirstKeep s
    rwa [Assembly.lookup_eq hInputShape hStorage]
  · fin_cases arm
    · exact hSecondKeep _ (by rw [hFirstLookup]; rfl)
    · rw [hSecondLookup]
      rfl

private theorem Assembly.Consistent.bypass {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (b : Block) (hb : b.kind = .bypass)
    (first second : ℕ) (hc : b.control < a.programWidth)
    (hf : first < a.zeroWire + a.gates.size) (hs : second < a.zeroWire + a.gates.size)
    (hvalue : blocks (2 * b.control) =
      if bits b.control then h.code.value bits second else h.code.value bits first) :
    let next := a.mux b.control first second
    let recorded := next.1.record b.control next.2
    a.sameInputs recorded ∧ Nonempty (recorded.Consistent bits blocks) ∧
      (∀ s, (a.lookup s).isSome → (recorded.lookup s).isSome) ∧
      (∀ k, b.produces k → (recorded.lookup (.block k)).isSome) := by
  have hc' : b.control < a.zeroWire := by unfold Assembly.zeroWire; omega
  have hInputs := a.mux_sameInputs b.control first second
  have hStorage := a.mux_blockWires b.control first second
  obtain ⟨_, h', _, hwb, hv⟩ := h.mux b.control first second (by omega) hf hs
  rw [h.code.value_input bits hc', ← hvalue] at hv
  obtain ⟨h', hKeep, hProduce⟩ := h'.record_one b _ (hInputs.1 ▸ hc)
    (b.produces_one (.inl hb)) hwb hv
  exact ⟨hInputs, h', fun s hs' => hKeep s (by rwa [Assembly.lookup_eq hInputs hStorage]), hProduce⟩

private theorem Assembly.Consistent.table {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (b : Block) (hb : b.kind = .table)
    (first second : ℕ) (hc : b.control + 3 < a.programWidth)
    (hf : first < a.zeroWire + a.gates.size) (hs : second < a.zeroWire + a.gates.size)
    (hvalue : blocks (2 * b.control) = bits (b.control +
      (if h.code.value bits first then 1 else 0) + (if h.code.value bits second then 2 else 0))) :
    let low := a.mux first b.control (b.control + 1)
    let high := low.1.mux first (b.control + 2) (b.control + 3)
    let next := high.1.mux second low.2 high.2
    let recorded := next.1.record b.control next.2
    a.sameInputs recorded ∧ Nonempty (recorded.Consistent bits blocks) ∧
      (∀ s, (a.lookup s).isSome → (recorded.lookup s).isSome) ∧
      (∀ k, b.produces k → (recorded.lookup (.block k)).isSome) := by
  let control := b.control
  change control + 3 < a.programWidth at hc
  have hcZero : control + 3 < a.zeroWire := by unfold Assembly.zeroWire; omega
  let low := a.mux first control (control + 1)
  have lowInputs : a.sameInputs low.1 := a.mux_sameInputs ..
  have lowWidth := lowInputs.zeroWire
  obtain ⟨lowSize, lowConsistent, lowKeep, lowBound, lowValue⟩ :=
    h.mux first control (control + 1) hf (by omega) (by omega)
  change a.gates.size ≤ low.1.gates.size at lowSize
  change low.2 < low.1.zeroWire + low.1.gates.size at lowBound
  have hlFirst : first < low.1.zeroWire + low.1.gates.size := by omega
  have hlSecond : second < low.1.zeroWire + low.1.gates.size := by omega
  have hl₂ : control + 2 < low.1.zeroWire := by omega
  have hl₃ : control + 3 < low.1.zeroWire := by omega
  let high := low.1.mux first (control + 2) (control + 3)
  have highInputs : low.1.sameInputs high.1 := low.1.mux_sameInputs ..
  have highWidth := highInputs.zeroWire
  obtain ⟨highSize, highConsistent, highKeep, highBound, highValue⟩ :=
    lowConsistent.mux first (control + 2) (control + 3) hlFirst (hl₂.trans_le (Nat.le_add_right _ _)) (hl₃.trans_le (Nat.le_add_right _ _))
  change low.1.gates.size ≤ high.1.gates.size at highSize
  change high.2 < high.1.zeroWire + high.1.gates.size at highBound
  have hhSecond : second < high.1.zeroWire + high.1.gates.size := by omega
  have hhLow : low.2 < high.1.zeroWire + high.1.gates.size := by omega
  let next := high.1.mux second low.2 high.2
  have nextInputs : high.1.sameInputs next.1 := high.1.mux_sameInputs ..
  have allInputs := lowInputs.trans (highInputs.trans nextInputs)
  obtain ⟨_, nextConsistent, _, nextBound, nextValue⟩ :=
    highConsistent.mux second low.2 high.2 hhSecond hhLow highBound
  have hValue : nextConsistent.code.value bits next.2 = blocks (2 * b.control) := by
    rw [nextValue, highKeep second hlSecond, lowKeep second hs,
      highKeep low.2 lowBound, lowValue, highValue, lowKeep first hf, hvalue]
    have hc₀ : control < a.zeroWire := by omega
    have hc₁ : control + 1 < a.zeroWire := by omega
    rw [h.code.value_input bits hc₀, h.code.value_input bits hc₁,
      lowConsistent.code.value_input bits hl₂, lowConsistent.code.value_input bits hl₃]
    change (if h.code.value bits second then
       if h.code.value bits first then bits (control + 3) else bits (control + 2)
      else if h.code.value bits first then bits (control + 1) else bits control) = _
    cases h.code.value bits first <;> cases h.code.value bits second <;>
      simp [control, Nat.add_assoc]
  obtain ⟨h', hKeep, hProduce⟩ := nextConsistent.record_one b _ (allInputs.1 ▸ (by omega))
    (b.produces_one (.inr hb)) nextBound hValue
  refine ⟨allInputs, h', fun s hs' => ?_, hProduce⟩
  apply hKeep s
  have hStorage : next.1.blockWires = a.blockWires :=
    (high.1.mux_blockWires ..).trans ((low.1.mux_blockWires ..).trans (a.mux_blockWires ..))
  rwa [Assembly.lookup_eq allInputs hStorage]

/-- Emitting a ready block realizes its prescribed outputs and retains every available signal. -/
theorem Block.emit_consistent {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (b : Block)
    (ready : b.ready a) (fits : b.controlFits a.programWidth)
    (hEq : b.Equations a.programWidth bits blocks) :
    ∃ next, b.emit a = some next ∧ a.sameInputs next ∧
      Nonempty (next.Consistent bits blocks) ∧
      (∀ s, (a.lookup s).isSome → (next.lookup s).isSome) ∧
      ∀ k, b.produces k → (next.lookup (.block k)).isSome := by
  obtain ⟨f, hf⟩ : ∃ f, a.lookup b.first = some f := by
    have hh : (a.lookup b.first).isSome := (Bool.and_eq_true_iff.mp ready).1
    exact Option.isSome_iff_exists.mp hh
  obtain ⟨s, hs⟩ : ∃ s, a.lookup b.second = some s := by
    have hh : (a.lookup b.second).isSome := (Bool.and_eq_true_iff.mp ready).2
    exact Option.isSome_iff_exists.mp hh
  obtain ⟨hfBound, hfValue⟩ := h.lookup hf
  obtain ⟨hsBound, hsValue⟩ := h.lookup hs
  unfold Block.Equations at hEq
  rw [← hfValue, ← hsValue] at hEq
  cases hk : b.kind with
  | switch =>
    have hfits : b.control < a.programWidth := by
      simpa [Block.controlFits, hk] using fits
    obtain ⟨hInputs, h', hKeep, hProduce⟩ :=
      h.switch b.control f s hfits hfBound hsBound (by simpa [hk] using hEq)
    refine ⟨_, by simp [Block.emit, hk, hf, hs], hInputs, h', hKeep, ?_⟩
    intro k hk'
    rcases (show k = 2 * b.control ∨ k = 2 * b.control + 1 from by
      simpa [Block.produces, hk] using hk') with rfl | rfl
    · exact hProduce 0
    · exact hProduce 1
  | bypass =>
    have hfits : b.control < a.programWidth := by
      simpa [Block.controlFits, hk] using fits
    obtain ⟨hInputs, h', hKeep, hProduce⟩ :=
      h.bypass b hk f s hfits hfBound hsBound (by simpa [hk] using hEq)
    exact ⟨_, by simp [Block.emit, hk, hf, hs], hInputs, h', hKeep, hProduce⟩
  | table =>
    have hfits : b.control + 3 < a.programWidth := by
      simpa [Block.controlFits, hk] using fits
    obtain ⟨hInputs, h', hKeep, hProduce⟩ :=
      h.table b hk f s hfits hfBound hsBound (by simpa [hk] using hEq)
    exact ⟨_, by simp [Block.emit, hk, hf, hs], hInputs, h', hKeep, hProduce⟩

end Obfuscation.Universal

end
