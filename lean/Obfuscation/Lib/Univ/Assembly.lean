module

public import Obfuscation.Defs.UnivBenes
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (universalBenesCircuit size_universalBenesCircuit)

/-- A typed program for the assembler's raw gate list. -/
structure Assembly.ProgramCode (a : Assembly) where
  gateCount : ℕ
  program : Program Boolean.signature a.zeroWire gateCount
  code_eq : program.code = a.gates.toList

theorem Assembly.ProgramCode.gateCount_eq {a : Assembly} (code : a.ProgramCode) :
    code.gateCount = a.gates.size := by
  rw [← Program.length_code code.program, code.code_eq, Array.length_toList]

/-- Evaluate a numbered wire of the assembler's gate list with the numbered input bits. -/
def Assembly.ProgramCode.value {a : Assembly} (code : a.ProgramCode)
    (bits : ℕ → Bool) (i : ℕ) : Bool :=
  if hi : i < a.zeroWire + code.gateCount then
    code.program.trace Boolean.interpretation (fun j => bits j.val) (Wire.ofNat i hi)
  else false

theorem Assembly.ProgramCode.value_toNat {a : Assembly} (code : a.ProgramCode)
    (bits : ℕ → Bool) (w : Wire a.zeroWire code.gateCount) :
    code.value bits w.toNat =
      code.program.trace Boolean.interpretation (fun j => bits j.val) w := by
  simp [Assembly.ProgramCode.value, w.toNat_lt]

/-- Appending a gate template continues the typed program, preserving old wire values. -/
theorem Assembly.ProgramCode.appendCircuit {a : Assembly} (code : a.ProgramCode)
    {n o : ℕ} (C : def_circuit n o) (inputs : Fin n → ℕ)
    (hinputs : ∀ i, inputs i < a.zeroWire + a.gates.size) :
    let next := (a.appendCircuit C inputs).1
    let outputs := (a.appendCircuit C inputs).2
    ∃ nextCode : next.ProgramCode,
      (∀ bits i, i < a.zeroWire + a.gates.size →
        nextCode.value bits i = code.value bits i) ∧
      (∀ j, outputs j < next.zeroWire + next.gates.size) ∧
      (∀ bits j, nextCode.value bits (outputs j) =
          evalCircuit C (fun i => code.value bits (inputs i)) j) := by
  let next := (a.appendCircuit C inputs).1
  let outputs := (a.appendCircuit C inputs).2
  let feed : Fin n → Wire a.zeroWire code.gateCount :=
    fun i => Wire.ofNat (inputs i) (by rw [code.gateCount_eq]; exact hinputs i)
  have hrelabel (i : ℕ) :
      Program.appendWireCode a.zeroWire n code.gateCount feed i =
        if h : i < n then inputs ⟨i, h⟩ else a.zeroWire + a.gates.size + (i - n) := by
    simp [Program.appendWireCode, feed, code.gateCount_eq]
  have hcode : (code.program.append feed C.program).code = next.gates.toList := by
    rw [Program.code_append, code.code_eq]
    simp only [next, Assembly.appendCircuit, Array.toList_append]
    congr 1
    have hren := funext hrelabel
    simp only [hren]
    rfl
  have houtput (j : Fin o) :
      (Program.appendedWire feed (C.outputs j)).toNat = outputs j := by
    rw [Program.appendedWire_toNat, hrelabel]
    simp [outputs, Assembly.appendCircuit, Circuit.code]
  let nextCode : next.ProgramCode := ⟨_, code.program.append feed C.program, hcode⟩
  refine ⟨nextCode, ?_, ?_, ?_⟩
  · intro bits i hi
    let w : Wire a.zeroWire code.gateCount :=
      Wire.ofNat i (by rwa [code.gateCount_eq])
    have hw : w.toNat = i := by simp [w]
    let w' : Wire next.zeroWire nextCode.gateCount := w.castAdd C.size
    have hw' : w'.toNat = i := (Wire.toNat_castAdd w _).trans hw
    calc
      _ = nextCode.value bits w'.toNat := congrArg (nextCode.value bits) hw'.symm
      _ = _ := nextCode.value_toNat bits w'
      _ = _ := Program.trace_append_castAdd code.program feed Boolean.interpretation
        (fun j => bits j.val) C.program w
      _ = code.value bits w.toNat := (code.value_toNat bits w).symm
      _ = _ := congrArg (code.value bits) hw
  · intro j
    change outputs j < next.zeroWire + next.gates.size
    rw [← houtput j, ← nextCode.gateCount_eq]
    exact Wire.toNat_lt _
  · intro bits j
    let w' : Wire next.zeroWire nextCode.gateCount := Program.appendedWire feed (C.outputs j)
    have hw' : w'.toNat = outputs j := houtput j
    change nextCode.value bits (outputs j) = _
    rw [← hw', nextCode.value_toNat]
    change (code.program.append feed C.program).trace Boolean.interpretation
      (fun j : Fin a.zeroWire => bits j.val) (Program.appendedWire feed (C.outputs j)) =
      C.program.trace Boolean.interpretation _ (C.outputs j)
    rw [Program.trace_append_appendedWire]
    congr 1
    funext i
    have hfeed : (feed i).toNat = inputs i := Wire.toNat_ofNat _ _
    rw [← code.value_toNat, hfeed]

theorem Assembly.ProgramCode.value_input {a : Assembly} (code : a.ProgramCode)
    (bits : ℕ → Bool) {i : ℕ} (hi : i < a.zeroWire) :
    code.value bits i = bits i :=
  code.value_toNat bits (Wire.input ⟨i, hi⟩)

def Assembly.ProgramCode.start (programWidth dataWidth : ℕ) :
    (Assembly.start programWidth dataWidth).ProgramCode :=
  ⟨1, .gate .empty ⟨.const false, Fin.elim0⟩, rfl⟩

theorem Assembly.ProgramCode.start_value_zero (programWidth dataWidth : ℕ) (bits : ℕ → Bool) :
    (Assembly.ProgramCode.start programWidth dataWidth).value bits (programWidth + dataWidth) =
      false :=
  (Assembly.ProgramCode.start programWidth dataWidth).value_toNat bits
    (Wire.gate ⟨0, Nat.zero_lt_one⟩)

private theorem eval_mux_one (control low high : Bool) :
    evalCircuit (Boolean.muxCircuit 1) ![control, high, low] 0 =
      if control then high else low := by
  cases control <;> cases low <;> cases high <;> decide

/-- Numbered wire semantics of the assembler's conditional selector, including shared arms. -/
theorem Assembly.ProgramCode.mux {a : Assembly} (code : a.ProgramCode)
    (control low high : ℕ)
    (hc : control < a.zeroWire + a.gates.size) (hl : low < a.zeroWire + a.gates.size)
    (hh : high < a.zeroWire + a.gates.size) :
    let next := (a.mux control low high).1
    let output := (a.mux control low high).2
    a.gates.size ≤ next.gates.size ∧
      ∃ nextCode : next.ProgramCode,
        (∀ bits i, i < a.zeroWire + a.gates.size →
          nextCode.value bits i = code.value bits i) ∧
        output < next.zeroWire + next.gates.size ∧
        ∀ bits, nextCode.value bits output =
          if code.value bits control then code.value bits high else code.value bits low := by
  by_cases h : low = high
  · subst high
    have hmux : a.mux control low low = (a, low) := by simp [Assembly.mux]
    rw [hmux]
    exact ⟨le_rfl, code, fun _ _ _ => rfl, hl, fun _ => by simp⟩
  · let inputs : Fin 3 → ℕ := ![control, high, low]
    have hmux : a.mux control low high = ((a.appendCircuit (Boolean.muxCircuit 1) inputs).1,
        (a.appendCircuit (Boolean.muxCircuit 1) inputs).2 0) := by
      simp [Assembly.mux, h, inputs]
    rw [hmux]
    have hInputs : ∀ i, inputs i < a.zeroWire + a.gates.size := by
      intro i
      fin_cases i <;> assumption
    obtain ⟨nextCode, hOld, hOutput, hValue⟩ :=
      code.appendCircuit (Boolean.muxCircuit 1) inputs hInputs
    refine ⟨by simp [Assembly.appendCircuit], nextCode, hOld, hOutput 0, fun bits => ?_⟩
    have heval := hValue bits 0
    have hInputsValue : (fun i => code.value bits (inputs i)) =
        ![code.value bits control, code.value bits high, code.value bits low] := by
      funext i
      fin_cases i <;> rfl
    rw [hInputsValue, eval_mux_one] at heval
    exact heval

/-- Convert a completed assembly into a circuit with the designated numbered outputs. -/
theorem Assembly.ProgramCode.ofCode {a : Assembly} (code : a.ProgramCode)
    {o : ℕ} (outputs : Fin o → ℕ)
    (houtputs : ∀ j, outputs j < a.zeroWire + a.gates.size) :
    ∃ C : def_circuit a.zeroWire o,
      Circuit.ofCode a.zeroWire o (a.gates.toList, List.ofFn outputs) = some C ∧
      ∀ bits j, evalCircuit C (fun i => bits i.val) j = code.value bits (outputs j) := by
  let outputWires : Fin o → Wire a.zeroWire code.gateCount :=
    fun j => Wire.ofNat (outputs j) (by rw [code.gateCount_eq]; exact houtputs j)
  let C : def_circuit a.zeroWire o := ⟨code.program, outputWires⟩
  have hc : C.code = (a.gates.toList, List.ofFn outputs) := by
    simp [C, Circuit.code, code.code_eq, outputWires]
  refine ⟨C, hc ▸ Circuit.ofCode_code C, fun bits j => ?_⟩
  change code.program.trace Boolean.interpretation _ (outputWires j) = _
  have hw : (outputWires j).toNat = outputs j := Wire.toNat_ofNat _ _
  simpa only [hw] using (code.value_toNat bits (outputWires j)).symm

def blockGateBudget (block : Block) : ℕ :=
  match block.kind with
  | .switch => 24
  | .bypass => 4
  | .table => 12

private theorem appendCircuit_gates_size {n o : ℕ} (assembly : Assembly)
    (C : def_circuit n o) (inputs : Fin n → ℕ) :
    (assembly.appendCircuit C inputs).1.gates.size = assembly.gates.size + C.size := by
  simp [Assembly.appendCircuit]
  exact Circuit.length_code_fst C

private theorem mux_gates_size (assembly : Assembly) (control low high : ℕ) :
    (assembly.mux control low high).1.gates.size ≤ assembly.gates.size + 4 := by
  unfold Assembly.mux
  split
  · simp
  · rw [appendCircuit_gates_size, Boolean.size_muxCircuit]

private theorem benesSwitch_size : benesSwitch.size ≤ 24 := by
  have bound := size_convertB2 (universalBenesCircuit 1)
  rw [size_universalBenesCircuit] at bound
  exact bound

theorem emitBlock_gates_size (block : Block) {initial final : Assembly}
    (h : Block.emit initial block = some final) :
    final.gates.size ≤ initial.gates.size + blockGateBudget block := by
  obtain ⟨kind, control, first, second⟩ := block
  unfold Block.emit at h
  obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases kind with
  | switch =>
    simp only [Option.pure_def, Option.some.injEq] at h
    subst final
    change (initial.appendCircuit benesSwitch ![a, b, control]).1.gates.size ≤ _
    rw [appendCircuit_gates_size]
    have := benesSwitch_size
    change _ ≤ initial.gates.size + 24
    omega
  | bypass =>
    simp only [Option.pure_def, Option.some.injEq] at h
    subst final
    exact mux_gates_size initial control a b
  | table =>
    simp only [Option.pure_def, Option.some.injEq] at h
    subst final
    let low := initial.mux a control (control + 1)
    let high := low.1.mux a (control + 2) (control + 3)
    change (high.1.mux b low.2 high.2).1.gates.size ≤ initial.gates.size + 12
    have hlow : low.1.gates.size ≤ initial.gates.size + 4 := mux_gates_size _ _ _ _
    have hhigh : high.1.gates.size ≤ low.1.gates.size + 4 := mux_gates_size _ _ _ _
    have hout := mux_gates_size high.1 b low.2 high.2
    omega

theorem blockGateBudget_le (block : Block) : blockGateBudget block ≤ 24 := by
  cases hk : block.kind <;> simp [blockGateBudget, hk]

end Obfuscation.Universal

end
