module

public import Obfuscation.Lib.Univ.PaddedCode
public import Obfuscation.Defs.UnivBenes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Natural-number encoding for the three kinds of block operands. -/
def Signal.number : Signal → ℕ
  | .zero => 0
  | .input i => 2 * i + 1
  | .block i => 2 * i + 2

/-- The four fields of a block, with unary encodings for their numeric values. -/
abbrev BlockData := ℕ × ℕ × ℕ × ℕ

abbrev encBlockData : BlockData ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

def Block.data (b : Block) : BlockData :=
  ((match b.kind with | .switch => 0 | .bypass => 1 | .table => 2),
    b.control, b.first.number, b.second.number)

/-- A list representation of the frozen assembler state. -/
abbrev AssemblyData := ℕ × ℕ × List (Boolean.Op × List ℕ) × List (Option ℕ)

abbrev encAssemblyGate : (Boolean.Op × List ℕ) ↪ List Bool :=
  encProd circuitGateEncoding (encList encUnary)

abbrev encAssemblyData : AssemblyData ↪ List Bool :=
  encProd encUnary (encProd encUnary
    (encProd (encList encAssemblyGate) (encList (encSilentOption encUnary))))

def Assembly.data (a : Assembly) : AssemblyData :=
  (a.programWidth, a.dataWidth, a.gates.toList, a.blockWires.toList)

def AssemblyData.lookup (a : AssemblyData) (signal : ℕ) : Option ℕ :=
  if signal = 0 then some (a.1 + a.2.1) else
    if signal % 2 = 1 then
      if signal / 2 < a.2.1 then some (a.1 + signal / 2) else none
    else a.2.2.2.getD (signal / 2 - 1) none

theorem Assembly.data_lookup (a : Assembly) (s : Signal) :
    a.data.lookup s.number = a.lookup s := by
  cases s with
  | zero => rfl
  | input i =>
    have hDiv : (2 * i + 1) / 2 = i := by omega
    have hMod : (2 * i + 1) % 2 = 1 := by omega
    simp [AssemblyData.lookup, Assembly.data, Assembly.lookup, Signal.number, hDiv, hMod]
  | block i =>
    have hDiv : (2 * i + 2) / 2 - 1 = i := by omega
    have hMod : (2 * i + 2) % 2 ≠ 1 := by omega
    have hPos : 2 * i + 2 ≠ 0 := by omega
    simp only [AssemblyData.lookup, Assembly.data, Assembly.lookup, Signal.number, hDiv, hMod, hPos,
      ite_false]
    change (a.blockWires.toList[i]?).getD none = _
    rw [Array.getElem?_toList]
    cases a.blockWires[i]? <;> rfl

theorem assemblyData_lookup_polyTime :
    ComputableInPolyTime (fun p : AssemblyData × ℕ => p.1.lookup p.2)
      (encProd encAssemblyData encUnary) (encSilentOption encUnary) := by
  let hState := fst encAssemblyData encUnary
  let hSignal := snd encAssemblyData encUnary
  let hPW := hState.fst'
  let hDW := hState.snd'.fst'
  let hStored := hState.snd'.snd'.snd'
  let hDiv := unary_div' hSignal (const 2)
  let hMod := unary_mod' hSignal (const 2)
  have hZero := unary_beq hSignal (const 0)
  have hOdd := unary_beq hMod (const 1)
  have hInput := unary_lt' hDiv hDW
  have hStoredLookup := listGetDWithInput hStored
    (unary_sub' hDiv (const 1)) (none : Option ℕ)
  have h := ite' hZero ((optionSome encUnary).comp (unary_add' hPW hDW))
    (ite' hOdd (ite' hInput ((optionSome encUnary).comp (unary_add' hPW hDiv)) (const none))
      hStoredLookup)
  simpa only [AssemblyData.lookup, Function.comp_def, decide_eq_true_eq, beq_iff_eq,
    hSignal, hPW, hState, hDW, hDiv, hMod, hStored] using h

/-- The frozen readiness test reads two stored operands. -/
def AssemblyData.ready (a : AssemblyData) (b : BlockData) : Bool :=
  (a.lookup b.2.2.1).isSome && (a.lookup b.2.2.2).isSome

theorem Assembly.data_ready (a : Assembly) (b : Block) :
    a.data.ready b.data = b.ready a := by
  simp [AssemblyData.ready, Assembly.data_lookup, Block.data, Block.ready]

theorem assemblyData_ready_polyTime :
    ComputableInPolyTime (fun p : AssemblyData × BlockData => p.1.ready p.2)
      (encProd encAssemblyData encBlockData) encBool := by
  let ha := fst encAssemblyData encBlockData
  let hb := snd encAssemblyData encBlockData
  let hFirst := hb.snd'.snd'.fst'
  let hSecond := hb.snd'.snd'.snd'
  exact bool_and' (optionIsSome (assemblyData_lookup_polyTime.comp (ha.prod hFirst)))
    (optionIsSome (assemblyData_lookup_polyTime.comp (ha.prod hSecond)))

/-- A record step stores the numbered wire in the designated block slot. -/
def AssemblyData.record (a : AssemblyData) (control wire arm : ℕ) : AssemblyData :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2.set (2 * control + arm) (some wire))

theorem Assembly.data_record (a : Assembly) (control wire arm : ℕ) :
    a.data.record control wire arm = (a.record control wire arm).data := by
  simp [AssemblyData.record, Assembly.record, Assembly.data]

private theorem assemblyData_record_polyTime {α : Type} {enc : α ↪ List Bool}
    {state : α → AssemblyData} {control wire arm : α → ℕ}
    (hState : ComputableInPolyTime state enc encAssemblyData)
    (hControl : ComputableInPolyTime control enc encUnary)
    (hWire : ComputableInPolyTime wire enc encUnary) (hArm : ComputableInPolyTime arm enc encUnary) :
    ComputableInPolyTime (fun a => (state a).record (control a) (wire a) (arm a))
      enc encAssemblyData :=
  hState.fst'.prod (hState.snd'.fst'.prod (hState.snd'.snd'.fst'.prod
    (listSetWithInput (encSilentOption encUnary) hState.snd'.snd'.snd'
      (unary_add' (unary_mul' (const 2) hControl) hArm) ((optionSome encUnary).comp hWire))))

abbrev TemplateParameters := ℕ × ℕ × List ℕ

private abbrev encTemplateParameters : TemplateParameters ↪ List Bool :=
  encProd encUnary (encProd encUnary (encList encUnary))

def templateWire (parameters : TemplateParameters) (wire : ℕ) : ℕ :=
  if wire < parameters.1 then parameters.2.2.getD wire 0
  else parameters.2.1 + (wire - parameters.1)

private theorem templateWire_polyTime :
    ComputableInPolyTime (fun p : TemplateParameters × ℕ => templateWire p.1 p.2)
      (encProd encTemplateParameters encUnary) encUnary := by
  let hp := fst encTemplateParameters encUnary
  let hw := snd encTemplateParameters encUnary
  exact ite_decide (unary_lt' hw hp.fst') (listGetDWithInput hp.snd'.snd' hw 0)
    (unary_add' hp.snd'.fst' (unary_sub' hw hp.fst'))

private theorem templateGate_polyTime :
    ComputableInPolyTime (fun p : TemplateParameters × (Boolean.Op × List ℕ) =>
      (p.2.1, p.2.2.map (templateWire p.1)))
      (encProd encTemplateParameters encAssemblyGate) encAssemblyGate := by
  let hp := fst encTemplateParameters encAssemblyGate
  let hg := snd encTemplateParameters encAssemblyGate
  exact hg.fst'.prod (mapWith templateWire_polyTime hp hg.snd')

/-- Append a fixed template using raw list operations. The input list has one entry per template port. -/
def AssemblyData.appendTemplate {n o : ℕ} (a : AssemblyData) (C : def_circuit n o)
    (inputs : List ℕ) : AssemblyData × List ℕ :=
  let parameters : TemplateParameters := (n, a.1 + a.2.1 + a.2.2.1.length, inputs)
  let code := relabelCode (templateWire parameters) C.code
  ((a.1, a.2.1, a.2.2.1 ++ code.1, a.2.2.2), code.2)

theorem Assembly.data_appendCircuit {n o : ℕ} (a : Assembly) (C : def_circuit n o)
    (inputs : Fin n → ℕ) :
    a.data.appendTemplate C (List.ofFn inputs) =
      ((a.appendCircuit C inputs).1.data, List.ofFn (a.appendCircuit C inputs).2) := by
  have hWire (i : ℕ) : templateWire (n, a.zeroWire + a.gates.size, List.ofFn inputs) i =
      if h : i < n then inputs ⟨i, h⟩ else a.zeroWire + a.gates.size + (i - n) := by
    unfold templateWire
    split
    · rename_i hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    · rfl
  have hOut (j : Fin o) : (Circuit.code C).2[j.val]? = some (C.outputs j).toNat := by
    simp [Circuit.code, j.isLt]
  have hOutWire (j : Fin o) : (a.appendCircuit C inputs).2 j =
      templateWire (n, a.zeroWire + a.gates.size, List.ofFn inputs) (C.outputs j).toNat := by
    simp only [Assembly.appendCircuit, hOut, Option.map_some, Option.getD_some, hWire]
  refine Prod.ext ?_ ?_
  · simp only [AssemblyData.appendTemplate, relabelCode, Assembly.data, Assembly.appendCircuit,
      Array.length_toList, Array.toList_append]
    change (a.programWidth, a.dataWidth, a.gates.toList ++
      (Circuit.code C).1.map (fun gate =>
        (gate.1, gate.2.map (templateWire (n, a.zeroWire + a.gates.size, List.ofFn inputs)))),
      a.blockWires.toList) = _
    simp only [show templateWire (n, a.zeroWire + a.gates.size, List.ofFn inputs) =
      _ from funext hWire]
  · simp only [AssemblyData.appendTemplate, Assembly.data, relabelCode, Circuit.code,
      Array.length_toList, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => (hOutWire j).symm)

private theorem assemblyData_appendTemplate_polyTime {α : Type} {enc : α ↪ List Bool}
    {state : α → AssemblyData} {inputs : α → List ℕ}
    (hState : ComputableInPolyTime state enc encAssemblyData)
    (hInputs : ComputableInPolyTime inputs enc (encList encUnary))
    {n o : ℕ} (C : def_circuit n o) :
    ComputableInPolyTime (fun a => (state a).appendTemplate C (inputs a))
      enc (encProd encAssemblyData (encList encUnary)) := by
  let hPW := hState.fst'
  let hDW := hState.snd'.fst'
  let hGates := hState.snd'.snd'.fst'
  let hBlockWires := hState.snd'.snd'.snd'
  let hLen := (length_list encAssemblyGate).comp hGates
  have hp := (const (encIn := enc) (encOut := encUnary) n).prod
    ((unary_add' (unary_add' hPW hDW) hLen).prod hInputs)
  have hGatesPart := mapWith templateGate_polyTime hp (const C.code.1)
  have hOutputs := mapWith templateWire_polyTime hp (const C.code.2)
  simpa only [AssemblyData.appendTemplate, relabelCode, Function.comp_def] using
    (hPW.prod (hDW.prod ((listAppend' hGates hGatesPart).prod hBlockWires))).prod hOutputs

/-- Apply a one-bit mux template, or return the shared wire when both arms coincide. -/
def AssemblyData.mux (a : AssemblyData) (control low high : ℕ) : AssemblyData × ℕ :=
  if low = high then (a, low) else
    let next := a.appendTemplate (Boolean.muxCircuit 1) [control, high, low]
    (next.1, next.2.headD (a.1 + a.2.1))

theorem Assembly.data_mux (a : Assembly) (control low high : ℕ) :
    a.data.mux control low high = ((a.mux control low high).1.data, (a.mux control low high).2) := by
  by_cases h : low = high
  · simp [AssemblyData.mux, Assembly.mux, h]
  · have hList : [control, high, low] = List.ofFn ![control, high, low] := by simp
    rw [AssemblyData.mux, Assembly.mux, ite_eq_right h, ite_eq_right h, hList, a.data_appendCircuit]
    rfl

private theorem assemblyData_mux_polyTime {α : Type} {enc : α ↪ List Bool}
    {state : α → AssemblyData} {control low high : α → ℕ}
    (hState : ComputableInPolyTime state enc encAssemblyData)
    (hControl : ComputableInPolyTime control enc encUnary)
    (hLow : ComputableInPolyTime low enc encUnary) (hHigh : ComputableInPolyTime high enc encUnary) :
    ComputableInPolyTime (fun a => (state a).mux (control a) (low a) (high a))
      enc (encProd encAssemblyData encUnary) := by
  let inputs := cons' hControl (cons' hHigh (cons' hLow (const [])))
  let hStep := assemblyData_appendTemplate_polyTime hState inputs (Boolean.muxCircuit 1)
  let hFallback := unary_add' hState.fst' hState.snd'.fst'
  have hResult := listHeadDWithInput hStep.snd' hFallback
  simpa only [AssemblyData.mux, beq_iff_eq, inputs] using
    ite' (unary_beq hLow hHigh) (hState.prod hLow) (hStep.fst'.prod hResult)

/-- Emit a ready block using its numbered operands and fixed gate templates. -/
def AssemblyData.emitReady (a : AssemblyData) (b : BlockData) : AssemblyData :=
  let first := (a.lookup b.2.2.1).getD 0
  let second := (a.lookup b.2.2.2).getD 0
  let control := b.2.1
  if b.1 = 0 then
    let next := a.appendTemplate benesSwitch [first, second, control]
    (next.1.record control (next.2.headD 0) 0).record control (next.2.getD 1 0) 1
  else if b.1 = 1 then
    let next := a.mux control first second
    next.1.record control next.2 0
  else
    let low := a.mux first control (control + 1)
    let high := low.1.mux first (control + 2) (control + 3)
    let next := high.1.mux second low.2 high.2
    next.1.record control next.2 0

theorem Assembly.data_emitReady_of_emit {a next : Assembly} {b : Block}
    (h : b.emit a = some next) : a.data.emitReady b.data = next.data := by
  unfold Block.emit at h
  obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨second, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases hk : b.kind
  · simp only [hk, Option.pure_def, Option.some.injEq] at h
    subst next
    simp only [AssemblyData.emitReady, Block.data, hk, Assembly.data_lookup, hf, hs,
      Option.getD_some, ↓reduceIte]
    have hList : [first, second, b.control] = List.ofFn ![first, second, b.control] := by simp
    rw [hList, a.data_appendCircuit]
    change (((a.appendCircuit benesSwitch ![first, second, b.control]).1.data.record b.control
      ((a.appendCircuit benesSwitch ![first, second, b.control]).2 0) 0).record b.control
      ((a.appendCircuit benesSwitch ![first, second, b.control]).2 1) 1) = _
    rw [Assembly.data_record, Assembly.data_record]
  · simp only [hk, Option.pure_def, Option.some.injEq] at h
    subst next
    simp only [AssemblyData.emitReady, Block.data, hk, Assembly.data_lookup, hf, hs,
      Option.getD_some, Nat.one_ne_zero, ↓reduceIte, Assembly.data_mux, Assembly.data_record]
  · simp only [hk, Option.pure_def, Option.some.injEq] at h
    subst next
    simp only [AssemblyData.emitReady, Block.data, hk, Assembly.data_lookup, hf, hs,
      Option.getD_some, Nat.reduceEqDiff, ↓reduceIte, Assembly.data_mux, Assembly.data_record]

theorem assemblyData_emitReady_polyTime :
    ComputableInPolyTime (fun p : AssemblyData × BlockData => p.1.emitReady p.2)
      (encProd encAssemblyData encBlockData) encAssemblyData := by
  let ha := fst encAssemblyData encBlockData
  let hb := snd encAssemblyData encBlockData
  let kind := hb.fst'
  let control := hb.snd'.fst'
  let first := (optionGetD encUnary).comp
    ((assemblyData_lookup_polyTime.comp (ha.prod hb.snd'.snd'.fst')).prod (const 0))
  let second := (optionGetD encUnary).comp
    ((assemblyData_lookup_polyTime.comp (ha.prod hb.snd'.snd'.snd')).prod (const 0))
  have hSwitchTemplate := assemblyData_appendTemplate_polyTime ha
    (cons' first (cons' second (cons' control (const [])))) benesSwitch
  have hSwitch₀ := listGetDWithInput hSwitchTemplate.snd' (const 0) 0
  have hSwitch₁ := listGetDWithInput hSwitchTemplate.snd' (const 1) 0
  have hSwitch := assemblyData_record_polyTime (assemblyData_record_polyTime hSwitchTemplate.fst'
      control hSwitch₀ (const 0)) control hSwitch₁ (const 1)
  have hBypassMux := assemblyData_mux_polyTime ha control first second
  have hBypass := assemblyData_record_polyTime hBypassMux.fst' control hBypassMux.snd' (const 0)
  have hLow := assemblyData_mux_polyTime ha first control (unary_add' control (const 1))
  have hHigh := assemblyData_mux_polyTime hLow.fst' first (unary_add' control (const 2))
    (unary_add' control (const 3))
  have hTableMux := assemblyData_mux_polyTime hHigh.fst' second hLow.snd' hHigh.snd'
  have hTable := assemblyData_record_polyTime hTableMux.fst' control hTableMux.snd' (const 0)
  have h := ite' (unary_beq kind (const 0)) hSwitch
    (ite' (unary_beq kind (const 1)) hBypass hTable)
  refine h.of_enc_eq fun p => congrArg encAssemblyData ?_
  simp only [beq_iff_eq, AssemblyData.emitReady, Option.getD, Function.comp_def]
  split_ifs <;> rfl

end Obfuscation.Universal

end
