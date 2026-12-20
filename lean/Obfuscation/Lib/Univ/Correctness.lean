module

public import Obfuscation.Lib.Univ.RouteEvaluation
public import Obfuscation.Lib.Univ.NormalizationEvaluation

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)

private def numberedInputs {n : ℕ} (word : Array Bool) (x : def_bits n) (i : ℕ) : Bool :=
  if i < word.size then word[i]?.getD false
  else if hi : i - word.size < n then x ⟨i - word.size, hi⟩ else false

private theorem numberedInputs_program {n : ℕ} (word : Array Bool) (x : def_bits n) :
    ArrayWordMatches (numberedInputs word x) 0 word := by
  intro j hj
  simp [numberedInputs, hj]

private theorem numberedInputs_data {n : ℕ} (word : Array Bool) (x : def_bits n) (i : Fin n) :
    numberedInputs word x (word.size + i.val) = x i := by
  simp [numberedInputs, i.isLt]

private theorem numberedInputs_of_append {n m : ℕ} {word : Array Bool} (hM : word.size = m)
    (x : def_bits n) :
    (fun i : Fin (m + n) => numberedInputs word x i.val) =
      bitsAppend (fun j => word[j.val]?.getD false) x := by
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp [numberedInputs, hM, j.isLt]
  | right j =>
    simp [numberedInputs, hM, j.isLt]

private theorem evaluator_site_tables {depth n : ℕ} {norm : NormalizedCircuit}
    {bits vals : ℕ → Bool}
    (hTables : ArrayWordMatches bits (routerControlWidth depth) norm.tables)
    (hLen : norm.tables.size = 4 * 2 ^ depth)
    (hEq : ∀ b ∈ evaluatorBlocks depth n, b.Equations (programWidthAtDepth depth) bits vals) :
    SiteTableEquations n (2 ^ depth) norm
      (fun p => (evaluatorSource depth n p).value (programWidthAtDepth depth) bits vals)
      (fun p => (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false p).value
        (programWidthAtDepth depth) bits vals) := by
  intro p hN hCap
  let sw := programWidthAtDepth depth
  let target (q : ℕ) :=
    (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false q).value sw bits vals
  let a := tableAddress (target (2 * p)) (target (2 * p + 1))
  have hAddr := a.isLt
  have h := hEq _ (evaluatorTableBlock_mem hN hCap)
  change vals (2 * (routerControlWidth depth + 4 * p)) =
    bits (routerControlWidth depth + 4 * p + (if target (2 * p) then 1 else 0) +
      (if target (2 * p + 1) then 2 else 0)) at h
  have hIdx : routerControlWidth depth + 4 * p + (if target (2 * p) then 1 else 0) +
      (if target (2 * p + 1) then 2 else 0) = routerControlWidth depth + (4 * p + a.val) := by
    dsimp only [a, tableAddress]
    omega
  change (evaluatorSource depth n p).value sw bits vals = tableRead norm.tables p a
  rw [evaluatorSource, ite_eq_right (Nat.not_lt.mpr hN)]
  change vals (2 * (routerControlWidth depth + 4 * p) + 0) = _
  rw [Nat.add_zero, h, hIdx, hTables _ (by rw [hLen]; omega)]
  rfl

set_option maxHeartbeats 1200000 in
theorem evaluatorAtDepth_compiled (hSwitch : RouterSwitchLaw) (hStrip : RouteStrippingLaw)
    {depth n o : ℕ} (C : def_circuit n o) (hSize : circuitSize C ≤ 2 ^ depth)
    (hPorts : n + o ≤ 2 ^ depth) (x : def_bits n) :
    ∃ E : def_circuit (programWidthAtDepth depth + n) o, ∃ w : def_bits (programWidthAtDepth depth),
      evaluatorAtDepth depth n o = some E ∧ programAtDepth depth C = some w ∧
      evalCircuit E (bitsAppend w x) = evalCircuit C x := by
  obtain ⟨norm, hNorm, htSize⟩ := normalizeCircuit_some C hSize
  have hValid := normalizeCircuit_validDemands C hSize hNorm
  obtain ⟨π, hPerm, hP⟩ := completePermutation_spec hValid
  obtain ⟨sw, bp, hRoute, hSw, hBp⟩ := routeForward_length hStrip (depth + 1) π norm.wires
  let code := sw ++ bp ++ norm.tables
  have hCode : code.size = programWidthAtDepth depth := by
    simp [code, hSw, hBp, htSize, programWidthAtDepth, routerControlWidth, Nat.add_assoc]
  have hRouter : routerProgram depth norm.wires = some (sw ++ bp) := by
    simp [routerProgram, hValid, hPerm, hRoute]
  let w : def_bits (programWidthAtDepth depth) := fun j => code[j.val]?.getD false
  have hProg : programAtDepth depth C = some w := by
    unfold programAtDepth
    rw [hNorm]
    simp only [hRouter, bind, Option.bind_some]
    change (if code.size = programWidthAtDepth depth then some w else none) = _
    simp [hCode]
  let bits := numberedInputs code x
  obtain ⟨vals, E, hEq, hE, hEval⟩ := evaluatorAtDepth_eval_blocks hPorts bits
  let src (p : ℕ) := evaluatorSource depth n (p / 2)
  let targets (p : ℕ) :=
    (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false p).value
      (programWidthAtDepth depth) bits vals
  let sites (p : ℕ) := (evaluatorSource depth n p).value (programWidthAtDepth depth) bits vals
  have hRouterEq : ∀ b ∈ routerBlocks (depth + 1) 0 (benesSwitchCount (depth + 1)) false src,
      b.Equations (programWidthAtDepth depth) bits vals :=
    fun b hb => hEq b (List.mem_append_left _ hb)
  have hWords := numberedInputs_program code x
  have hInSW : ArrayWordMatches bits 0 sw := hWords.append_left.append_left
  have hInBP : ArrayWordMatches bits (benesSwitchCount (depth + 1)) bp := by
    simpa only [Nat.zero_add, hSw] using hWords.append_left.append_right
  have hInTables : ArrayWordMatches bits (routerControlWidth depth) norm.tables := by
    simpa only [Nat.zero_add, Array.size_append, hSw, hBp, routerControlWidth] using hWords.append_right
  have hAllow : AllowsDemands false norm.wires := fun w hw _ => ((validDemands_iff _ _).mp hValid |>.1 w hw).1
  have hTrack := routeForward_tracks hSwitch hStrip (RoutedDemands.of_valid hValid hP)
    hAllow hRoute hInSW hInBP hRouterEq
  have hInp (i : Fin n) : sites i.val = x i := by
    change (evaluatorSource depth n i.val).value (programWidthAtDepth depth) bits vals = x i
    rw [evaluatorSource, ite_eq_left i.isLt]
    change bits (programWidthAtDepth depth + i.val) = x i
    rw [← hCode]
    exact numberedInputs_data code x i
  have hTable : SiteTableEquations n (2 ^ depth) norm sites targets :=
    evaluator_site_tables hInTables htSize hEq
  have hOwned : DemandEquations norm sites targets := hTrack.1
  refine ⟨E, w, hE, hProg, ?_⟩
  funext j
  have hInput := numberedInputs_of_append hCode x
  change (fun i : Fin (programWidthAtDepth depth + n) => bits i.val) = bitsAppend w x at hInput
  rw [← hInput, hEval j]
  exact normalizeCircuit_correct_outputs C hSize hPorts hNorm x hInp hTable hOwned j

theorem paddedUniversal_correct_of_benes (hSwitch : RouterSwitchLaw) (hStrip : RouteStrippingLaw)
    {S n o : ℕ} (positive : 0 < S) (hPorts : n + o ≤ S) :
    (paddedUniversal S n o positive).correct := by
  intro C x
  have hCap : S ≤ 2 ^ bridgeDepth S := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (16 * S)
    unfold bridgeDepth
    omega
  obtain ⟨E, w, hE, hw, hEval⟩ := evaluatorAtDepth_compiled hSwitch hStrip C.val
    (C.property.trans hCap) (hPorts.trans hCap) x
  let U := def_univ_construction S n o
  change evalCircuit (U.paddedEvaluator positive) (bitsAppend (U.paddedProgram C) x) = _
  rw [BridgeUniversal.eval_paddedEvaluator]
  have hUE : U.evaluator = E := by
    change (evaluatorAtDepth (bridgeDepth S) n o).getD _ = _
    rw [hE]
    rfl
  have hUw : U.compile C = w := by
    change (programAtDepth (bridgeDepth S) C.val).getD _ = _
    rw [hw]
    rfl
  rw [hUE, hUw]
  exact hEval

end Obfuscation.Universal

end
