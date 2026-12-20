module

public import Obfuscation.Statements.thm_univ
public import Obfuscation.Lib.Univ.BenesAgreement
public import Obfuscation.Lib.Univ.Correctness
import Obfuscation.Lib.Univ.Assembly
import Obfuscation.Lib.Univ.BenesInternals
import Obfuscation.Lib.Univ.EvaluatorPrint
import Obfuscation.Lib.Univ.ProgramCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
This file proves correctness and circuit size bounds for the named evaluator,
and circuit and machine bounds for its program compiler. This proof checks the Beneš network [Beneš 1964] and [Waksman 1968] through
cslib-frontier and verifies the project's forward-routing and padding adaptations.

Outside Lean: CslibFrontier.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2
(`eval_universalBenesCircuit`, `benesSwitchCount_succ`),
CslibFrontier.Computability.Circuit.Encoding.Basic (`Circuit.code_of_ofCode_eq_some`,
`Circuit.length_code_fst`), and Mathlib.Data.Nat.Log (`Nat.le_pow_clog`, `Nat.clog_le_iff_le_pow`).
-/

@[expose] public section

namespace Obfuscation

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds
open Universal

private def gateBudget (blocks : List Block) : ℕ := (blocks.map blockGateBudget).sum

private theorem gateBudget_append (first second : List Block) :
    gateBudget (first ++ second) = gateBudget first + gateBudget second := by
  simp [gateBudget, List.sum_append]

private theorem emitFold_gates_size (blocks : List Block) {initial final : Assembly}
    (h : blocks.foldlM Block.emit initial = some final) :
    final.gates.size ≤ initial.gates.size + gateBudget blocks := by
  induction blocks generalizing initial with
  | nil =>
    simp at h
    subst final
    simp [gateBudget]
  | cons block rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨next, hBlock, hRest⟩ := Option.bind_eq_some_iff.mp h
    have h₁ := emitBlock_gates_size block hBlock
    have h₂ := ih hRest
    change _ ≤ initial.gates.size + (blockGateBudget block + gateBudget rest)
    omega

private theorem gateBudget_partition (ready : Block → Bool) (blocks : List Block) :
    gateBudget (blocks.partition ready).1 + gateBudget (blocks.partition ready).2 =
      gateBudget blocks := by
  simp only [List.partition_eq_filter_filter]
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    cases h : ready block <;> simp [gateBudget, h] at ih ⊢ <;> omega

private theorem emitBlocks_gates_size (fuel : ℕ) (blocks : List Block) {initial final : Assembly}
    (h : emitBlocks fuel blocks initial = some final) :
    final.gates.size ≤ initial.gates.size + gateBudget blocks := by
  induction fuel generalizing blocks initial with
  | zero =>
    cases blocks <;> simp [emitBlocks, gateBudget] at h ⊢
    rw [h]
  | succ fuel ih =>
    cases blocks with
    | nil =>
      simp [emitBlocks, gateBudget] at h ⊢
      rw [h]
    | cons block rest =>
      let blocks := block :: rest
      let parts := blocks.partition (Block.ready initial)
      change (if parts.1.isEmpty then none else
        (parts.1.foldlM Block.emit initial).bind (emitBlocks fuel parts.2)) = some final at h
      split at h
      · contradiction
      · obtain ⟨next, hReady, hWaiting⟩ := Option.bind_eq_some_iff.mp h
        have h₁ := emitFold_gates_size parts.1 hReady
        have h₂ := ih parts.2 hWaiting
        have h₃ : gateBudget parts.1 + gateBudget parts.2 = gateBudget blocks :=
          gateBudget_partition _ _
        change _ ≤ initial.gates.size + gateBudget blocks
        omega

private theorem routerBlocks_gateBudget (depth switches bypasses : ℕ) (allowBypass : Bool)
    (source : ℕ → Signal) :
    gateBudget (routerBlocks (depth + 1) switches bypasses allowBypass source) =
      (52 * depth + if allowBypass then 4 else 0) * 2 ^ depth := by
  induction depth generalizing switches bypasses allowBypass source with
  | zero => cases allowBypass <;> rfl
  | succ depth ih =>
    rw [routerBlocks]
    simp only [gateBudget_append, ih]
    cases allowBypass <;>
      simp [gateBudget, blockGateBudget, List.map_map, Function.comp_def, List.map_const', pow_succ] <;>
      ring

private theorem evaluatorAtDepth_size {d n o : ℕ} {C : def_circuit (programWidthAtDepth d + n) o}
    (h : evaluatorAtDepth d n o = some C) : C.size ≤ (52 * d + 12) * 2 ^ d + 1 := by
  dsimp only [evaluatorAtDepth] at h
  split at h
  · contradiction
  · obtain ⟨final, hEmit, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨outputs, _, hCode⟩ := Option.bind_eq_some_iff.mp h
    have hSize := emitBlocks_gates_size _ _ hEmit
    have hCodeLength := congrArg (fun code : List (Boolean.Op × List ℕ) × List ℕ => code.1.length)
      (Circuit.code_of_ofCode_eq_some hCode)
    have hLength : C.size = final.gates.size :=
      (Circuit.length_code_fst C).symm.trans (hCodeLength.trans Array.length_toList)
    have hTables : (2 ^ d - n) * 12 ≤ 2 ^ d * 12 :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [gateBudget_append, routerBlocks_gateBudget] at hSize
    simp [Assembly.start, gateBudget, blockGateBudget, List.map_map, Function.comp_def,
      List.map_const'] at hSize
    rw [hLength]
    calc
      _ ≤ 1 + 52 * d * 2 ^ d + (2 ^ d - n) * 12 := by omega
      _ ≤ (52 * d + 12) * 2 ^ d + 1 := by nlinarith only [hTables]

private theorem rawEvaluator_size (S n o : ℕ) :
    (def_univ_construction S n o).evaluator.size ≤
      (52 * bridgeDepth S + 12) * bridgeSiteCount S + 1 := by
  change ((evaluatorAtDepth (bridgeDepth S) n o).getD (zeroCircuit _ _)).size ≤ _
  cases h : evaluatorAtDepth (bridgeDepth S) n o with
  | none =>
    change 1 ≤ _
    omega
  | some C =>
    exact evaluatorAtDepth_size h

private theorem rawProgramWidth_eq (S : ℕ) :
    bridgeProgramWidth S = (3 * bridgeDepth S + 6) * bridgeSiteCount S := by
  have bypasses (d : ℕ) : bypassWidth (d + 1) = (d + 1) * 2 ^ d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [bypassWidth, ih, pow_succ]; ring
  unfold bridgeProgramWidth programWidthAtDepth routerControlWidth bridgeSiteCount
  rw [benesSwitchCount_succ, bypasses]
  ring

private theorem bridgeSizeBound_le_paddedProgramWidth {S : ℕ} (positive : 0 < S) :
    bridgeSizeBound S ≤ bridgePaddedProgramWidth S := by
  let L := Nat.clog 2 (S + 2)
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hdepth : 1 ≤ bridgeDepth S := Nat.clog_pos (by decide) (by omega)
  have hsites : bridgeSiteCount S ≤ 32 * S := by
    have smaller : 2 ^ (bridgeDepth S - 1) < 16 * S :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    unfold bridgeSiteCount
    rw [← Nat.sub_add_cancel hdepth, pow_succ]
    omega
  have hd : bridgeDepth S ≤ 4 + L := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [pow_add]
    have cap : S + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
    change 16 * S ≤ 16 * 2 ^ L
    omega
  calc
    bridgeSizeBound S = 256 * ((4 * bridgeDepth S + 3) * bridgeSiteCount S) := by
      unfold bridgeSizeBound
      ring
    _ ≤ 256 * ((4 * (4 + L) + 3) * (32 * S)) :=
      Nat.mul_le_mul_left 256 (Nat.mul_le_mul (by omega) hsites)
    _ = (32768 * L + 155648) * S := by ring
    _ ≤ (2 ^ 20 * L) * S := Nat.mul_le_mul_right S (by omega)
    _ = bridgePaddedProgramWidth S := by unfold bridgePaddedProgramWidth L; ring

/-- Both evaluator size clauses of `thm_univ`, including unused program ports. -/
theorem universalEvaluatorSizeBounds (S n o : ℕ) (positive : 0 < S) (ports : n + o ≤ S) :
    circuitSize (def_univ_construction S n o).evaluator ≤ bridgeSizeBound S ∧
      circuitSize (paddedUniversal S n o positive).evaluator ≤ 2 * bridgePaddedProgramWidth S := by
  let d := bridgeDepth S
  let u := bridgeSiteCount S
  let gates := (52 * d + 12) * u + 1
  let width := bridgeProgramWidth S
  have hGate : (def_univ_construction S n o).evaluator.size ≤ gates := rawEvaluator_size S n o
  have hu : 16 * S ≤ u := Nat.le_pow_clog (by decide) _
  have hi : n + 2 * o + 3 ≤ u := by omega
  have budget : width + n + 2 * o + 3 * gates ≤ bridgeSizeBound S := by
    change bridgeProgramWidth S + n + 2 * o + 3 * gates ≤ 256 * (4 * u * d + 3 * u)
    rw [rawProgramWidth_eq]
    change (3 * d + 6) * u + n + 2 * o + 3 * gates ≤ 256 * (4 * u * d + 3 * u)
    calc
      _ ≤ (159 * d + 43) * u := by unfold gates; nlinarith only [hi]
      _ ≤ (1024 * d + 768) * u := Nat.mul_le_mul_right u (by omega)
      _ = _ := by ring
  constructor
  · exact (circuitSize_le_of_gateCount _ hGate).trans budget
  · have hPaddedGate : (paddedUniversal S n o positive).evaluator.size ≤ gates := hGate
    have hBound := bridgeSizeBound_le_paddedProgramWidth positive
    refine (circuitSize_le_of_gateCount _ hPaddedGate).trans ?_
    omega

/-- The switch semantics and routing equations of the library imply every clause of `thm_univ`. -/
theorem thm_univ_of_benes (hSwitch : RouterSwitchLaw)
    (hBase : ∀ π : Equiv.Perm (Fin (2 ^ 1)),
      (Array.ofFn (benesRoute 1 π)).toList = [decide ((permTable π).1.getD 0 0 ≠ 0)])
    (hOuter : BenesOuterSwitchLaw) (hColor : SumRouteColorLaw) : Statements.thm_univ := by
  obtain ⟨hBits, hStrip⟩ := routeLaws_of_coloring hBase hOuter hColor
  refine ⟨?_, universalEvaluatorUniform, universalProgramUniform_of_benes hBits hStrip⟩
  intro S n o positive ports
  obtain ⟨hRaw, hPadded⟩ := universalEvaluatorSizeBounds S n o positive ports
  exact ⟨paddedUniversal_correct_of_benes hSwitch hStrip positive ports, hRaw, hPadded,
    universalProgramCircuitBound_of_benes hBits hStrip positive⟩

private theorem switchEquation : RouterSwitchLaw := by
  intro low high c side
  let x : Fin (2 ^ 1) → Bool := ![low, high]
  let cfg : Fin (benesSwitchCount 1) → Bool := fun _ => c
  have hInput : (![low, high, c] : Fin 3 → Bool) = Fin.append x cfg := by
    funext i
    fin_cases i <;> rfl
  rw [hInput]
  calc
    _ = (universalBenesCircuit 1).eval fullInterpretation (Fin.append x cfg) (laneArm side) :=
      congrFun (eval_convertB2 (universalBenesCircuit 1) (Fin.append x cfg)) _
    _ = x (benesNetwork 1 cfg (laneArm side)) :=
      eval_universalBenesCircuit 1 x cfg (laneArm side)
    _ = _ := by
      change x (benesNetwork 1 (fun _ => c) ⟨side.toNat, _⟩) = _
      rw [benesNetwork_one_apply]
      split <;> rfl

private theorem routeBase (π : Equiv.Perm (Fin (2 ^ 1))) :
    (Array.ofFn (benesRoute 1 π)).toList = [decide ((permTable π).1.getD 0 0 ≠ 0)] := by
  rw [show benesRoute 1 π = (fun _ => decide (π 0 ≠ 0)) from funext (benesRoute_one_apply π)]
  rfl

private theorem outerSwitches : BenesOuterSwitchLaw := by
  constructor
  · intro k π j
    rw [routeInputSwitches]
    change (Vector.ofFn _)[j.val] = _
    rw [Vector.getElem_ofFn]
    exact benesRoute_input_apply k π j
  · intro k π j
    rw [routeOutputSwitches]
    change (Vector.ofFn _)[j.val] = _
    rw [Vector.getElem_ofFn]
    exact benesRoute_output_apply k π j

private theorem coloring : SumRouteColorLaw := by
  intro m hm π u
  exact ⟨benesStepColor_swap hm π u, benesStepColor_conj_swap hm π u⟩

theorem thm_univ : Statements.thm_univ :=
  thm_univ_of_benes switchEquation routeBase outerSwitches coloring

end Obfuscation

end
