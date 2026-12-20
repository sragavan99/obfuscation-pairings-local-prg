module

public import Obfuscation.Lib.SPRG.GeneratorExpansion
public import Obfuscation.Lib.CompilerPuncturePath
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits

/-!
Outside Lean: `Cslib.Computability.Circuit.Basic` (`Circuit.eval_wiring`, `Circuit.eval_mapInputs`),
`Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`, `Circuit.eval_append`), and
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.blocksEquiv_symm_apply`).
This file checks the cost of processing a path hop in `rem:prg-from-hypothesis`.
The processor uses the input wiring throughout the remaining path.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Compiler Cslib.BitString Cslib.Circuits

/-- Run the remainder of the puncture path under a single wiring shared by every level. -/
def sharedPath {k i : ℕ} (G : def_gen k) (W : def_bits G.wiringWidth) (hole : def_bits i)
    (start : ℕ) (state : PunctureState k i) : PunctureState k i :=
  puncturePath G hole (fun _ => W) start state

/-- Serialize the already selected wiring and punctured key, then process the leaf seed. -/
def pathOutput {k w i R : ℕ} (hole : def_bits i) (tail : def_circuit (w + k) R)
    (W : def_bits w) (state : PunctureState k i) : def_bits ((w + (i + i * k)) + R) :=
  bitsAppend (bitsAppend W (bitsAppend hole (blocksEquiv.symm state.2)))
    (evalCircuit tail (bitsAppend W state.1))

private abbrev stateWidth (k i : ℕ) := k + i * k

private def packPathState {k i : ℕ} (state : PunctureState k i) : def_bits (stateWidth k i) :=
  bitsAppend state.1 (blocksEquiv.symm state.2)

private def childWire {k : ℕ} (b : Bool) (j : Fin k) : Fin (2 * k) :=
  finProdFinEquiv (finTwoEquiv.symm b, j)

private theorem child_apply_wire {k : ℕ} (word : def_bits (2 * k)) (b : Bool) (j : Fin k) :
    child word b j = word (childWire b j) := rfl

private def routePathWires {k i : ℕ} (hole : def_bits i) (j : Fin i) :
    Fin (stateWidth k i) → Fin (stateWidth k i + 2 * k) :=
  Fin.addCases
    (fun bit => Fin.natAdd (stateWidth k i) (childWire (hole j) bit))
    (fun bit =>
      let (depth, idx) := finProdFinEquiv.symm bit
      if depth = j then Fin.natAdd (stateWidth k i) (childWire (!(hole j)) idx)
      else Fin.castAdd (2 * k) (Fin.natAdd k bit))

/-- The route is the packed-state wiring of `CompilerPunctureCircuits`. -/
private theorem eval_routePathWires {k i : ℕ} (hole : def_bits i) (j : Fin i)
    (state : PunctureState k i) (both : def_bits (2 * k)) :
    evalCircuit (Circuit.wiring Boolean.signature (routePathWires hole j))
        (bitsAppend (packPathState state) both) =
      packPathState (punctureRoute hole j state.2 both) := by
  funext p
  induction p using Fin.addCases with
  | left p => simp [routePathWires, packPathState, punctureRoute, child_apply_wire]
  | right p =>
    simp only [Circuit.eval_wiring, Function.comp_apply, routePathWires, Fin.addCases_right,
      packPathState, bitsAppend, Fin.append_right, blocksEquiv_symm_apply, punctureRoute]
    rcases h : finProdFinEquiv.symm p with ⟨depth, idx⟩
    by_cases eq : depth = j
    · simp [eq, child_apply_wire]
    · simp [h, eq, blocksEquiv_symm_apply]

private def sharedPathStepCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i) :
    def_circuit (G.wiringWidth + stateWidth k i) (G.wiringWidth + stateWidth k i) :=
  let state : def_circuit (G.wiringWidth + stateWidth k i) (stateWidth k i) :=
    Circuit.wiring Boolean.signature (Fin.natAdd G.wiringWidth)
  let children := mapPayload (Fin.castAdd (i * k)) G.step
  let route := Circuit.wiring Boolean.signature (routePathWires (k := k) hole j)
  (keepWiring (route.mapInputs (Fin.natAdd G.wiringWidth))).comp (keepWiring (state.append children))

private theorem eval_sharedPathStepCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (W : def_bits G.wiringWidth) (state : PunctureState k i) :
    evalCircuit (sharedPathStepCircuit G hole j) (bitsAppend W (packPathState state)) =
      bitsAppend W (packPathState (punctureRoute hole j state.2
        (evalCircuit G.step (bitsAppend W state.1)))) := by
  simp only [sharedPathStepCircuit, eval_comp, eval_keepWiring, eval_append, eval_mapPayload,
    Circuit.eval_wiring, eval_mapInputs, Function.comp_def, bitsAppend, Fin.append_right]
  have hp : (fun p => packPathState state (Fin.castAdd (i * k) p)) = state.1 :=
    funext fun p => Fin.append_left _ _ p
  rw [hp]
  exact congrArg (bitsAppend W) (eval_routePathWires hole j state _)

private theorem cost_sharedPathStepCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i) :
    circuitGateCost (sharedPathStepCircuit G hole j) = circuitGateCost G.step := by
  simp [sharedPathStepCircuit]

private def sharedPathSuffixCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i) (start : ℕ) :
    def_circuit (G.wiringWidth + stateWidth k i) (G.wiringWidth + stateWidth k i) :=
  foldPathSuffix (fun C j => (sharedPathStepCircuit G hole j).comp C) start (Circuit.id Boolean.signature _)

private theorem eval_sharedPathSuffixCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (start : ℕ) (W : def_bits G.wiringWidth) (state : PunctureState k i) :
    evalCircuit (sharedPathSuffixCircuit G hole start) (bitsAppend W (packPathState state)) =
      bitsAppend W (packPathState (sharedPath G W hole start state)) := by
  unfold sharedPathSuffixCircuit sharedPath puncturePath
  apply foldPathSuffix_congr (R := fun C s =>
    evalCircuit C (bitsAppend W (packPathState state)) = bitsAppend W (packPathState s))
  · exact eval_id _
  · intro j _ C s hs
    rw [eval_comp, hs, eval_sharedPathStepCircuit, eval_fixedStep]

private theorem cost_sharedPathSuffixCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i) (start : ℕ) :
    circuitGateCost (sharedPathSuffixCircuit G hole start) ≤ i * circuitGateCost G.step := by
  suffices aux : ∀ count first (C : def_circuit (G.wiringWidth + stateWidth k i) (G.wiringWidth + stateWidth k i)),
      circuitGateCost (foldPathSteps (fun D j => (sharedPathStepCircuit G hole j).comp D) count first C) ≤
        circuitGateCost C + count * circuitGateCost G.step by
    have h : circuitGateCost (sharedPathSuffixCircuit G hole start) ≤ (i - start) * circuitGateCost G.step := by
      simpa [sharedPathSuffixCircuit, foldPathSuffix, Circuit.id] using
        aux (i - start) start (Circuit.id Boolean.signature _)
    exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le i start))
  intro count
  induction count with
  | zero => simp [foldPathSteps]
  | succ n ih =>
    intro first C
    by_cases hs : first < i
    · rw [foldPathSteps, dite_eq_left hs]
      refine (ih _ _).trans ?_
      rw [circuitGateCost_comp, cost_sharedPathStepCircuit, Nat.succ_mul n (circuitGateCost G.step)]
      omega
    · rw [foldPathSteps, dite_eq_right hs]
      exact Nat.le_add_right _ _

private def sharedPathStartCircuit {k w i : ℕ} (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) : def_circuit (w + 2 * k) (w + stateWidth k i) :=
  let oldState : def_circuit (w + 2 * k) (stateWidth k i) := literal (packPathState (fun _ => false, siblings))
  let children : def_circuit (w + 2 * k) (2 * k) := Circuit.wiring Boolean.signature (Fin.natAdd w)
  let route := Circuit.wiring Boolean.signature (routePathWires (k := k) hole j)
  (keepWiring (route.mapInputs (Fin.natAdd w))).comp (keepWiring (oldState.append children))

private theorem eval_sharedPathStartCircuit {k w i : ℕ} (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) (W : def_bits w) (both : def_bits (2 * k)) :
    evalCircuit (sharedPathStartCircuit hole j siblings) (bitsAppend W both) =
      bitsAppend W (packPathState (punctureRoute hole j siblings both)) := by
  simp only [sharedPathStartCircuit, eval_comp, eval_keepWiring, eval_append, eval_literal,
    Circuit.eval_wiring, eval_mapInputs, Function.comp_def, bitsAppend, Fin.append_right]
  exact congrArg (bitsAppend W) (eval_routePathWires hole j (fun _ => false, siblings) both)

private theorem cost_sharedPathStartCircuit {k w i : ℕ} (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) :
    circuitGateCost (sharedPathStartCircuit (w := w) hole j siblings) = k + i * k := by
  simp [sharedPathStartCircuit]

private def finishPathCircuit {k w i R : ℕ} (hole : def_bits i) (tail : def_circuit (w + k) R) :
    def_circuit (w + stateWidth k i) ((w + (i + i * k)) + R) :=
  let wire : def_circuit (w + stateWidth k i) w := Circuit.wiring Boolean.signature (Fin.castAdd _)
  let siblings : def_circuit (w + stateWidth k i) (i * k) :=
    Circuit.wiring Boolean.signature fun p => Fin.natAdd w (Fin.natAdd k p)
  (wire.append ((literal hole).append siblings)).append (mapPayload (Fin.castAdd (i * k)) tail)

private theorem eval_finishPathCircuit {k w i R : ℕ} (hole : def_bits i) (tail : def_circuit (w + k) R)
    (W : def_bits w) (state : PunctureState k i) :
    evalCircuit (finishPathCircuit hole tail) (bitsAppend W (packPathState state)) =
      pathOutput hole tail W state := by
  simp only [finishPathCircuit, pathOutput, eval_append, eval_literal, eval_mapPayload,
    Circuit.eval_wiring, Function.comp_def, packPathState, bitsAppend, Fin.append_left, Fin.append_right]

private theorem cost_finishPathCircuit {k w i R : ℕ} (hole : def_bits i) (tail : def_circuit (w + k) R) :
    circuitGateCost (finishPathCircuit hole tail) = i + circuitGateCost tail := by
  simp [finishPathCircuit]

def sharedPathCharge {k : ℕ} (G : def_gen k) (i R tailCost : ℕ) : ℕ :=
  G.wiringWidth + 2 * k + 2 * ((G.wiringWidth + (i + i * k)) + R) +
    (k + i * k) + i * circuitGateCost G.step + i + tailCost

/-- A path hop accepts a challenged pair of children, recomputes the rest under the supplied
wiring, and appends the output computed by the tail circuit. -/
theorem exists_sharedPathHopCircuit {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) (tail : def_circuit (G.wiringWidth + k) R) :
    ∃ P : def_circuit (G.wiringWidth + 2 * k) ((G.wiringWidth + (i + i * k)) + R),
      (∀ W both, evalCircuit P (bitsAppend W both) = pathOutput hole tail W
        (sharedPath G W hole (j.val + 1) (punctureRoute hole j siblings both))) ∧
      circuitSize P ≤ sharedPathCharge G i R (circuitGateCost tail) := by
  let P := (finishPathCircuit hole tail).comp
    ((sharedPathSuffixCircuit G hole (j.val + 1)).comp (sharedPathStartCircuit hole j siblings))
  refine ⟨P, ?_, ?_⟩
  · intro W both
    simp only [P, eval_comp, eval_sharedPathStartCircuit, eval_sharedPathSuffixCircuit, eval_finishPathCircuit]
  · have h := cost_sharedPathSuffixCircuit G hole (j.val + 1)
    simp only [P, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp, cost_sharedPathStartCircuit,
      cost_finishPathCircuit, sharedPathCharge]
    omega

end Obfuscation.Theorem

end
