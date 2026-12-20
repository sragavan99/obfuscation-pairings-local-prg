module

public import Obfuscation.Defs.Theorem.Regimes
public import Obfuscation.Lib.CompilerTapeEvaluation
public import Obfuscation.Proofs.lem_two_stage

/-!
Outside Lean: `Cslib.Computability.Circuit.Composition` and the circuit evaluation
lemmas `Circuit.eval_comp`, `Circuit.eval_append`, `Circuit.eval_comapOutputs`;
Mathlib `PMF.bind_map` and `PMF.map_comp`;
`CslibFrontier.Foundations.Data.BitString.Block` and the bit-string padding convention.

The frozen two-stage lemma supplies the averaging and hardwires the auxiliary
state. For each selected shape we first hardwire its header and pad its encoded
challenge, charging the constants to the input ports they replace.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib.Circuits
open scoped NNReal

private theorem resizeCost_le_padding (m cap : ℕ) :
    circuitGateCost (Compiler.resizeCircuit m cap) ≤ cap - m := by
  unfold Compiler.resizeCircuit
  split
  · simp [Compiler.inputs]
  · have hcost : circuitGateCost (Compiler.literal (n := m) (fun _ : Fin 1 => false)) = 1 := by
      simp [Compiler.literal]
    simp [Circuit.id, hcost]
    omega

private theorem eval_resizeCircuit (m cap : ℕ) (word : def_bits m) :
    evalCircuit (Compiler.resizeCircuit m cap) word = Cslib.BitString.ofList cap (List.ofFn word) := by
  funext j
  unfold Compiler.resizeCircuit
  split
  · unfold Compiler.inputs
    simp [Cslib.BitString.ofList, List.getD_eq_getElem?_getD, show j.val < m by omega,
      evalCircuit]
  · simp only [evalCircuit, Circuit.eval_comapOutputs, Circuit.eval_append]
    change bitsAppend word (evalCircuit (Compiler.literal (n := m) (fun _ : Fin 1 => false)) word)
        (if h : j.val < m then ⟨j.val, by omega⟩ else Fin.last m) = _
    rw [Compiler.eval_literal]
    simp only [Cslib.BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split
    · rename_i hj
      simp [bitsAppend, Fin.append, Fin.addCases, hj]
    · change Fin.append word (fun _ : Fin 1 => false) (Fin.natAdd m 0) = false
      exact Fin.append_right _ _ _

private theorem indist_map_header {m cap h t : ℕ} {eps : ℝ≥0} {X Y : BitLaw m}
    (fits : m ≤ cap) (header : def_bits h) (secure : def_indist t eps X Y) :
    let attach := fun word => bitsAppend header (Cslib.BitString.ofList cap (List.ofFn word))
    def_indist t eps (X.map attach) (Y.map attach) := by
  dsimp only
  intro D hD
  let input : def_circuit m (h + cap) :=
    (Compiler.literal header).append (Compiler.resizeCircuit m cap)
  have hLiteral : circuitGateCost (Compiler.literal (n := m) header) = h := by
    simp [Compiler.literal]
  have hcost := resizeCost_le_padding m cap
  have hTest : def_test t (D.comp input) := by
    unfold def_test at hD ⊢
    simp only [input, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp,
      circuitGateCost_append, hLiteral] at hD ⊢
    omega
  have hEval (word : def_bits m) :
      evalCircuit input word = bitsAppend header (Cslib.BitString.ofList cap (List.ofFn word)) := by
    simp only [input, evalCircuit, Circuit.eval_append]
    rw [show (Compiler.literal header).eval Boolean.interpretation word = header
      from Compiler.eval_literal _ _, ← evalCircuit, eval_resizeCircuit]
  have hGame (Z : BitLaw m) :
      testGame D (Z.map fun w => bitsAppend header (Cslib.BitString.ofList cap (List.ofFn w))) =
        testGame (D.comp input) Z := by
    simp only [testGame, PMF.map_comp, Function.comp_def, Circuit.eval_comp]
    congr 1
    funext word
    exact congrArg (fun x => evalCircuit D x 0) (hEval word).symm
  simpa only [def_adv, hGame] using secure (D.comp input) hTest

/-- Apply the fixed-pair bound at each selected shape and average over the first
stage. The cap measures the entire second-stage input, including state. -/
theorem ioSecurityAt_of_fixedPair {O : IOFamily} {lambda t : ℕ} {eps : ℝ≥0}
    (fixed : ∀ s n o, 0 < o → IOSecure (O lambda s n o) t eps) :
    IOSecurityAt O lambda t eps := by
  refine ⟨fixed, fun A hA => ?_⟩
  let stage := (uniformBits A.first.coins).map fun tape => (tape, (A.select tape).state)
  let view := fun (tape : def_bits A.first.coins) b =>
    let out := A.select tape
    (IOView (O lambda out.s out.n out.o) (out.pair.select b)).map fun word =>
      bitsAppend out.header (Cslib.BitString.ofList A.challengeCap (List.ofFn word))
  have hView (b : Bool) : twoStageView stage view b = A.view b := by
    simp only [twoStageView, stage, PMF.bind_map, fixedStageView, view,
      IOAdversary.view, PMF.map_comp, Function.comp_def]
  have hFixed (tape : def_bits A.first.coins) : def_indist t eps (view tape false) (view tape true) := by
    let out := A.select tape
    have hPair := fixed out.s out.n out.o out.outputPositive out.pair
    exact indist_map_header (A.challengeFits tape) out.header hPair
  rw [← hView false, ← hView true]
  exact (Obfuscation.lem_two_stage stage view A.second hA).2 eps hFixed

/-- A size bound also holds for any smaller test cap. -/
theorem IOSecurityAt.mono {O : IOFamily} {lambda t t' : ℕ} {eps : ℝ≥0}
    (secure : IOSecurityAt O lambda t eps) (hle : t' ≤ t) : IOSecurityAt O lambda t' eps :=
  ⟨fun s n o ho pair D hD => secure.1 s n o ho pair D (hD.trans hle),
    fun A hA => secure.2 A (hA.trans hle)⟩

end Obfuscation.Theorem

end
