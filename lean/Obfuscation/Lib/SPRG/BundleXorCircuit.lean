module

public import Obfuscation.Lib.SPRG.GeneratorXorLaw
public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import Mathlib.Data.Fin.Tuple.Take
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Obfuscation.Lib.CompilerProof.UniformCircuitBuilders
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Balanced` (`Circuit.eval_balanced`,
`Circuit.size_balanced_le`), `CslibFrontier.Foundations.Data.List.BalancedFold`
(`List.balancedFold_eq_foldr`), and `CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.computableInPolyTime_code_balanced`, `Circuit.computableInPolyTime_ofFn_unary`,
`Circuit.computableInPolyTime_compCode`, `Circuit.computableInPolyTime_appendCode`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat`
(`ComputableInPolyTime.unary_mul'`, `unary_add'`, `unary_to_binary`), its `BitString`
module (`ComputableInPolyTime.bitsReplicate`), and Mathlib's tuple and list laws
(`Fin.append_left`, `Fin.append_right`, `List.sum_ofFn`, `List.sum_eq_foldr`).
This file checks the circuit that XORs the component generator outputs in
`rem:prg-from-hypothesis`.
-/

public section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

private def componentInput {h w q k : ℕ} (used : h * q ≤ k) (v : Fin h) :
    def_circuit (h * w + k) (w + q) :=
  (Compiler.inputs (v.val * w) (by
    have hW := Nat.mul_le_mul_right w v.isLt
    rw [Nat.succ_mul] at hW
    omega)).append
    (Compiler.inputs (h * w + v.val * q) (by
      have hQ := Nat.mul_le_mul_right q v.isLt
      rw [Nat.succ_mul] at hQ
      omega))

private theorem eval_componentInput {h w q k : ℕ} (used : h * q ≤ k) (v : Fin h)
    (wiring : def_bits (h * w)) (seed : def_bits k) :
    evalCircuit (componentInput used v) (bitsAppend wiring seed) =
      bitsAppend (BitString.block wiring v) (BitString.block (Fin.take (h * q) used seed) v) := by
  simp only [componentInput, Compiler.eval_append]
  congr 1
  · funext j
    change bitsAppend wiring seed ⟨v.val * w + j.val, _⟩ = wiring (finProdFinEquiv (v, j))
    rw [← Fin.append_left wiring seed (finProdFinEquiv (v, j))]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  · funext j
    change bitsAppend wiring seed ⟨h * w + v.val * q + j.val, _⟩ = seed (Fin.castLE used (finProdFinEquiv (v, j)))
    rw [← Fin.append_right wiring seed (Fin.castLE used (finProdFinEquiv (v, j)))]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]
    ring

/-- Evaluate `run` on each component's wiring and tape, then XOR its outputs.
The seed may contain a suffix beyond its `h` complete `q`-bit tapes. -/
def bundleXorStep {h w q length k : ℕ} (used : h * q ≤ k)
    (run : def_circuit (w + q) length) : def_circuit (h * w + k) length :=
  Circuit.balanced (Compiler.xorCircuit length) (Compiler.literal (fun _ => false))
    (List.ofFn fun v : Fin h => run.comp (componentInput used v))

/-- The circuit uses only the complete tapes and combines the component outputs pointwise. -/
theorem eval_bundleXorStep {h w q length k : ℕ} (used : h * q ≤ k)
    (run : def_circuit (w + q) length) (wiring : def_bits (h * w)) (seed : def_bits k) :
    evalCircuit (bundleXorStep used run) (bitsAppend wiring seed) =
      ∑ v : Fin h, evalCircuit run
        (bitsAppend (BitString.block wiring v) (BitString.block (Fin.take (h * q) used seed) v)) := by
  let x := bitsAppend wiring seed
  let leaves := List.ofFn fun v : Fin h => run.comp (componentInput (w := w) used v)
  change (Circuit.balanced (Compiler.xorCircuit length) (Compiler.literal (fun _ => false)) leaves).eval
    Boolean.interpretation x = _
  rw [Circuit.eval_balanced]
  have hOp : (fun u v : def_bits length => evalCircuit (Compiler.xorCircuit length) (bitsAppend u v)) =
      (· + ·) := by
    funext u v j
    exact congrFun (Compiler.eval_xorCircuit_append u v) j
  have hUnit : evalCircuit (Compiler.literal (n := h * w + k) (o := length) (fun _ => false)) x = 0 :=
    Compiler.eval_literal _ _
  change leaves.balancedFold (fun u v : def_bits length => evalCircuit (Compiler.xorCircuit length)
    (bitsAppend u v)) (evalCircuit (Compiler.literal (fun _ => false)) x) (fun C => evalCircuit C x) = _
  dsimp only [leaves]
  rw [hOp, hUnit, List.balancedFold_eq_foldr, ← List.foldr_map, ← List.sum_eq_foldr]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Compiler.eval_comp,
    eval_componentInput, x]

/-- Replacing each component by its tape evaluation gives the XOR prefix `xorPrefix`. -/
theorem eval_bundleXorStep_xorPrefix {m out h w q length k : ℕ} (B : AtLength m out)
    (hq : B.seedSampler.coins ≤ q) (hL : length ≤ out) (used : h * q ≤ k)
    (run : def_circuit (w + q) length) (fields : Fin h → def_bits w)
    (indices : Fin h → def_bits B.indexWidth) (seed : def_bits k)
    (hRun : ∀ v tape, evalCircuit run (bitsAppend (fields v) tape) =
      Trees.takePrefix hL (B.tapeEval hq (indices v) tape)) :
    evalCircuit (bundleXorStep used run) (bitsAppend (BitString.blocksEquiv.symm fields) seed) =
      Theorem.xorPrefix B hq hL indices (Fin.take (h * q) used seed) := by
  rw [eval_bundleXorStep, Theorem.xorPrefix_eq_sum]
  simp only [BitString.block_blocksEquiv_symm, hRun]

private theorem size_componentInput {h w q k : ℕ} (used : h * q ≤ k) (v : Fin h) :
    (componentInput (w := w) used v).size = 0 := by
  simp [componentInput, Compiler.inputs, Circuit.size_append]

/-- The packed step has a polynomial circuit size bound in the gate count of a single component
and in the number and widths of the components. -/
theorem circuitSize_bundleXorStep_le {h w q length k : ℕ} (used : h * q ≤ k)
    (run : def_circuit (w + q) length) :
    circuitSize (bundleXorStep used run) ≤
      h * w + k + 2 * length + 3 * (length + h * (circuitSize run + 15 * length)) := by
  apply circuitSize_le_of_gateCount
  let unit : def_circuit (h * w + k) length := Compiler.literal (fun _ => false)
  let leaves := List.ofFn fun v : Fin h => run.comp (componentInput used v)
  have hUnit : unit.size ≤ length := by
    have h := Compiler.gateCost_literal (n := h * w + k) (fun _ : Fin length => false)
    unfold circuitGateCost at h
    dsimp only [unit]
    omega
  have hXor : (Compiler.xorCircuit length).size ≤ 15 * length := by
    have h := Compiler.gateCost_xorCircuit_le length
    unfold circuitGateCost at h
    omega
  have hRun : run.size ≤ circuitSize run := by
    unfold circuitSize
    omega
  have hLeaves : (leaves.map Circuit.size).sum = h * run.size := by
    simp [leaves, List.map_ofFn, Function.comp_def, Circuit.size_comp,
      size_componentInput]
  change (Circuit.balanced (Compiler.xorCircuit length) unit leaves).size ≤ _
  refine (Circuit.size_balanced_le _ _ _).trans ?_
  rw [hLeaves, show leaves.length = h from List.length_ofFn]
  rw [Nat.mul_add]
  simpa only [Nat.add_assoc] using Nat.add_le_add
    (Nat.add_le_add hUnit (Nat.mul_le_mul_left h hRun)) (Nat.mul_le_mul_left h hXor)

/-- Print the packed step by composing the component circuit with public wire selections
and applying the polynomial-time balanced-circuit code constructor. -/
theorem computable_bundleXorStep_code {α : Type} {enc : α ↪ List Bool}
    {h w q length k : α → ℕ} (used : ∀ a, h a * q a ≤ k a)
    (run : (a : α) → def_circuit (w a + q a) (length a))
    (hh : ComputableInPolyTime h enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hl : ComputableInPolyTime length enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hrun : ComputableInPolyTime (fun a => (run a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (bundleXorStep (used a) (run a)).code) enc Boolean.encCode := by
  have hWiring := unary_mul' hh hw
  have hInputs : ComputableInPolyTime (fun a => h a * w a + k a) enc encNat :=
    unary_to_binary.comp (unary_add' hWiring hk)
  let input := Circuit.encWithFinUnary enc h
  have hOuter := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have hIndex := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := input))
  have hLeft := Compiler.computable_wiresCode
    (unary_to_binary.comp (unary_mul' hIndex (hw.comp hOuter))) (hw.comp hOuter)
  have hRight := Compiler.computable_wiresCode
    (unary_to_binary.comp (unary_add' (hWiring.comp hOuter) (unary_mul' hIndex (hq.comp hOuter))))
    (hq.comp hOuter)
  have hComponent := Circuit.computableInPolyTime_compCode (hInputs.comp hOuter) (hrun.comp hOuter)
    (Circuit.computableInPolyTime_appendCode (hInputs.comp hOuter) hLeft hRight)
  have hLeafCode : ComputableInPolyTime
      (fun a => ((run a.1).comp (componentInput (used a.1) a.2)).code) input Boolean.encCode :=
    hComponent.of_enc_eq fun a => congrArg Boolean.encCode (by
      simp only [Circuit.code_comp, componentInput, Circuit.code_append, Compiler.inputs_code,
        Function.comp_apply])
  have hLeaves := Circuit.computableInPolyTime_ofFn_unary
    (f := fun a v => ((run a).comp (componentInput (used a) v)).code) hh hLeafCode
  have hZeros : ComputableInPolyTime (fun a => List.replicate (length a) false) enc encBits :=
    (bitsReplicate false).comp hl
  have hUnit : ComputableInPolyTime
      (fun a => (Compiler.literal (n := h a * w a + k a) (o := length a) (fun _ => false)).code)
      enc Boolean.encCode :=
    (Compiler.computable_literalCode hInputs hZeros).of_enc_eq fun a => by
      rw [Compiler.literal_code, List.ofFn_const]
  exact Circuit.computableInPolyTime_code_balanced hInputs
    ((Compiler.computable_xorCode.comp hl).of_enc_eq fun a => by
      rw [Compiler.xorCircuit_code]
      rfl) hUnit
    (by simpa only [List.map_ofFn, Function.comp_def] using hLeaves)

end Obfuscation.SPRG

end
