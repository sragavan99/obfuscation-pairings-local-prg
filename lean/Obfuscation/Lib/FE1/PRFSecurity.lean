module

public import Obfuscation.Defs.FE1.MainPrimitives
public import Obfuscation.Lib.SPRG.GeneratorStep
import Obfuscation.Proofs.lem_post
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Mathlib.Tactic.Ring

/-!
Checks the security link for the complete encoded key in lem:prf-from-prg.
Outside Lean: Cslib.Computability.Circuit.Basic (Circuit.eval_wiring),
CslibFrontier.Crypto.Primitives.PuncturablePRF (puncturedPoint_ggmPuncture),
Mathlib.Probability.ProbabilityMassFunction.Constructions (PMF.bind_map,
PMF.map_bind, PMF.map_comp), and Mathlib.Algebra.Polynomial.Eval.Defs
(Polynomial.induction_on' and the evaluation laws).
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Crypto Compiler Theorem SPRG
open scoped NNReal

private def attachFullKey (w k i R : ℕ) :
    def_circuit ((w + (i + i * k)) + R) (prfKeyWidth w k i + R) :=
  let oldKey := Fin.castAdd R (n := w + (i + i * k))
  let index := Circuit.wiring Boolean.signature (oldKey ∘ Fin.castAdd (i + i * k))
  let hole := Circuit.wiring Boolean.signature (oldKey ∘ Fin.natAdd w ∘ Fin.castAdd (i * k))
  let siblings := Circuit.wiring Boolean.signature (oldKey ∘ Fin.natAdd w ∘ Fin.natAdd i)
  let mode := literal (fun _ : Fin 1 => true)
  let root := literal (fun _ : Fin k => false)
  let value := Circuit.wiring Boolean.signature (Fin.natAdd (w + (i + i * k)))
  (index.append (mode.append (hole.append (root.append siblings)))).append value

private theorem eval_attachFullKey {w k i R : ℕ} (indices : def_bits w) (punc : PuncturedKey k i)
    (value : def_bits R) :
    evalCircuit (attachFullKey w k i R) (bitsAppend (bitsAppend indices (encodePuncturedKey punc)) value) =
      bitsAppend (encodePRFKey ⟨indices, true, punc.puncturedPoint, fun _ => false, punc.copath⟩) value := by
  unfold attachFullKey
  change evalCircuit (_ : def_circuit (w + (i + i * k) + R) (w + (1 + (i + (k + i * k))) + R)) _ = _
  simp only [Compiler.eval_append, eval_literal]
  simp only [evalCircuit, Circuit.eval_wiring, Function.comp_def, encodePRFKey, encodePuncturedKey,
    bitsAppend, Fin.append_left, Fin.append_right]
  rfl

private theorem map_attachFullKey {m out h k i R : ℕ} (D : AtLength m out)
    (sample : def_algo 0 (h * D.indexWidth))
    (step : def_circuit (h * D.indexWidth + k) (2 * k))
    (law : sample.law Fin.elim0 = (independentIndices D h).map BitString.blocksEquiv.symm)
    (hole : def_bits i) (real : Bool) :
    (sharedPuncturedView ⟨h * D.indexWidth, sample, step⟩ hole R real).map
      (evalCircuit (attachFullKey (h * D.indexWidth) k i R)) =
    prfView D (h := h) (fixPrefix step) hole R real := by
  unfold sharedPuncturedView prfView prfKeyLaw
  change ((sample.law Fin.elim0).bind _).map _ = _
  rw [law, PMF.bind_map, PMF.map_bind]
  rw [PMF.bind_bind]
  apply congrArg ((independentIndices D h).bind)
  funext indices
  simp only [Function.comp_apply, PMF.map_bind, PMF.bind_map]
  apply congrArg ((uniformBits k).bind)
  funext root
  have point : (treePuncture (fixPrefix step (BitString.blocksEquiv.symm indices))
      root hole).puncturedPoint = hole := puncturedPoint_ggmPuncture ..
  cases real <;>
    simp only [plainPRFKey, prfPuncture, prfEval, Bool.false_eq_true, ite_false, ite_true, PMF.pure_map,
      PMF.map_comp, Function.comp_def, Generator.fixedStep, eval_attachFullKey, point]

private theorem size_attachFullKey (w k i R : ℕ) :
    circuitSize (attachFullKey w k i R) =
      (w + (i + i * k)) + R + 2 * (prfKeyWidth w k i + R) + (1 + k) := by
  have cost : circuitGateCost (attachFullKey w k i R) = 1 + k := by
    unfold attachFullKey
    change circuitGateCost (_ : def_circuit (w + (i + i * k) + R) (w + (1 + (i + (k + i * k))) + R)) = _
    simp only [circuitGateCost_append, circuitGateCost_wiring, gateCost_literal, Nat.zero_add, Nat.add_zero]
  rw [circuitSize_eq_ports_add_gateCost, cost]

theorem evalNatPolynomial_monotone (P : Polynomial ℕ) : Monotone P.eval := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    intro x y hxy
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hP hxy) (hQ hxy)
  | monomial n c =>
    intro x y hxy
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxy n)

private theorem prfCharge_le {k N i R : ℕ} (G : def_gen k) (hk : 0 < k)
    (hN : 0 < N) (hStep : circuitSize G.step ≤ N) (hi : i ≤ N) (hR : R ≤ N) :
    circuitSize (attachFullKey G.wiringWidth k i R) + sharedPunctureCharge G i R ≤ 100 * (N * N) := by
  have hPorts := (ports_le_circuitSize G.step).trans hStep
  have hK : k ≤ N := by omega
  have hGate := (circuitGateCost_le_circuitSize G.step).trans hStep
  have hI := Nat.mul_le_mul hi hK
  have hIGate := Nat.mul_le_mul hi hGate
  have hNodes := (expansionNodes_le_two_mul hk R).trans (Nat.mul_le_mul_left _ hR)
  have hTail : expansionNodes k R * circuitGateCost G.step ≤ 2 * (N * N) :=
    (Nat.mul_le_mul hNodes hGate).trans_eq (by ring)
  have hExpand : expansionNodes k R * (circuitSize G.step + k) ≤ 4 * (N * N) :=
    (Nat.mul_le_mul hNodes (Nat.add_le_add hStep hK)).trans_eq (by ring)
  have hSquare := Nat.le_mul_of_pos_right N hN
  rw [size_attachFullKey]
  unfold prfKeyWidth sharedPunctureCharge sharedPathCharge keyAttachmentCharge sharedExpansionCharge
  omega

/-- Adding the mode bit and zero root to the genuine punctured-key view
uses one shared circuit and is covered by a polynomial reserve. -/
theorem xorSecure_prfView {m out h q : ℕ} (D : AtLength m out) (coinsFit : D.seedSampler.coins ≤ q)
    (fit : 2 * (h * q) ≤ out)
    (sample : def_algo 0 (h * D.indexWidth))
    (step : def_circuit (h * D.indexWidth + h * q) (2 * (h * q)))
    (law : sample.law Fin.elim0 = (independentIndices D h).map BitString.blocksEquiv.symm)
    (correct : ∀ (indices : Fin h → def_bits D.indexWidth),
      (∀ j, indices j ∈ D.indexLaw.support) → ∀ seed,
        evalCircuit step (bitsAppend (BitString.blocksEquiv.symm indices) seed) =
          xorPrefix D coinsFit fit indices seed)
    (hk : 2 ≤ h * q) {i R t N : ℕ} (eps : ℝ≥0)
    (hN : 0 < N) (hSize : circuitSize step ≤ N) (hi : i ≤ N) (hR : R ≤ N)
    (secure : XorSecure (h := h) D coinsFit fit (t + 100 * (N * N)) eps)
    (hole : def_bits i) :
    def_indist t ((2 * i + expansionNodes (h * q) R) * eps)
      (prfView D (h := h) (fixPrefix step) hole R true)
      (prfView D (h := h) (fixPrefix step) hole R false) := by
  let G : def_gen (h * q) := ⟨h * D.indexWidth, sample, step⟩
  let P := attachFullKey (h * D.indexWidth) (h * q) i R
  have hCharge := prfCharge_le G (Nat.zero_lt_of_lt hk) hN hSize hi hR
  change circuitSize P + sharedPunctureCharge G i R ≤ _ at hCharge
  have hSource : def_gen_secure G (t + 100 * (N * N)) eps :=
    rawIndexGen_secure D coinsFit fit sample step law correct secure
  have hBudget : t + circuitSize P + sharedPunctureCharge G i R ≤ t + 100 * (N * N) := by omega
  have hResult := lem_post (t := t) P le_rfl
    (sharedPuncture_indist G hk hole R (t + circuitSize P) eps
      (def_gen_secure_mono hBudget hSource))
  rwa [map_attachFullKey D sample step law hole true, map_attachFullKey D sample step law hole false] at hResult

end Obfuscation.FE1

end
