module

public import Obfuscation.Lib.SPRG.GeneratorPuncture
public import Obfuscation.Lib.SPRG.GeneratorRawStep
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Probability.PMF.Bind

/-!
Outside Lean: CslibFrontier.Probability.Product (`mem_support_pi_iff`),
CslibFrontier.Probability.PMF.Bind (`bind_congr_on_support`), and Mathlib's
`PMF.bind_map`, `Polynomial.induction_on'`, and polynomial evaluation laws.
This file checks the doubling-step source games and the polynomial processing
budget in `rem:prg-from-hypothesis`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib SPRG
open Cslib.Probability.PMF (bind_congr_on_support mem_support_pi_iff)
open scoped NNReal

/-- The compiler's generator game with a raw index bundle is exactly the indexed XOR game. -/
theorem rawIndexGen_secure {m out h q t : ℕ} {eps : ℝ≥0} (A : AtLength m out)
    (hq : A.seedSampler.coins ≤ q) (fit : 2 * (h * q) ≤ out)
    (sample : def_algo 0 (h * A.indexWidth))
    (step : def_circuit (h * A.indexWidth + h * q) (2 * (h * q)))
    (law : sample.law Fin.elim0 = (independentIndices A h).map BitString.blocksEquiv.symm)
    (correct : ∀ (indices : Fin h → def_bits A.indexWidth),
      (∀ j, indices j ∈ A.indexLaw.support) → ∀ seed,
        evalCircuit step (bitsAppend (BitString.blocksEquiv.symm indices) seed) =
          xorPrefix A hq fit indices seed)
    (secure : def_indist t eps (xorReal A (h := h) hq fit) (xorIdeal A h (2 * (h * q)))) :
    def_gen_secure ⟨h * A.indexWidth, sample, step⟩ t eps := by
  let G : def_gen (h * q) := ⟨h * A.indexWidth, sample, step⟩
  have hReal : GenReal G = xorReal A (h := h) hq fit := by
    rw [genReal_eq_wiringView, wiringView]
    change (sample.law Fin.elim0).bind (fun W => _) = _
    rw [law, PMF.bind_map, xorReal]
    apply bind_congr_on_support
    intro indices hIndices
    have hs := (mem_support_pi_iff (fun _ : Fin h => A.indexLaw) indices).mp hIndices
    simp only [PMF.map_comp, Function.comp_def]
    apply congrArg ((uniformBits (h * q)).map)
    funext seed
    change bitsAppend (BitString.blocksEquiv.symm indices)
      (evalCircuit step (bitsAppend (BitString.blocksEquiv.symm indices) seed)) = _
    rw [correct indices hs]
  have hIdeal : GenIdeal G = xorIdeal A h (2 * (h * q)) := by
    rw [genIdeal_eq_wiringView, wiringView]
    change (sample.law Fin.elim0).bind (fun W => _) = _
    rw [law, PMF.bind_map, xorIdeal]
    rfl
  change def_indist t eps (GenReal G) (GenIdeal G)
  rwa [hReal, hIdeal]

private theorem expansionCharge_le {k M : ℕ} (G : def_gen k) (hk : 0 < k) (hM : 0 < M)
    (hStep : circuitSize G.step ≤ M) {out : ℕ} (hOut : out ≤ M) :
    sharedExpansionCharge G out ≤ 9 * (M * M) := by
  have hPorts := ports_le_circuitSize G.step
  have hCount := expansionNodes_le_two_mul hk out
  have hWork : expansionNodes k out * (circuitSize G.step + k) ≤ 4 * (M * M) := calc
    _ ≤ (2 * M) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hMM := Nat.le_mul_of_pos_right M hM
  unfold sharedExpansionCharge
  omega

private theorem cipherCharge_le {k M : ℕ} (G : def_gen k) (hk : 0 < k) (hM : 0 < M)
    (hStep : circuitSize G.step ≤ M) {length : ℕ} (hLength : length ≤ M) :
    sharedCiphertextCharge G length ≤ 29 * (M * M) := by
  have hPorts := ports_le_circuitSize G.step
  have h := expansionCharge_le G hk hM hStep hLength
  have hMM := Nat.le_mul_of_pos_right M hM
  unfold sharedCiphertextCharge
  omega

private theorem pathCharge_le {k M : ℕ} (G : def_gen k) (hk : 0 < k) (hM : 0 < M)
    (hStep : circuitSize G.step ≤ M) {depth out : ℕ} (hDepth : depth ≤ M) (hOut : out ≤ M) :
    sharedPathCharge G depth out (expansionNodes k out * circuitGateCost G.step + 1 + out) ≤
      19 * (M * M) := by
  have hPorts := ports_le_circuitSize G.step
  have hGates := (circuitGateCost_le_circuitSize G.step).trans hStep
  have hK : k ≤ M := by omega
  have hSiblings := Nat.mul_le_mul hDepth hK
  have hPath := Nat.mul_le_mul hDepth hGates
  have hCount : expansionNodes k out ≤ 2 * M := (expansionNodes_le_two_mul hk out).trans (by omega)
  have hTail : expansionNodes k out * circuitGateCost G.step ≤ 2 * (M * M) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul hCount hGates
  have hMM := Nat.le_mul_of_pos_right M hM
  unfold sharedPathCharge
  omega

private theorem natPolynomial_mono (P : Polynomial ℕ) : Monotone P.eval := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    intro x y hxy
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hP hxy) (hQ hxy)
  | monomial n c =>
    intro x y hxy
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxy n)


private theorem fixedStep_size_eq {k : ℕ} (G : def_gen k) (W : def_bits G.wiringWidth) :
    circuitSize (Compiler.Generator.fixedStep G W) = circuitSize G.step := by
  have hid : circuitGateCost (Cslib.Circuits.Circuit.id Cslib.Circuits.Boolean.signature k) = 0 := rfl
  simp only [Compiler.Generator.fixedStep, Compiler.fixPrefix, circuitSize_eq_ports_add_gateCost,
    circuitGateCost_comp, circuitGateCost_append, Compiler.gateCost_literal, hid, Nat.add_zero]
  omega

private theorem punctureCharge_le {k M : ℕ} (G : def_gen k) (hk : 0 < k) (hM : 0 < M)
    (hStep : circuitSize G.step ≤ M) {depth out : ℕ} (hDepth : depth ≤ M) (hOut : out ≤ M) :
    sharedPunctureCharge G depth out ≤ 40 * (M * M) := by
  have hPorts := ports_le_circuitSize G.step
  have hK : k ≤ M := by omega
  have hSiblings := Nat.mul_le_mul hDepth hK
  have hMM := Nat.le_mul_of_pos_right M hM
  have hAttach : keyAttachmentCharge k G.wiringWidth depth out ≤ 12 * (M * M) := by
    unfold keyAttachmentCharge
    omega
  have hPath := pathCharge_le G hk hM hStep hDepth hOut
  have hExpand := expansionCharge_le G hk hM hStep hOut
  unfold sharedPunctureCharge
  omega

private def processingPolynomial (stepBound : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 40 * (stepBound + Polynomial.X) ^ 2

private theorem processingPolynomial_bound {k m h i symLength prfLength : ℕ} (G : def_gen k)
    (hk : 0 < k) (stepBound : Polynomial ℕ) (hStep : circuitSize G.step ≤ stepBound.eval (m + h + 1)) :
    let budget := (processingPolynomial stepBound).eval (m + h + i + symLength + prfLength + 1)
    sharedCiphertextCharge G symLength ≤ budget ∧ sharedPunctureCharge G i prfLength ≤ budget := by
  let N := m + h + i + symLength + prfLength + 1
  let M := stepBound.eval N + N
  have hStepN : circuitSize G.step ≤ stepBound.eval N :=
    hStep.trans (natPolynomial_mono stepBound (show m + h + 1 ≤ N by dsimp [N]; omega))
  have hMN : N ≤ M := Nat.le_add_left _ _
  have hi : i ≤ M := (show i ≤ N by dsimp [N]; omega).trans hMN
  have hs : symLength ≤ M := (show symLength ≤ N by dsimp [N]; omega).trans hMN
  have hp : prfLength ≤ M := (show prfLength ≤ N by dsimp [N]; omega).trans hMN
  have hM : 0 < M := (show 0 < N by dsimp [N]; omega).trans_le hMN
  have hStepM : circuitSize G.step ≤ M := hStepN.trans (Nat.le_add_right _ _)
  have hCipher := cipherCharge_le G hk hM hStepM hs
  have hPuncture := punctureCharge_le G hk hM hStepM hi hp
  change sharedCiphertextCharge G symLength ≤ (processingPolynomial stepBound).eval N ∧
    sharedPunctureCharge G i prfLength ≤ (processingPolynomial stepBound).eval N
  have hEval : (processingPolynomial stepBound).eval N = 40 * (M * M) := by
    simp [processingPolynomial, M, pow_two]
  rw [hEval]
  exact ⟨hCipher.trans (Nat.mul_le_mul_right _ (by decide)), hPuncture⟩

/-- Raw-index XOR doubling, with one polynomial reserve for both uses of the generator. -/
theorem exists_doublingStep (B : Family) (valid : B.Valid) (e : ℕ) (he : B.costExponent ≤ e) :
    ∃ stepBound processing : Polynomial ℕ,
      ∀ (m h : ℕ), 0 < m → 0 < h →
      let q := tapeLength m e
      let k := h * q
      let D := B.atLength m
      ∀ (hq : D.seedSampler.coins ≤ q) (hL : 2 * k ≤ outputLength m B.stretch),
        ∃ step : (Fin h → def_bits D.indexWidth) → def_prg k,
          (∀ indices, circuitSize (step indices) ≤ stepBound.eval (m + h + 1)) ∧
          (∀ indices, (∀ v, indices v ∈ D.indexLaw.support) →
            ∀ seed, evalCircuit (step indices) seed = xorPrefix D hq hL indices seed) ∧
          (∀ length, 0 < length → expansionNodes k length ≤ 2 * ((length + k - 1) / k) - 1) ∧
          (∀ indices (root : def_bits k) (length : ℕ) (message : def_bits length) (j : Fin length),
            (message + treeExpand (step indices) root length) j ^^
              treeExpand (step indices) root length j = message j) ∧
          (∀ indices (root : def_bits k) (i length : ℕ) (hole x : def_bits i), x ≠ hole →
            (treeEvalPunc (step indices) (treePuncture (step indices) root hole) x).map
              (fun leaf => treeExpand (step indices) leaf length) =
              some (treeExpand (step indices) (def_tree (step indices) root x) length)) ∧
          ∀ (t i symLength prfLength : ℕ) (eps : ℝ≥0), 0 < symLength → 0 < prfLength →
            def_indist (t + processing.eval (m + h + i + symLength + prfLength + 1)) eps
              (xorReal D (h := h) hq hL) (xorIdeal D h (2 * k)) →
            (∀ x y : def_bits symLength, def_indist t (2 * expansionNodes k symLength * eps)
              (symmetricCiphertext D h step x) (symmetricCiphertext D h step y)) ∧
            (∀ hole : def_bits i, def_indist t ((2 * i + expansionNodes k prfLength) * eps)
              (puncturedExpansionView (length := prfLength) D h step hole true)
              (puncturedExpansionView (length := prfLength) D h step hole false)) := by
  obtain ⟨circuits⟩ := exists_tapePrefixCircuits B valid e
  obtain ⟨stepBound, hBound⟩ := rawIndexedGenerator_sizeBound circuits valid.2.2.2.1
  refine ⟨stepBound, processingPolynomial stepBound, ?_⟩
  intro m h hm hh
  dsimp only
  intro hq hL
  let D := B.atLength m
  let q := tapeLength m e
  let k := h * q
  let G := rawIndexedGenerator B e circuits m h
  let step (indices : Fin h → def_bits D.indexWidth) :=
    Compiler.Generator.fixedStep G (BitString.blocksEquiv.symm indices)
  have hSize : circuitSize G.step ≤ stepBound.eval (m + h + 1) := hBound m h hh
  have hk : 2 ≤ k := two_le_tapeSeed hm hh hL
  have hk₀ : 0 < k := by omega
  have hLaw : G.sampleWiring.law Fin.elim0 = (independentIndices D h).map BitString.blocksEquiv.symm :=
    rawIndexedGenerator_law circuits
  have fits : D.TapeFits e := D.tapeFits_of_seedCosts (valid.2.2.1 m hm).2.2 he
  have hEval (indices : Fin h → def_bits D.indexWidth)
      (support : ∀ v, indices v ∈ D.indexLaw.support) (seed : def_bits k) :
      evalCircuit G.step (bitsAppend (BitString.blocksEquiv.symm indices) seed) =
        xorPrefix D hq hL indices seed :=
    rawIndexedGenerator_eval circuits hm hL fits indices support seed
  refine ⟨step, ?_, ?_, fun length _ => expansionNodes_le k length, ?_, ?_, ?_⟩
  · intro indices
    exact (fixedStep_size_eq G (BitString.blocksEquiv.symm indices)).le.trans hSize
  · intro indices support seed
    exact (Compiler.eval_fixedStep G (BitString.blocksEquiv.symm indices) seed).trans (hEval indices support seed)
  · intro indices root _ message j
    exact treeExpand_xor_cancel (step indices) root message j
  · intro indices root i length hole x hne
    exact treeExpand_puncture_correct (step indices) root length hole x hne
  · intro t i symLength prfLength eps _hs _hp hSource
    let budget := (processingPolynomial stepBound).eval (m + h + i + symLength + prfLength + 1)
    have hSec : def_gen_secure G (t + budget) eps :=
      rawIndexGen_secure D hq hL G.sampleWiring G.step hLaw hEval hSource
    have hCharges := processingPolynomial_bound (i := i) (symLength := symLength) (prfLength := prfLength)
      G hk₀ stepBound hSize
    constructor
    · intro x y
      have hx : sharedCiphertext G x = symmetricCiphertext D h step x :=
        sharedCiphertext_eq_symmetricCiphertext D G.sampleWiring G.step hLaw hk₀ x
      have hy : sharedCiphertext G y = symmetricCiphertext D h step y :=
        sharedCiphertext_eq_symmetricCiphertext D G.sampleWiring G.step hLaw hk₀ y
      rw [← hx, ← hy]
      exact sharedCiphertext_indist G hk eps
        (def_gen_secure_mono (Nat.add_le_add_left hCharges.1 t) hSec) x y
    · intro hole
      have hTrue : sharedPuncturedView G hole prfLength true =
          puncturedExpansionView (length := prfLength) D h step hole true :=
        sharedPuncturedView_eq_puncturedExpansionView D G.sampleWiring G.step hLaw hole prfLength true
      have hFalse : sharedPuncturedView G hole prfLength false =
          puncturedExpansionView (length := prfLength) D h step hole false :=
        sharedPuncturedView_eq_puncturedExpansionView D G.sampleWiring G.step hLaw hole prfLength false
      rw [← hTrue, ← hFalse]
      exact sharedPuncture_indist G hk hole prfLength t eps
        (def_gen_secure_mono (Nat.add_le_add_left hCharges.2 t) hSec)

end Obfuscation.Theorem

end
