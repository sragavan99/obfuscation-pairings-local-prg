module

public import Obfuscation.Lib.FE1.Padding
public import Obfuscation.Statements.thm_compiler
public import Obfuscation.Statements.thm_fe_correct
public import Obfuscation.Lib.CompilerProof.DecodeCircuitTable
import Obfuscation.Lib.CompilerProof.CodecBounds
import Obfuscation.Proofs.lem_post
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Outside Lean: cslib Boolean circuit wiring and evaluation, Mathlib's floor,
natural power and polynomial evaluation lemmas, and the cslib-frontier
circuit codec through the `evaluatePaddedCode` interface.

The paper's size equalities give the compiler's common bound at exponent A_* + 3. The zero-input extension of the family uses the
bounded circuit code as the functional key and evaluates it on the unique
input with the project's existing polynomial-size evaluator. The padding
circuit on the native view is composed with the final test, and its size
is added to the native reduction reserve.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits

theorem fe_correct_of_padded_implementation (hNative : Statements.thm_fe_correct)
    {C : Configuration} {I : Instance} (valid : C.Valid) (hI : C.ValidInstance I)
    {o : ℕ} {E : def_fe_1key I.security I.messageWidth I.functionCap o}
    {budget : ℝ} {keyBound tailBound : ℕ}
    (hImplementation : PaddedFEImplementation C I o E budget keyBound tailBound) :
    FECorrect E := by
  intro f x j r
  rcases hImplementation with ⟨_, _, _, hDec, hRuns⟩
  rcases hRuns f j with ⟨S, _, _, _, _, _, _, _, _, _, fit, source, enc, _, _, _, hTape⟩
  dsimp only at hTape
  obtain ⟨hEnc, hRead⟩ := hTape x r
  dsimp only
  rw [hEnc, hDec, hRead]
  exact hNative C I valid hI o f x (List.ofFn j)
    ((List.ofFn r).take (S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)))

theorem fe_succinct_of_w124 {mu N tau o A : ℕ} {E : def_fe_1key mu N tau o} {delta : ℝ}
    (deltaPos : 0 < delta) (deltaLe : delta ≤ 1)
    (h : PaddedFESuccinctness E A delta) :
    FESuccinct E (A + 3) delta := by
  obtain ⟨hB, hPk, hCt, hTape, _, hEnc⟩ := h
  let budget := FEBudget mu N tau A delta
  let total := FEBudget mu N tau (A + 3) delta
  have nonneg : 0 ≤ budget := by linarith only [hB]
  obtain ⟨h5, h8⟩ := w124_budget_lift mu N tau A delta
  have h5total : 5 * budget ≤ total := h5.trans h8
  have wordBound : (Nat.floor budget : ℝ) ≤ total :=
    (Nat.floor_le nonneg).trans (by linarith)
  refine ⟨deltaPos, deltaLe, ?_, ?_, ?_, fun f j => ?_⟩
  · rw [hPk]
    exact wordBound
  · rw [hCt]
    exact wordBound
  · rw [hTape]
    exact wordBound
  · obtain ⟨hSize, eval⟩ := hEnc f j
    refine ⟨?_, eval⟩
    rw [hSize]
    exact (Nat.floor_le (by positivity : 0 ≤ 5 * budget)).trans h5total

theorem padded_selective_of_native {C : Configuration} {valid : C.Valid} {E : FEFamily}
    {keyBound width reserve extra : Polynomial ℕ}
    {bound : SecurityCounts → ℕ → unitInterval → NNReal → NNReal → NNReal}
    (hNative : NativeSelectiveGuarantee C valid width reserve bound)
    (hBridge : PaddedViewBridge C E keyBound width extra) :
    PaddedSelectiveGuarantee C valid E (reserve + extra) bound := by
  intro I hI
  obtain ⟨hCount, hSecure⟩ := hNative I hI
  let Y := I.innerY C.generator C.compression C.constants
  dsimp only at hCount hSecure ⊢
  rw [Polynomial.eval_add]
  refine ⟨hCount.trans (Nat.le_add_right _ _), ?_⟩
  intro t theta epsS epsP mass epsSLt epsPLt prg pairing o f x₀ x₁ same
  obtain ⟨processor, cost, _, law⟩ := hBridge I hI o f
  have sizeEq : t + extra.eval Y + reserve.eval Y = t + (reserve.eval Y + extra.eval Y) := by
    omega
  have hRaw := hSecure (t + extra.eval Y) theta epsS epsP mass epsSLt epsPLt
    (by
      change (C.nativeGenerator I).Secure theta (t + extra.eval Y + reserve.eval Y) epsS
      rw [sizeEq]
      exact prg)
    (by
      change Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1
        (t + extra.eval Y + reserve.eval Y) epsP
      rw [sizeEq]
      exact pairing)
    f x₀ x₁ same
  rw [← law x₀, ← law x₁]
  exact lem_post processor cost hRaw

def emptyInputFE (mu tau o : ℕ) : def_fe_1key mu 0 tau o :=
  emptyInputFEWith mu tau o (Compiler.evaluatePaddedCode tau 0 o)

def extendPaddedFEFamily (E : FEFamily) : FEFamily :=
  extendPaddedFEFamilyWith (fun tau o => Compiler.evaluatePaddedCode tau 0 o) E

theorem paddedFEFamily_of_pos {C : Configuration} {AStar : ℕ} (data : PaddedFEData C AStar)
    (mu N tau o : ℕ) (hN : 0 < N) :
    paddedFEFamily C AStar data mu N tau o = data.positiveFamily mu N tau o := by
  cases N with
  | zero => omega
  | succ n => rfl

theorem extendPaddedFEFamily_of_pos (E : FEFamily) (mu N tau o : ℕ) (hN : 0 < N) :
    extendPaddedFEFamily E mu N tau o = E mu N tau o := by
  cases N with
  | zero => omega
  | succ n => rfl

private theorem emptyInputFE_correct (mu tau o : ℕ) : FECorrect (emptyInputFE mu tau o) := by
  intro f x j r
  have key : (FEJoint (emptyInputFE mu tau o) f j).2 = def_code f := by
    funext i
    change Fin (codeLength tau 0 o) at i
    change def_bits 0 at j
    change bitsAppend (def_code f) j ((Fin.cast (Nat.zero_add _)) (Fin.natAdd 0 i)) = _
    have index : Fin.cast (Nat.zero_add _) (Fin.natAdd 0 i) = Fin.castAdd 0 i := by
      apply Fin.ext
      simp
    rw [index]
    exact Fin.append_left _ _ i
  have ct : FEEnc (emptyInputFE mu tau o) (FEJoint (emptyInputFE mu tau o) f j).1 x r = x := by
    funext i
    exact i.elim0
  dsimp only
  rw [ct, key]
  exact Compiler.eval_evaluatePaddedCode f x

private theorem emptyInputFE_succinct (mu tau o A : ℕ) {delta : ℝ}
    (deltaPos : 0 < delta) (deltaLe : delta ≤ 1) :
    FESuccinct (emptyInputFE mu tau o) A delta := by
  have hBudget : 0 ≤ FEBudget mu 0 tau A delta := by
    unfold FEBudget
    positivity
  have hZero : ((0 : ℕ) : ℝ) ≤ FEBudget mu 0 tau A delta := by simpa using hBudget
  refine ⟨deltaPos, deltaLe, hZero, hZero, hZero, fun f j => ⟨hZero, fun x r => ?_⟩⟩
  funext i
  exact i.elim0

private theorem emptyInputFE_efficient (mu tau o : ℕ) (hMu : 0 < mu) (hTau : 0 < tau)
    (hClass : Nonempty (BoundedCircuit tau 0 o)) :
    FEEfficient (emptyInputFE mu tau o) 48 := by
  obtain ⟨f⟩ := hClass
  have hOut : o ≤ tau := by
    simpa only [Nat.zero_add] using (ports_le_circuitSize f.val).trans f.property
  let base := mu + tau
  let M := 512 * base ^ 2
  have hBase : 2 ≤ base := by dsimp [base]; omega
  have hBaseSq : base ≤ base ^ 2 := Nat.le_pow (by decide)
  have hScale : base ≤ M := hBaseSq.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hM : 3 ≤ M := by
    have h := Nat.pow_le_pow_left hBase 2
    dsimp [M]
    omega
  have hCode : codeLength tau 0 o ≤ M := by
    calc
      _ ≤ 128 * (tau + 0 + o + 1) ^ 2 := codeLength_polynomial _ _ _
      _ ≤ 128 * (2 * base) ^ 2 := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [base]; omega) 2)
      _ = M := by dsimp [M]; ring
  have hGateCost : circuitGateCost (Compiler.evaluatePaddedCode tau 0 o) ≤ 768 * M ^ 3 :=
    Compiler.gateCost_evaluatePaddedCode_le_polynomial hM (by dsimp [base] at hScale; omega)
      (hOut.trans (by dsimp [base] at hScale; omega)) (by unfold codeLength at hCode; omega)
  have hSize : circuitSize (Compiler.evaluatePaddedCode tau 0 o) ≤ 1024 * M ^ 3 := by
    rw [circuitSize_eq_ports_add_gateCost]
    have hOutM : o ≤ M := hOut.trans (by dsimp [base] at hScale; omega)
    have hMM : M ≤ M ^ 3 := Nat.le_pow (by decide)
    omega
  have hPoly : 1024 * M ^ 3 ≤ base ^ 48 := calc
    _ = 2 ^ 37 * base ^ 6 := by dsimp [M]; ring
    _ ≤ base ^ 37 * base ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBase _)
    _ = base ^ (43 : ℕ) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hKey : codeLength tau 0 o ≤ base ^ 48 := by
    have hMM : M ≤ M ^ 3 := Nat.le_pow (by decide)
    exact hCode.trans (hMM.trans (le_trans (by omega) hPoly))
  have hCompConst : circuitSize ((emptyInputFE mu tau o).comp) = 3 * codeLength 0 0 0 := by
    simp only [emptyInputFE, emptyInputFEWith, circuitSize_eq_ports_add_gateCost, Compiler.gateCost_literal,
      Nat.zero_add]
    omega
  have hConstBound : 3 * codeLength 0 0 0 ≤ base ^ 48 :=
    (by decide : 3 * codeLength 0 0 0 ≤ 2 ^ 48).trans (Nat.pow_le_pow_left hBase _)
  refine ⟨?_, hSize.trans hPoly, Nat.zero_le _, hKey, ?_, fun f j => ?_⟩
  · rw [circuitSize_eq_ports_add_gateCost]
    exact show codeLength tau 0 o + 2 * (0 + codeLength tau 0 o) + 0 ≤ base ^ 48 from by
      have hMM : M ≤ M ^ 3 := Nat.le_pow (by decide)
      exact (by omega : codeLength tau 0 o + 2 * (0 + codeLength tau 0 o) + 0 ≤ 1024 * M ^ 3).trans hPoly
  · rw [hCompConst]
    exact hConstBound
  · refine ⟨show circuitSize emptyInputCircuit ≤ 0 from by decide, ?_⟩
    dsimp only [emptyInputFE, emptyInputFEWith]
    exact Compiler.eval_literal _ _

theorem fe_efficient_mono {mu N tau o small large : ℕ} {E : def_fe_1key mu N tau o}
    (hBase : 1 ≤ mu + N + tau) (hExp : small ≤ large) (h : FEEfficient E small) :
    FEEfficient E large := by
  have bound := Nat.pow_le_pow_right hBase hExp
  exact ⟨h.1.trans bound, h.2.1.trans bound, h.2.2.1.trans bound, h.2.2.2.1.trans bound,
    h.2.2.2.2.1.trans bound, h.2.2.2.2.2⟩

theorem extended_padded_fe_resources (E : FEFamily) (A efficiencyExponent : ℕ) {delta : ℝ}
    (deltaPos : 0 < delta) (deltaLe : delta ≤ 1)
    (positive : ∀ mu N tau o, 0 < mu → 0 < N → 0 < tau → Nonempty (BoundedCircuit tau N o) →
      FECorrect (E mu N tau o) ∧ PaddedFESuccinctness (E mu N tau o) A delta ∧
        FEEfficient (E mu N tau o) efficiencyExponent) :
    ∀ mu N tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau N o) →
      let family := extendPaddedFEFamily E
      FECorrect (family mu N tau o) ∧ FESuccinct (family mu N tau o) (A + 3) delta ∧
        FEEfficient (family mu N tau o) (max efficiencyExponent 48) := by
  intro mu N tau o hMu hTau hClass
  cases N with
  | zero =>
    exact ⟨emptyInputFE_correct mu tau o, emptyInputFE_succinct mu tau o (A + 3) deltaPos deltaLe,
      fe_efficient_mono (by omega) (le_max_right _ _) (emptyInputFE_efficient mu tau o hMu hTau hClass)⟩
  | succ n =>
    obtain ⟨correct, succinct, efficient⟩ := positive mu (n + 1) tau o hMu (by omega) hTau hClass
    exact ⟨correct, fe_succinct_of_w124 deltaPos deltaLe succinct,
      fe_efficient_mono (by omega) (le_max_left _ _) efficient⟩

theorem compilerResources_of_w124 (a : CompilerScale) (B : SPRG.Family)
    (E : FEFamily) (G : GenFamily) (EStar C_H YBar₀ : ℕ)
    (succinctExponent : a.succinctExponent = Theorem.feAbsorptionExponent EStar C_H YBar₀ + 3)
    (securityExponent : 0 < a.securityExponent)
    (seedExponent : 0 < a.seedExponent) (generatorExponent : 1 ≤ a.generatorExponent)
    (universalExponent : Statements.universalProgramCompilerExponent ≤ a.universalExponent)
    (savingPos : 0 < saving B) (savingLe : saving B ≤ 1)
    (savingDenominator : (a.savingDenominator : ℝ)⁻¹ ≤ saving B)
    (fe : ∀ mu N tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau N o) →
      FECorrect (E mu N tau o) ∧
        FESuccinct (E mu N tau o) (Theorem.feAbsorptionExponent EStar C_H YBar₀ + 3) (saving B) ∧
        FEEfficient (E mu N tau o) a.efficiencyExponent)
    (generator : ∀ lambda s n o, 2 ≤ n →
      let dimensions := compilerDimensions a lambda n s o
      GenBounded (G dimensions.d) a.generatorExponent) :
    Statements.CompilerResources a (Theorem.succinctnessSaving B) E G := by
  change Statements.CompilerResources a (saving B) E G
  exact ⟨securityExponent, seedExponent, generatorExponent, universalExponent, savingPos, savingLe,
    savingDenominator, by simpa only [succinctExponent] using fe, generator⟩

end Obfuscation.FE1

end

