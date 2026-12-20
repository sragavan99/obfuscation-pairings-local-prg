module

public import Obfuscation.Lib.FE1.TerminalRootAdviceBounds
public import Obfuscation.Lib.FE1.TerminalSweepAssembly
public import Obfuscation.Lib.FE1.OrderSuffixSize
import Obfuscation.Lib.FE1.TerminalSuffixMetadata
import Obfuscation.Lib.FE1.TerminalQuadMajorant
import Obfuscation.Proofs.def_instruction_list

/-!
Outside Lean: cslib-frontier's fixed-width bit lists and polynomial-time
circuit conversion; Mathlib's polynomial evaluation and natural
arithmetic monotonicity.
Checks one polynomial reserve for the live root transition, including
the shape selectors, signed quadratic forms, root powers and fair tape.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM Polynomial
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o b : ℕ}

private def rootGuardAdviceCost {R : Type*} [Semiring R] (shared dims : R) : R :=
  terminalAdvicePairCost (terminalAdvicePairCost shared shared)
    (terminalAdvicePairCost dims (terminalAdvicePairCost dims dims))

private def rootGuardGates {R : Type*} [Semiring R] (c d : ℕ) (shared dims : R) : R :=
  (c : R) * (4 * rootGuardAdviceCost shared dims + 2 + shared + 4) ^ d + 2

private def rootFormGates {R : Type*} [Semiring R] (c d patterns : ℕ) (shared dims : R) : R :=
  (1 + dims) * ((c : R) * (4 * (2 * terminalRootAdviceCost patterns shared dims + 1 + dims) +
    2 * (1 + dims) + shared + 4) ^ d + 2)

private def rootScalarGates {R : Type*} [Semiring R] (dims forms : R) : R :=
  let draw := dims + (dims + dims * (22 * (dims + 1) + 3))
  let unit := dims + 1024 * (dims + 1) ^ 4
  forms + 2 * (forms + draw) + unit + 4 * dims

private def rootReserveCost {R : Type*} [Semiring R] (dims guard forms powers : R) : R :=
  dims + terminalQuadGateMajorant dims (guard + 1) (rootScalarGates dims forms) (powers + dims) dims + 2

private theorem eval_rootGuardGates (Y c d : ℕ) (shared dims : Polynomial ℕ) :
    (rootGuardGates c d shared dims).eval Y = rootGuardGates c d (shared.eval Y) (dims.eval Y) := by
  simp only [rootGuardGates, rootGuardAdviceCost, terminalAdvicePairCost, eval_add, eval_mul, eval_natCast,
    eval_ofNat, eval_one, eval_pow, Nat.cast_id]

private theorem eval_rootFormGates (Y c d patterns : ℕ) (shared dims : Polynomial ℕ) :
    (rootFormGates c d patterns shared dims).eval Y = rootFormGates c d patterns (shared.eval Y) (dims.eval Y) := by
  simp only [rootFormGates, eval_add, eval_mul, eval_natCast, eval_ofNat, eval_one, eval_pow, Nat.cast_id,
    eval_terminalRootAdviceCost]

private theorem eval_rootReserveCost (Y : ℕ) (dims guard forms powers : Polynomial ℕ) :
    (rootReserveCost dims guard forms powers).eval Y =
      rootReserveCost (dims.eval Y) (guard.eval Y) (forms.eval Y) (powers.eval Y) := by
  simp only [rootReserveCost, rootScalarGates, eval_terminalQuadGateMajorant, eval_add, eval_mul, eval_ofNat,
    eval_one, eval_pow]

private theorem rootGuardAdvice_length (h : TerminalSharedMajorant C I b) (hk : 0 < C.levels)
    {B : ℕ} (s : TerminalQuadShape B B B) :
    (TerminalSuffixGuardAdviceEncoding ((terminalLayoutAdvice C I hk, C.terminalWiringInputWidth I),
      (s.left, s.right, s.keys))).length ≤ rootGuardAdviceCost b B := by
  exact terminalAdvicePair_length_le _ _
    (terminalAdvicePair_length_le _ _ (h.layoutAdvice hk) (terminalAdviceUnary_length_le h.wired))
    (terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le s.left_le)
      (terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le s.right_le)
        (terminalAdviceUnary_length_le s.keys_le)))

set_option maxHeartbeats 650000 in
private theorem rootGuardWord_eq (seed : SetupPlan C I o) (groups : C.LevelDescriptions I)
    (data : TerminalWiringData C I) {B : ℕ}
    (fits : ∀ data : TerminalWiringData C I,
      let actual := seed.terminalPlanFor data.1 groups
      actual.plan.firstWidth actual.rootLevel ≤ B ∧ actual.plan.secondWidth actual.rootLevel ≤ B ∧
        actual.plan.columns actual.rootLevel ≤ B) (s : TerminalQuadShape B B B) :
    BitString.ofList 1 (terminalSuffixGuardWord C.levels 0
      (((terminalLayoutAdvice C I seed.hk, C.terminalWiringInputWidth I), (s.left, s.right, s.keys)),
        List.ofFn (terminalWiringSource data))) =
      (fun _ => decide (seed.terminalRootShape groups fits data = s)) := by
  let actual := seed.terminalPlanFor data.1 groups
  let live := seed.terminalRootShape groups fits data
  have hTake : (List.ofFn (terminalWiringSource data)).take (C.terminalWiringInputWidth I) =
      List.ofFn (terminalWiringSource data) := by
    apply List.take_of_length_le
    simp only [List.length_ofFn, le_refl]
  have hLayout : terminalLayoutMachine C.levels (terminalLayoutAdvice C I seed.hk,
      List.ofFn (terminalWiringSource data)) = actual.terminalNativeLayout :=
    terminalLayoutMachine_eq_native seed.hk data
  unfold terminalSuffixGuardWord terminalLayoutFromWiredPrefix
  dsimp only
  rw [hTake, hLayout, show (0 : ℕ) = actual.rootLevel.val from rfl, terminalLevelShape_eq_native]
  have equal : ((actual.plan.firstWidth actual.rootLevel, actual.plan.secondWidth actual.rootLevel,
      actual.plan.columns actual.rootLevel) = (s.left, s.right, s.keys)) ↔ live = s := by
    simp only [live, SetupPlan.terminalRootShape, TerminalQuadShape.ofFits, Prod.ext_iff, Fin.ext_iff]
    rfl
  funext j
  fin_cases j
  simp only [BitString.ofList, List.getD_cons_zero, equal, live]

set_option maxHeartbeats 800000 in
private theorem rootCost_le {F : def_pairing} {κ b draw coeff guard forms power : ℕ}
    (hDesc : F.descriptionLength κ ≤ b) (hGroup : ∀ s, F.elementLength s κ ≤ b)
    (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b) (hDraw : draw ≤ b) (hCoeff : coeff ≤ b) :
    terminalLiveRootCost F κ b b b draw coeff guard forms power + 1 ≤ rootReserveCost b guard forms power := by
  have scalar : liveOrderFormScalarCost F κ coeff forms forms ≤ rootScalarGates b forms := by
    dsimp only [liveOrderFormScalarCost, rootWordDrawCost, quadProcessorUnit, rootScalarGates]
    gcongr
  have hQuad := terminalQuadGateBound_le_majorant F (u := b) (v := b) (q := b) le_rfl le_rfl le_rfl hDraw
    hDesc hGroup hScalar hGate (guard := guard + 1) (forms := liveOrderFormScalarCost F κ coeff forms forms)
    (powers := power + F.elementLength .two κ) (tape := draw)
  have hIncrease : terminalQuadGateMajorant b (guard + 1) (liveOrderFormScalarCost F κ coeff forms forms)
      (power + F.elementLength .two κ) draw ≤
      terminalQuadGateMajorant b (guard + 1) (rootScalarGates b forms) (power + b) b := by
    have hTwo := hGroup .two
    dsimp only [terminalQuadGateMajorant]
    gcongr
  unfold terminalLiveRootCost rootReserveCost
  rw [Nat.add_assoc (_ + _) 1 1]
  exact Nat.add_le_add_right (Nat.add_le_add hDesc (hQuad.trans hIncrease)) _


private theorem rootGuard_size_le {c d advice input shared dims : ℕ}
    (hAdvice : advice ≤ rootGuardAdviceCost shared dims) (hInput : input ≤ shared) :
    1 * (c * (4 * advice + 2 * 1 + input + 4) ^ d + 2) ≤ rootGuardGates c d shared dims := by
  simp only [rootGuardGates, Nat.cast_id, Nat.one_mul, Nat.mul_one]
  gcongr

private theorem rootForm_size_le {c d patterns advice input width shared dims : ℕ}
    (hAdvice : advice ≤ terminalRootAdviceCost patterns shared dims) (hInput : input ≤ shared)
    (hWidth : width ≤ dims) :
    TerminalIntegerGateCost c d advice input width ≤ rootFormGates c d patterns shared dims := by
  simp only [TerminalIntegerGateCost, rootFormGates, Nat.cast_id]
  gcongr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Compile the root for all supported live wirings with a configuration-fixed gate reserve. -/
theorem exists_terminalRootReserve (C : Configuration) (valid : C.Valid) (dims : Polynomial ℕ)
    (hDims : ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
        SuffixGateDimensions S (orderFormWidth C I) (dims.eval (I.innerY C.generator C.compression C.constants))) :
    ∃ rootGates : Polynomial ℕ, ∀ I, C.ValidInstance I →
      let Y := I.innerY C.generator C.compression C.constants
      let b := dims.eval Y
      ∀ {o : ℕ} (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk)
        (x : def_bits I.messageWidth), TerminalRootComputes seed coin x b b b (rootGates.eval Y) := by
  obtain ⟨shared, hShared⟩ := exists_terminalSharedMajorant C valid
  obtain ⟨powers, hPowers⟩ := exists_terminalRootPowersReserve C valid
  obtain ⟨cg, dg, guards⟩ := exists_terminalMachineCircuits (terminalSuffixGuardWord_polyTime C.levels 0)
  obtain ⟨cf, df, forms⟩ := exists_terminalIntegerCircuits (terminalLiveRootCoefficient_polyTime C.levels)
  let patterns := 2 ^ (6 * C.generator.arity)
  let g := rootGuardGates cg dg shared dims
  let f := rootFormGates cf df patterns shared dims
  refine ⟨rootReserveCost dims g f powers, ?_⟩
  intro I shape Y b o seed coin x
  let w := quadViewLength C.pairing (C.groupIndex I) b b b
  let actual (data : TerminalWiringData C I) := seed.terminalPlanFor data.1 coin.1
  have correct (wirings : C.CompiledWirings I) : (seed.terminalPlanFor wirings coin.1).plan.InstructionsCorrect :=
    (def_instruction_list C I valid shape seed.hk wirings).1
  have hDim (data : TerminalWiringData C I) : SuffixGateDimensions (actual data) (orderFormWidth C I) b :=
    hDims I shape (actual data) rfl (correct data.1)
  let fixed := hDim (seed.wirings, fun _ _ _ _ => false)
  let fits (data : TerminalWiringData C I) :
      (actual data).plan.firstWidth (actual data).rootLevel ≤ b ∧
      (actual data).plan.secondWidth (actual data).rootLevel ≤ b ∧
      (actual data).plan.columns (actual data).rootLevel ≤ b :=
    ⟨(hDim data).first _, (hDim data).second _, (hDim data).columns _⟩
  have hPublic := hShared I shape
  have guard (s : TerminalQuadShape b b b) : QuadComputes terminalWiringSource
      (fun data (_ : Fin 1) => decide (seed.terminalRootShape coin.1 fits data = s)) (g.eval Y) := by
    let advice : TerminalSuffixGuardAdvice := ((terminalLayoutAdvice C I seed.hk, C.terminalWiringInputWidth I),
      (s.left, s.right, s.keys))
    obtain ⟨circ, hSize, hEval⟩ := guards advice (C.terminalWiringInputWidth I) 1
    have hBudget : circ.size ≤ g.eval Y := by
      rw [show g = rootGuardGates cg dg shared dims from rfl, eval_rootGuardGates]
      exact hSize.trans (rootGuard_size_le (rootGuardAdvice_length hPublic seed.hk s) hPublic.wired)
    have read := QuadComputes.project (src := terminalWiringSource (C := C) (I := I)) (fun j => j)
    exact (read.via_bounded circ hBudget (fun data => (hEval (terminalWiringSource data)).trans
      (rootGuardWord_eq seed coin.1 data fits s))).budget (Nat.zero_add _).le
  have form : ∀ q < b, ∀ i < b, ∀ j < b,
      ∃ circ : def_circuit (C.terminalWiringInputWidth I) (1 + orderFormWidth C I), circ.size ≤ f.eval Y ∧
        ∀ data : TerminalWiringData C I, evalCircuit circ (terminalWiringSource data) =
          terminalIntegerWord (orderFormWidth C I) (terminalLiveRootCoefficient C.levels
            (terminalRootBranchAdvice seed q i j, List.ofFn (terminalWiringSource data))) := by
    intro q _ i hi j hj
    obtain ⟨circ, hSize, hEval⟩ := forms (terminalRootBranchAdvice seed q i j) (C.terminalWiringInputWidth I) (orderFormWidth C I)
    have hBudget : circ.size ≤ f.eval Y := by
      rw [show f = rootFormGates cf df patterns shared dims from rfl, eval_rootFormGates]
      exact hSize.trans (rootForm_size_le (terminalRootBranchAdvice_length_le (q := q) hPublic seed hi.le hj.le)
        hPublic.wired fixed.form)
    exact ⟨circ, hBudget, fun data => hEval (terminalWiringSource data)⟩
  obtain ⟨power, hPower, hPEval⟩ := hPowers I shape seed x coin.1 coin.2.1 coin.2.2.1
  have hRoot := seed.terminalRootOutput_computes (wordCap := w) x coin.1 coin.2.1 coin.2.2.1 coin.2.2.2
    correct fits guard power ((gateCount_le_circuitSize _).trans hPower) hPEval form
  have hOnLive : QuadComputes (fun p : TerminalLiveData C I => terminalWiringSource p.val)
      (fun p => seed.terminalRootOutput x coin.1 coin.2.1 coin.2.2.1 coin.2.2.2 w p.val)
      (terminalLiveRootCost C.pairing (C.groupIndex I) b b b (C.scalarTapeWidth I) (orderFormWidth C I)
        (g.eval Y) (f.eval Y) (powers.eval Y)) := by
    obtain ⟨eval, gates, he⟩ := hRoot
    exact ⟨eval, gates, fun p => he p.val⟩
  have computed := terminalCommon_lift coin.1 (fun p : TerminalLiveData C I => p.val) hOnLive
  refine (computed.eq_output fun p => ?_).budget ?_
  · rw [seed.terminalRootOutput_eq x coin.1 coin.2.1 coin.2.2.1 coin.2.2.2 w p.val (seed.terminalTapeOnFits coin p)]
    exact (terminalPadWord_encodeQuadResult _).symm
  · rw [eval_rootReserveCost]
    exact rootCost_le fixed.description fixed.element fixed.scalar fixed.gate fixed.tape fixed.form

end Obfuscation.FE1

end
