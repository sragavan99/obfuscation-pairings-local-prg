module

public import Obfuscation.Lib.FE1.TerminalLiveSuffixReserve
public import Obfuscation.Lib.FE1.TerminalIntegerMajorant
import Obfuscation.Lib.FE1.OrderFormWidthBound
import Obfuscation.Lib.FE1.PublicWorkWidthRates

/-!
Checks that polynomial circuits reading live signed suffix coefficients
supply the native field forms, uniformly over all bounded candidate shapes.
Outside Lean: Mathlib's polynomial evaluation and monotonicity of natural
arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- Interpret each fixed-width signed coefficient in the active field. -/
theorem terminalSuffixFormsComputes_of_signed (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk)
    {b signedCost : ℕ} (bounds : ∀ p, TerminalSuffixFits (seed.terminalPlanOn coin p) b b b)
    (signed : TerminalSuffixIndex C → TerminalLiveData C I → ℕ → ℕ → ℕ → ℤ)
    (hRead : ∀ (i : TerminalSuffixIndex C) (q a z : ℕ), q < b → a < b → z < b →
      ∃ D : def_circuit (C.terminalWiringInputWidth I) (1 + orderFormWidth C I), D.size ≤ signedCost ∧
        ∀ p : TerminalLiveData C I,
          evalCircuit D (terminalWiringSource p.val) = terminalIntegerWord (orderFormWidth C I) (signed i p q a z))
    (hCoeff : ∀ (i : TerminalSuffixIndex C) (p : TerminalLiveData C I),
      let S := seed.terminalPlanOn coin p
      let t := seed.orderLaterLevels[i.val]
      ∀ (q : Fin (S.plan.columns t)) (a : Fin (S.plan.firstWidth t)) (z : Fin (S.plan.secondWidth t)),
        signed i p q.val a.val z.val = S.plan.selectionCoefficient t q (a, z)) :
    TerminalSuffixFormsComputes seed coin b
      (liveOrderFormScalarCost C.pairing (C.groupIndex I) (orderFormWidth C I) signedCost signedCost) bounds := by
  intro i plans F κ t src
  let w := orderFormWidth C I
  let K : QuadProcessor F κ src :=
    ⟨fun p => (plans p.1).groups t, terminalSuffixDescription_project plans (fun p => p.val) i coin.1 t⟩
  let forms (s : TerminalQuadShape b b b) (p : TerminalSuffixInput plans i) (q : Fin s.keys)
      (j : Fin s.left × Fin s.right) :=
    terminalIntegerScalar K w p (signed i p.1 q.val j.1.val j.2.val)
  refine ⟨forms, ?_, ?_⟩
  · intro s q j
    obtain ⟨D, hD, hEval⟩ := hRead i q.val j.1.val j.2.val
      (q.isLt.trans_le s.keys_le) (j.1.isLt.trans_le s.left_le) (j.2.isLt.trans_le s.right_le)
    have raw : QuadComputes src (fun p => terminalWiringSource p.1.val) 0 := by
      refine (QuadComputes.project (fun k : Fin (C.terminalWiringInputWidth I) =>
        Fin.castAdd _ (Fin.castAdd (C.levels * F.descriptionLength κ) k))).eq_output ?_
      intro p
      funext k
      simp only [src, terminalSuffixInputSource, terminalLiveSource, terminalSuffixCommonSource, bitsAppend, Fin.append_left]
      exact Fin.append_left _ _ _
    have read : QuadComputes src (fun p => terminalIntegerWord w (signed i p.1 q.val j.1.val j.2.val)) signedCost := by
      exact (raw.via_bounded D hD (fun p => hEval p.1)).budget (Nat.zero_add _).le
    exact terminalIntegerScalar_computes K _ read
  · intro p
    apply heq_of_eq
    funext q j
    let S := plans p.1
    have ht : t.val ≠ 0 := by
      have := seed.terminalLaterLevel_val i
      change t.val = i.val + 1 at this
      omega
    have key : signed i p.1 q.val j.1.val j.2.val =
        S.plan.coefficient (C.rows I S.wirings) S.sharing t q j := by
      simp only [PublicPlan.coefficient, ht, ite_false]
      exact hCoeff i p.1 q j.1 j.2
    have hFit : (signed i p.1 q.val j.1.val j.2.val).natAbs < 2 ^ w := by
      rw [key]
      exact S.plan.orderForm_fits (C.rows I S.wirings) S.sharing t q j
    exact (terminalIntegerScalar_eq K p _ hFit).trans (congrArg (fun v : ℤ => (v : K.Scalar p)) key)

set_option maxHeartbeats 950000 in
/-- The native signed coefficient machine has one polynomial cost before any
instance, shape branch, coefficient coordinate or terminal coin is chosen. -/
theorem exists_terminalSuffixFormsReserve_of_machine (C : Configuration) (valid : C.Valid)
    (dimensions shared adviceReserve : Polynomial ℕ)
    (hShared : ∀ I, C.ValidInstance I →
      TerminalSharedMajorant C I (shared.eval (I.innerY C.generator C.compression C.constants)))
    {A : Type} {enc : A ↪ List Bool}
    (run : TerminalSuffixIndex C → A × List Bool → ℤ)
    (hRun : ∀ i, ComputableInPolyTime (run i) (encProd enc encBits) encIntBin)
    (advice : (I : Instance) → 0 < C.levels → ℕ → ℕ → ℕ → A)
    (hAdvice : ∀ I, C.ValidInstance I → ∀ hk q a z,
      let Y := I.innerY C.generator C.compression C.constants
      q < dimensions.eval Y → a < dimensions.eval Y → z < dimensions.eval Y →
        (enc (advice I hk q a z)).length ≤ adviceReserve.eval Y)
    (hNative : ∀ I, C.ValidInstance I → ∀ {o : ℕ} (seed : SetupPlan C I o)
      (coin : TerminalPaddedCoin C I seed.hk) (i : TerminalSuffixIndex C) (p : TerminalLiveData C I),
      let S := seed.terminalPlanOn coin p
      let t := seed.orderLaterLevels[i.val]
      ∀ (q : Fin (S.plan.columns t)) (a : Fin (S.plan.firstWidth t)) (z : Fin (S.plan.secondWidth t)),
        run i (advice I seed.hk q.val a.val z.val, List.ofFn (terminalWiringSource p.val)) =
          S.plan.selectionCoefficient t q (a, z)) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      let Y := I.innerY C.generator C.compression C.constants
      ∀ {o : ℕ} (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk),
      let dims := dimensions.eval Y
      ∀ bounds : ∀ p, TerminalSuffixFits (seed.terminalPlanOn coin p) dims dims dims,
        TerminalSuffixFormsComputes seed coin dims (reserve.eval Y) bounds := by
  classical
  obtain ⟨width, hWidth⟩ := exists_orderFormWidth_poly C valid
  obtain ⟨c, d, compile⟩ := exists_uniform_terminalIntegerCircuits hRun
  let b := width + shared
  let reserve := terminalIntegerScalarMajorant c d adviceReserve shared b b
  refine ⟨reserve, ?_⟩
  intro I shape Y o seed coin dims bounds
  let signed (i : TerminalSuffixIndex C) (p : TerminalLiveData C I) (q a z : ℕ) :=
    run i (advice I seed.hk q a z, List.ofFn (terminalWiringSource p.val))
  let κ := C.groupIndex I
  let w := orderFormWidth C I
  let k := TerminalIntegerGateCost c d (adviceReserve.eval Y) (C.terminalWiringInputWidth I) w
  have read (i : TerminalSuffixIndex C) (q a z : ℕ) (hq : q < dims) (ha : a < dims) (hz : z < dims) :
      ∃ D : def_circuit (C.terminalWiringInputWidth I) (1 + w), D.size ≤ k ∧
        ∀ p : TerminalLiveData C I, evalCircuit D (terminalWiringSource p.val) = terminalIntegerWord w (signed i p q a z) := by
    obtain ⟨D, hD, hEval⟩ := compile i (advice I seed.hk q a z) (C.terminalWiringInputWidth I) w
    have hSize := terminalIntegerGateMajorant_mono (le_refl c) (le_refl d)
      (hAdvice I shape seed.hk q a z hq ha hz) (le_refl (C.terminalWiringInputWidth I)) (le_refl w)
    exact ⟨D, hD.trans hSize,
      fun p => hEval (terminalWiringSource p.val)⟩
  have forms := terminalSuffixFormsComputes_of_signed (signedCost := k) seed coin bounds signed read (hNative I shape seed coin)
  let resources := hShared I shape
  have hle : shared.eval Y ≤ b.eval Y := by rw [eval_add]; exact Nat.le_add_left _ _
  have hw : w ≤ b.eval Y := (hWidth I shape).trans (by rw [eval_add]; exact Nat.le_add_right _ _)
  have hResourceUnit : C.implementation.resources.eval (κ + 1) ≤ publicWorkUnit C I :=
    le_publicWorkUnit (by simp [κ, publicWorkUnits])
  have hB := hResourceUnit.trans (resources.unit.trans hle)
  have pair := valid.2.1.2.2.2.2.2.2.1 κ
  have cap : liveOrderFormScalarCost C.pairing κ w k k ≤ reserve.eval Y := by
    rw [show reserve = terminalIntegerScalarMajorant c d adviceReserve shared b b from rfl, eval_terminalIntegerScalarMajorant]
    exact terminalIntegerScalarCost_le_majorant C.pairing (le_refl c) (le_refl d) (le_refl (adviceReserve.eval Y))
      resources.wired hw (pair.2.2.2.1.trans hB) (pair.2.1.trans hB) (le_refl k)
  intro i
  obtain ⟨forms, compute, eq⟩ := forms i
  exact ⟨forms, fun s q j => (compute s q j).budget cap, eq⟩

end Obfuscation.FE1

end
