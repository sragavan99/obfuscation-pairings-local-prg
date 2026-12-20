module

public import Obfuscation.Lib.FE1.TerminalSuffixGateReserve
public import Obfuscation.Lib.FE1.TerminalSweepAssembly
public import Obfuscation.Lib.FE1.TerminalSharedMajorant
import Obfuscation.Lib.FE1.PublicWorkWidthRates

/-!
Checks a single suffix gate reserve for every supported live wiring, fixed
terminal coin and suffix index, with native coefficient circuits supplied.
Outside Lean: Mathlib's finite sums and polynomial evaluation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- The scalar-coefficient circuit input to the suffix compiler. Only the
selected candidate shape must agree with the frozen quadratic forms. -/
abbrev TerminalSuffixFormsComputes (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk)
    (b formCost : ℕ) (bounds : ∀ p, TerminalSuffixFits (seed.terminalPlanOn coin p) b b b) : Prop :=
  ∀ i : TerminalSuffixIndex C,
    let plans := seed.terminalPlanOn coin
    let F := C.pairing
    let κ := C.groupIndex I
    let t : Fin C.levels := seed.orderLaterLevels[i.val]
    let src := terminalSuffixInputSource (U := b) (V := b) (Q := b) plans i (terminalLiveSource seed coin)
    ∃ forms : (s : TerminalQuadShape b b b) → (p : TerminalSuffixInput plans i) →
      Fin s.keys → QuadForm (F.Scalar κ ((plans p.1).groups t)) s.left s.right,
      (∀ s q j, QuadComputes src (fun p => F.encodeScalar κ ((plans p.1).groups t) (forms s p q j)) formCost) ∧
      (∀ p, HEq (forms (terminalSuffixLiveShape plans i bounds p) p)
        ((plans p.1).plan.orderForms (C.rows I (plans p.1).wirings) (plans p.1).sharing
          ((plans p.1).groups t) t))

set_option maxHeartbeats 1000000 in
/-- Sum the gate allowances of the fixed suffix indices to obtain one bound
before the instance, coin, or supplied previous word is chosen. -/
theorem exists_terminalLiveSuffixReserve (C : Configuration) (valid : C.Valid)
    (dimensions shared formReserve : Polynomial ℕ)
    (hShared : ∀ I, C.ValidInstance I →
      TerminalSharedMajorant C I (shared.eval (I.innerY C.generator C.compression C.constants))) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      let Y := I.innerY C.generator C.compression C.constants
      ∀ {o : ℕ} (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk),
      let b := dimensions.eval Y
      ∀ bounds : ∀ p, TerminalSuffixFits (seed.terminalPlanOn coin p) b b b,
      TerminalSuffixFormsComputes seed coin b (formReserve.eval Y) bounds →
        TerminalSuffixComputes seed coin b b b (reserve.eval Y) := by
  classical
  choose c d compile using exists_terminalSuffixTransitionCompiler C
  let b := dimensions + shared
  let piece (i : TerminalSuffixIndex C) :=
    terminalSuffixGateMajorant C.levels (c i) (d i) b shared shared shared formReserve
  let reserve := ∑ i : TerminalSuffixIndex C, piece i
  refine ⟨reserve, ?_⟩
  intro I shape Y o seed coin dims bounds formsReady i
  let plans := seed.terminalPlanOn coin
  let data := fun p : TerminalLiveData C I => p.val
  let fair := coin.2.2.2
  let resources := hShared I shape
  have hDims : dims ≤ b.eval Y := by rw [eval_add]; exact Nat.le_add_right _ _
  have hResource : shared.eval Y ≤ b.eval Y := by rw [eval_add]; exact Nat.le_add_left _ _
  have hUnit := resources.unit.trans hResource
  obtain ⟨forms, readForm, formEq⟩ := formsReady i
  have run := compile i (formCost := formReserve.eval Y) plans data coin.1 seed.hk fair
    (fun _ => rfl) (fun _ => rfl) (seed.terminalLiveInstructionsCorrect coin valid shape) (fun _ => rfl)
    bounds (seed.terminalTapeOnFits coin) forms readForm formEq
  refine run.budget ?_
  let κ := C.groupIndex I
  have hGroup := publicWork_groupResource_le (I := I) valid
  have hResourceUnit : C.implementation.resources.eval (κ + 1) ≤ publicWorkUnit C I :=
    le_publicWorkUnit (by simp [κ, publicWorkUnits])
  have pair := valid.2.1.2.2.2.2.2.2.1 κ
  have hMajor := terminalSuffixReadCost_le_gateMajorant (c := c i) (d := d i) C I seed.hk
    hDims hDims hDims (hGroup.1.trans hUnit) (fun s => (hGroup.2 s).trans hUnit)
    (pair.2.2.2.1.trans (hResourceUnit.trans hUnit)) (pair.2.1.trans (hResourceUnit.trans hUnit))
    (resources.raw.trans hResource) (resources.side.trans hResource)
    (resources.layoutAdvice seed.hk) resources.wired (resources.tape seed.hk) (le_refl (formReserve.eval Y))
  refine hMajor.trans ?_
  have part : (piece i).eval Y ≤ reserve.eval Y := by
    dsimp only [reserve]
    change (piece i).eval Y ≤ (evalRingHom Y) (∑ j : TerminalSuffixIndex C, piece j)
    rw [map_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le ((piece j).eval Y)) (Finset.mem_univ i)
  simpa only [piece, eval_terminalSuffixGateMajorant] using part

end Obfuscation.FE1

end
