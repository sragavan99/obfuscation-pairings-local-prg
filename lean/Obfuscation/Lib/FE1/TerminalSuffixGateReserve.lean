module

public import Obfuscation.Lib.FE1.TerminalSuffixCompiler

/-!
Checks the polynomial gate majorant for a live suffix transition from the
public dimensions, encoded layout advice, input ports and scalar coefficient circuit cost.
Outside Lean: Mathlib's polynomial evaluation and monotonicity of natural arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Polynomial

/-- Majorize a suffix transition using one public cap for native dimensions
and scalar, group and field word widths. -/
def terminalSuffixGateMajorant {R : Type*} [Semiring R] (levels c d : ℕ)
    (b layout wired fair form : R) : R :=
  let common := wired + (levels : R) * b
  let advice := terminalSuffixAdviceMajorant layout wired common b (3 * b) b b b b fair
  let ports := common + orderQuadWordMajorant b
  let guard := terminalSuffixWordGates c d advice ports 1
  let selector := terminalSelectorGateMajorant b
    (terminalSuffixWordGates c d advice ports (terminalSelectorWordMajorant b))
  let tape := terminalSuffixWordGates c d advice ports b
  terminalQuadGateMajorant b guard form selector tape

theorem eval_terminalSuffixGateMajorant (levels c d Y : ℕ) (b layout wired fair form : Polynomial ℕ) :
    (terminalSuffixGateMajorant levels c d b layout wired fair form).eval Y =
      terminalSuffixGateMajorant levels c d (b.eval Y) (layout.eval Y) (wired.eval Y) (fair.eval Y) (form.eval Y) := by
  simp only [terminalSuffixGateMajorant, eval_terminalSuffixAdviceMajorant, eval_terminalSuffixWordGates,
    eval_terminalSelectorGateMajorant, eval_terminalSelectorWordMajorant, eval_terminalQuadGateMajorant,
    orderQuadWordMajorant, eval_add, eval_mul, eval_natCast, eval_ofNat, eval_one, Nat.cast_id]

/-- Every fitted live suffix circuit is covered by the common majorant. -/
theorem terminalSuffixReadCost_le_gateMajorant
    (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    {U V Q capacity c d formCost : ℕ} {b layout wired fair form : ℕ}
    (hu : U ≤ b) (hv : V ≤ b) (hq : Q ≤ b)
    (hDesc : C.pairing.descriptionLength (C.groupIndex I) ≤ b)
    (hGroup : ∀ s, C.pairing.elementLength s (C.groupIndex I) ≤ b)
    (hScalar : C.pairing.scalarLength (C.groupIndex I) ≤ b)
    (hGate : C.pairing.gateBound (C.groupIndex I) ≤ b)
    (hEll : C.scalarTapeWidth I ≤ b) (hSide : C.matrixSide I ≤ b)
    (hLayout : (TerminalLayoutAdviceEncoding (terminalLayoutAdvice C I hk)).length ≤ layout)
    (hWired : C.terminalWiringInputWidth I ≤ wired) (hFair : capacity ≤ fair)
    (hForm : formCost ≤ form) :
    let F := C.pairing
    let κ := C.groupIndex I
    let ell := C.scalarTapeWidth I
    let reader := terminalSuffixReadCost C I hk U V Q capacity c d
    let selector := reader (terminalSelectorWordWidth F κ ell)
    terminalQuadGateBound F κ U V Q ell (reader 1) formCost
      (terminalSelectorColumnCost F κ ell selector selector selector) (reader ell) ≤
      terminalSuffixGateMajorant C.levels c d b layout wired fair form := by
  intro F κ ell reader selector
  let common := wired + C.levels * b
  let advice := terminalSuffixAdviceMajorant layout wired common b (3 * b) b b b b fair
  let ports := common + orderQuadWordMajorant b
  have hCommon : C.terminalWiringInputWidth I + C.levels * F.descriptionLength κ ≤ common :=
    Nat.add_le_add hWired (Nat.mul_le_mul_left _ hDesc)
  have hAdvice : terminalSuffixCompilerAdviceBound C I hk U V Q capacity ≤ advice := by
    have hGroupTotal : F.descriptionLength κ + F.elementLength .one κ + F.elementLength .two κ ≤ 3 * b := by
      have h₁ := hGroup .one
      have h₂ := hGroup .two
      change F.descriptionLength κ ≤ b at hDesc
      change F.elementLength .one κ ≤ b at h₁
      change F.elementLength .two κ ≤ b at h₂
      omega
    dsimp only [terminalSuffixCompilerAdviceBound, advice, terminalSuffixAdviceMajorant]
    gcongr
  have hPorts : terminalSuffixSourceWidth C I U V Q ≤ ports := by
    have width := terminalQuadResultWidth_le_majorant F hu hv hq hDesc hGroup
    exact Nat.add_le_add hCommon (Nat.le_of_add_le_add_left width)
  have hRead {m m' : ℕ} (hle : m ≤ m') : reader m ≤ terminalSuffixWordGates c d advice ports m' :=
    terminalSuffixWordGates_mono le_rfl le_rfl hAdvice hPorts hle
  have hSelect : terminalSelectorColumnCost F κ ell selector selector selector ≤ terminalSelectorGateMajorant b
      (terminalSuffixWordGates c d advice ports (terminalSelectorWordMajorant b)) :=
    terminalSelectorColumnCost_le_majorant F hEll hScalar hGate hGroup
      (hRead (terminalSelectorWordWidth_le_majorant F hEll hGroup))
  apply (terminalQuadGateBound_le_majorant F hu hv hq hEll hDesc hGroup hScalar hGate).trans
  have hGuard := hRead (le_refl 1)
  have hTape := hRead hEll
  dsimp only [terminalSuffixGateMajorant, terminalQuadGateMajorant]
  change _ ≤ terminalQuadGateMajorant b (terminalSuffixWordGates c d advice ports 1) form
    (terminalSelectorGateMajorant b (terminalSuffixWordGates c d advice ports (terminalSelectorWordMajorant b)))
    (terminalSuffixWordGates c d advice ports b)
  dsimp only [terminalQuadGateMajorant]
  gcongr

end Obfuscation.FE1

end
