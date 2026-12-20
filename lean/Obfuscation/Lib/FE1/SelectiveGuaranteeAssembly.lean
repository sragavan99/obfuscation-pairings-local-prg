module

public import Obfuscation.Defs.FE1.SelectiveSecurity
public import Obfuscation.Lib.FE1.SelectiveTestAssembly
import Obfuscation.Lib.FE1.SelectiveShareReserve
import Obfuscation.Lib.FE1.SelectiveReserveFloor
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
Outside Lean: Mathlib's `Polynomial.eval_add` and natural number arithmetic.
Checks how the uniformly bounded terminal and pairing reductions give the
native selective guarantee with one reserve fixed before the instance.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal Cslib.Probability.PMF

/-- A bounded terminal test works on every supported index tuple and every slot array. -/
def NativeTerminalReductions (C : Configuration) (valid : C.Valid)
    (viewWidth terminalReserve : Polynomial ℕ) : Prop :=
  ∀ I, C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let counts := C.securityCounts I (C.levels_pos valid)
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    ∀ (t : ℕ) {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
      (D : def_circuit (viewWidth.eval Y) 1), def_test t D →
    ∃ A : ShareTerminal (C.nativeGenerator I).indexWidth (C.shares I) (C.matrixTypes I) (C.matrixSide I),
      A.HasSizeOnSupport (C.nativeGenerator I).indexLaw (t + terminalReserve.eval Y) ∧
      ∀ indices ∈ (orderIndexLaw C I).support, ∀ slots,
        dist (A.coinLaw.map (A.accept indices slots))
          (testGame D (orderTerminalKernel f x (C.levels_pos valid) indices slots)) ≤
          (((counts.fieldOperationBound : ℝ≥0) * δ : ℝ≥0) : ℝ)

/-- Every order and garbling comparison uses the same fixed pairing reserve. -/
def NativePairingReductions (C : Configuration) (valid : C.Valid)
    (viewWidth pairingReserve : Polynomial ℕ) : Prop :=
  ∀ I, C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let hk := C.levels_pos valid
    let counts := C.securityCounts I hk
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    ∀ (t : ℕ) (epsP : ℝ≥0),
      Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + pairingReserve.eval Y) epsP →
      ∀ {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x₀ x₁ : def_bits I.messageWidth)
        (D : def_circuit (viewWidth.eval Y) 1), def_test t D →
        let comparisonError := epsP + 2 * (counts.fieldOperationBound : ℝ≥0) * δ
        (∀ (b : Bool) indices, indices ∈ (orderIndexLaw C I).support → ∀ wirings : C.CompiledWirings I,
          C.wiringsFromIndices I indices = some wirings →
            (publicPlan C I (C.rows I wirings) hk).OrderComparisonBounds
              f (if b then x₁ else x₀) hk indices D comparisonError δ) ∧
        (∀ indices ∈ (orderIndexLaw C I).support, ∀ u : Fin (C.shares I),
          ∀ S : SetupPlan C I o, C.wiringsFromIndices I indices = some S.wirings →
          S.plan = publicPlan C I (C.rows I S.wirings) S.hk →
          selectedLayout (C.gridLog I) f.val = some S.layout →
          sharingForLayout (C.formulaBound I) S.layout = some S.sharing →
          S.GarblingComparisonBounds u x₀ x₁ D comparisonError)

/-- Assemble the final native guarantee from the two builders with polynomial overhead. -/
theorem exists_nativeSelectiveGuarantee (C : Configuration) (valid : C.Valid)
    (viewWidth terminalReserve pairingReserve : Polynomial ℕ)
    (viewFits : ∀ I, C.ValidInstance I → NativeViewFits C I
      (viewWidth.eval (I.innerY C.generator C.compression C.constants)))
    (terminalReductions : NativeTerminalReductions C valid viewWidth terminalReserve)
    (pairingReductions : NativePairingReductions C valid viewWidth pairingReserve) :
    ∃ reserve : Polynomial ℕ,
      NativeSelectiveGuarantee C valid viewWidth reserve SecurityCounts.sharpError := by
  obtain ⟨floor, hFloor⟩ := exists_selectiveReserveFloor C valid
  obtain ⟨preparation, hPreparation⟩ := exists_nativeSharePreparation C valid
  refine ⟨floor + terminalReserve + preparation + pairingReserve, fun I shape => ?_⟩
  intro Y W counts width reserve
  have reserve_eq : reserve = floor.eval Y + terminalReserve.eval Y + preparation.eval Y + pairingReserve.eval Y :=
    by simp only [reserve, Polynomial.eval_add]
  have reserve_floor : floor.eval Y ≤ reserve := by rw [reserve_eq]; omega
  refine ⟨(hFloor I shape).trans reserve_floor, ?_⟩
  intro t theta epsS epsP _ _ _ sprg bilateral o f x₀ x₁ same D hD
  obtain ⟨g, hmean, hsecure⟩ := sprg
  have hBilateral : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1
      (t + pairingReserve.eval Y) epsP := by
    intro A hA
    apply bilateral A
    exact hA.trans (Nat.add_le_add_left (by rw [reserve_eq]; omega) t)
  obtain ⟨order, garbling⟩ := pairingReductions I shape t epsP hBilateral f x₀ x₁ D hD
  let message (b : Bool) := if b then x₁ else x₀
  choose A size approx using fun b : Bool => terminalReductions I shape t f (message b) D hD
  obtain ⟨seedSize, prepare, hPrep⟩ := hPreparation I shape
  have capFits : t + terminalReserve.eval Y + sharePreparationSize seedSize 1 (C.nativeGenerator I).indexWidth
      (C.matrixTypes I) (C.matrixSide I) (SPRG.outputLength (C.nativeLength I) C.generator.stretch) ≤ t + reserve := by
    rw [reserve_eq]
    have hp : preparation.eval Y = preparation.eval (I.innerY C.generator C.compression C.constants) := rfl
    rw [← hp] at hPrep
    exact (Nat.add_le_add_left hPrep _).trans (by omega)
  exact nativeSelectiveAdv_of_reductions valid shape f x₀ x₁ D (viewFits I shape)
    (t + terminalReserve.eval Y) seedSize (t + reserve) theta epsS epsP g hmean hsecure A size prepare capFits
    order approx (nativeSwitchedAdv_of_garbling valid shape f x₀ x₁ same D _ garbling)

end Obfuscation.FE1

end
