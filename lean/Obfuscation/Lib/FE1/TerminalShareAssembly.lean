module

public import Obfuscation.Lib.FE1.TerminalPaddedLaw
public import Obfuscation.Lib.FE1.TerminalWiringCircuit
public import Obfuscation.Lib.FE1.SelectiveGuaranteeAssembly
import Obfuscation.Lib.FE1.SchemeSetupFacts
import Obfuscation.Lib.FE1.PublicWorkSetup

/-!
Outside Lean: Mathlib's `Polynomial.eval_add` and `PMF.map_comp`;
cslib's `Circuit.eval_comp`; cslib-frontier's `PMF.dist_map_le`.
Checks the native SPRG terminal reduction from the live wiring compiler,
the bounded terminal view evaluator, and the independent fair tape law.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Circuits
open scoped NNReal Cslib.Probability.PMF

/-- The image of the supported raw indices under the live wiring compiler. -/
def Configuration.TerminalWiringSupported (C : Configuration) (I : Instance) (wirings : C.CompiledWirings I) : Prop :=
  ∃ indices ∈ (orderIndexLaw C I).support, C.wiringsFromIndices I indices = some wirings

/-- The terminal view circuit acts on supported compiled wirings and every full slot array. -/
def NativeWiredTerminalCompiler (C : Configuration) (viewWidth reserve : Polynomial ℕ) : Prop :=
  ∀ I, C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    ∀ {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
      (seed : SetupPlan C I o),
      selectedLayout (C.gridLog I) f.val = some seed.layout →
      sharingForLayout (C.formulaBound I) seed.layout = some seed.sharing →
      ∀ coin ∈ (terminalPaddedCoinLaw C I seed.hk).support,
        ∃ Q : def_circuit (C.terminalWiringInputWidth I) (viewWidth.eval Y),
          circuitSize Q ≤ reserve.eval Y ∧
          ∀ wirings, C.TerminalWiringSupported I wirings → ∀ slots,
            evalCircuit Q (encodeWiredTerminalInput wirings slots) = seed.terminalPaddedView x wirings slots coin

set_option maxHeartbeats 1300000 in
theorem exists_nativeTerminalReductions_of_compiler (C : Configuration) (valid : C.Valid)
    (viewWidth computeReserve : Polynomial ℕ)
    (compileView : NativeWiredTerminalCompiler C viewWidth computeReserve) :
    ∃ reserve : Polynomial ℕ, NativeTerminalReductions C valid viewWidth reserve := by
  obtain ⟨wiringReserve, compileWiring⟩ := exists_terminalWiringCompiler C valid
  refine ⟨wiringReserve + computeReserve, ?_⟩
  intro I shape Y counts δ t o f x D hD
  obtain ⟨seed, hSeed⟩ := prepareSetup_some valid shape f []
  obtain ⟨hLayout, hSharing⟩ := prepared_layout_sharing_eq f [] hSeed
  obtain ⟨wire, hWireSize, hWire⟩ := compileWiring I shape
  let accept (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
      (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I))
      (coin : TerminalPaddedCoin C I seed.hk) :=
    (C.wiringsFromIndices I indices).elim false fun wirings =>
      evalCircuit D (seed.terminalPaddedView x wirings slots coin) 0
  let A : ShareTerminal (C.nativeGenerator I).indexWidth (C.shares I) (C.matrixTypes I) (C.matrixSide I) :=
    ⟨TerminalPaddedCoin C I seed.hk, terminalPaddedCoinLaw C I seed.hk, accept⟩
  refine ⟨A, ?_, ?_⟩
  · intro coin hCoin
    obtain ⟨view, hViewSize, hView⟩ := compileView I shape f x seed hLayout hSharing coin hCoin
    let combined := D.comp (view.comp wire)
    refine ⟨combined, ?_, ?_⟩
    · unfold def_test
      rw [Polynomial.eval_add]
      have h := (circuitSize_comp_le D (view.comp wire)).trans
        (Nat.add_le_add_left (circuitSize_comp_le view wire) (circuitSize D))
      change circuitSize D ≤ t at hD
      change circuitSize wire ≤ wiringReserve.eval Y at hWireSize
      change circuitSize view ≤ computeReserve.eval Y at hViewSize
      exact h.trans (by omega)
    · intro indices support slots
      obtain ⟨wirings, hw⟩ := C.wiringsFromIndices_some I shape indices
      simp only [combined, evalCircuit, Circuit.eval_comp]
      change evalCircuit D (evalCircuit view (evalCircuit wire (encodeShareTerminalInput indices slots))) 0 =
        accept indices slots coin
      have hIndex : indices ∈ (orderIndexLaw C I).support :=
        (PMF.mem_support_pi_iff _ _).mpr support
      rw [hWire indices support wirings hw slots, hView wirings ⟨indices, hIndex, hw⟩ slots]
      simp only [accept, hw, Option.elim_some]
  · intro indices hIndices slots
    obtain ⟨wirings, hw⟩ := C.wiringsFromIndices_some I shape indices
    have h := seed.terminalPaddedView_dist (n := viewWidth.eval Y) valid shape f x hLayout hSharing indices hIndices wirings hw slots
    have hMap := (PMF.dist_map_le _ _ (fun view => evalCircuit D view 0)).trans h
    simp only [PMF.map_comp] at hMap
    change dist ((terminalPaddedCoinLaw C I seed.hk).map (accept indices slots))
      (testGame D (orderTerminalKernel f x seed.hk indices slots)) ≤ _
    simp only [accept, hw, Option.elim_some, testGame, NNReal.coe_mul, NNReal.coe_natCast]
    exact hMap

end Obfuscation.FE1

end
