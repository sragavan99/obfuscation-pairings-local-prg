module

public import Obfuscation.Lib.FE1.TerminalPackedReadout
import Obfuscation.Lib.FE1.SelectiveViewWidth
import Obfuscation.Lib.FE1.TerminalWiringCircuit
import Obfuscation.Lib.FE1.PublicWorkDimensionBounds
import Obfuscation.Lib.FE1.PublicWorkWidthRates
import Obfuscation.Lib.FE1.SelectivePublicBounds
import Obfuscation.Lib.CircuitSize

/-!
Checks one polynomial circuit size reserve for the live packed readout. The
instruction and level capacities are fixed before the live data.
Outside Lean: cslib's `length_encProd`, Mathlib's polynomial evaluation and
monotonicity, and Lean's lengths of unary encodings.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Encoding ExpGarbling Turing.MultiTapeTM Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ}

def terminalReadoutInputWidth (C : Configuration) (I : Instance) (instructions levels : ℕ) :=
  1 + instructions + C.shares I * C.wiringWidth I +
    groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)) + C.levels * levels

private theorem adviceLength_le (S : SetupPlan C I o) (instructions levels : ℕ) :
    (terminalReadoutAdviceEncoding (terminalReadoutAdviceFor S instructions levels)).length ≤
      16 * (1 + I.security + I.messageWidth + I.functionCap + (S.issue []).layoutFrame.length +
        instructions + C.shares I + C.wiringWidth I +
        groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)) + levels + C.rootColumns I) := by
  simp only [terminalReadoutAdviceEncoding, terminalReadoutAdviceFor, shapeEncoding, FunctionalKey.layoutFrame,
    SetupPlan.issue, length_encProd, encUnary_apply, Turing.MultiTapeTM.encBits_apply, List.length_replicate]
  omega

private def terminalReadoutSizeFormula {R : Type} [Semiring R] (c d : ℕ) (advice input view : R) : R :=
  input + 2 * view + 3 * (view * ((c : R) * (4 * advice + 2 * view + input + 4) ^ d + 2))

private theorem eval_terminalReadoutSizeFormula (c d y : ℕ) (advice input view : Polynomial ℕ) :
    (terminalReadoutSizeFormula c d advice input view).eval y =
      terminalReadoutSizeFormula c d (advice.eval y) (input.eval y) (view.eval y) := by
  simp only [terminalReadoutSizeFormula, eval_add, eval_mul, eval_natCast, eval_ofNat, eval_pow, Nat.cast_id]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem exists_terminalPackedReadoutReserve (C : Configuration) (valid : C.Valid)
    (viewWidth insWidth levelWidth : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      let Y := I.innerY C.generator C.compression C.constants
      ∀ {o : ℕ} (_f : BoundedCircuit I.functionCap I.messageWidth o) (S : SetupPlan C I o),
        let ins := insWidth.eval Y
        ∀ levels : ℕ, levels ≤ levelWidth.eval Y →
        let n := terminalReadoutInputWidth C I ins levels
        ∃ D : def_circuit n (viewWidth.eval Y), circuitSize D ≤ reserve.eval Y ∧
          ∀ bits, evalCircuit D bits = Cslib.BitString.ofList (viewWidth.eval Y)
            (terminalPackedReadout C (terminalReadoutAdviceFor S ins levels, List.ofFn bits)) := by
  by_cases h : ∃ I, C.ValidInstance I
  · obtain ⟨witness, shape₀⟩ := h
    have hc := shape₀.2.2.2.2.2.1
    have floor := shape₀.2.2.2.2.2.2.1
    have hH := shape₀.2.2.2.2.2.2.2
    obtain ⟨r, dr, roots⟩ := exists_rootColumns_monomial valid hc floor hH
    obtain ⟨du, units⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor valid.2.2.1
    obtain ⟨u, _, hUnits⟩ := units C.constants.functionRootDegree hH
    obtain ⟨wire, compileWire⟩ := exists_terminalWiringCompiler C valid
    obtain ⟨c, d, compileRead⟩ := exists_terminalMachineCircuits (terminalPackedReadout_polyTime C valid)
    let U : Polynomial ℕ := monomial du u
    let root : Polynomial ℕ := monomial dr r
    let matrix : Polynomial ℕ := 2 * U ^ 2
    let size : Polynomial ℕ := Polynomial.X
    let H := C.constants.functionRootDegree
    let L : Polynomial ℕ := monomial (2 * (3 * H + 1)) 22000
    let advice : Polynomial ℕ := 16 * (1 + size + size + size ^ (2 * H) + L + insWidth + U + wire + matrix + levelWidth + root)
    let input : Polynomial ℕ := 1 + insWidth + wire + matrix + Polynomial.C C.levels * levelWidth
    refine ⟨terminalReadoutSizeFormula c d advice input viewWidth, fun I shape => ?_⟩
    intro Y o f S ins levels hLevels n
    obtain ⟨W, hW, _⟩ := compileWire I shape
    have wiringPort : C.shares I * C.wiringWidth I ≤ wire.eval Y := by
      rw [circuitSize_eq_ports_add_gateCost] at hW
      have hP : C.shares I * C.wiringWidth I ≤ C.terminalWiringInputWidth I := Nat.le_add_right _ _
      exact hP.trans ((show C.terminalWiringInputWidth I ≤ _ by omega).trans hW)
    have oneShare : 1 ≤ C.shares I := Nat.succ_pos (C.sharingIndex I)
    have wireBound : C.wiringWidth I ≤ wire.eval Y :=
      (show C.wiringWidth I ≤ C.shares I * C.wiringWidth I by
        simpa only [one_mul] using Nat.mul_le_mul_right (C.wiringWidth I) oneShare).trans wiringPort
    have unit : publicWorkUnit C I ≤ U.eval Y := by simpa only [U, eval_monomial] using hUnits I shape
    have shares : C.shares I ≤ U.eval Y := (le_publicWorkUnit (by simp [publicWorkUnits])).trans unit
    have hMatrix : groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)) ≤ matrix.eval Y := by
      have hPad : wB (C.scalarTapeWidth I) ≤ U.eval Y := (le_publicWorkUnit (by simp [publicWorkUnits])).trans unit
      have hTwo := ((publicWork_groupResource_le (I := I) valid).2 .two).trans unit
      simp only [matrix, pow_two, eval_mul, eval_ofNat]
      change 2 * wB (C.scalarTapeWidth I) * C.pairing.elementLength .two (C.groupIndex I) ≤ _
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hPad) hTwo).trans_eq (Nat.mul_assoc ..)
    have dim := publicWork_message_security_le C I
    have cap : I.functionCap ≤ Y ^ (2 * H) := by
      refine (publicWork_cap_le C I shape).trans ?_
      rw [Nat.mul_comm 2 H, pow_mul]
      exact Nat.pow_le_pow_left (publicWork_matrixSide_le C I shape) 2
    have layout : (S.issue []).layoutFrame.length ≤ L.eval Y := by
      simpa only [L, eval_monomial] using layoutFrame_monomial shape f (S.issue [])
    have hRoot : C.rootColumns I ≤ root.eval Y := by simpa only [root, eval_monomial] using roots I shape
    have hA : (terminalReadoutAdviceEncoding (terminalReadoutAdviceFor S ins levels)).length ≤ advice.eval Y := by
      refine (adviceLength_le S ins levels).trans ?_
      simp only [advice, size, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one, eval_X]
      gcongr <;> first | exact dim.1 | exact dim.2
    have hN : n ≤ input.eval Y := by
      simp only [n, terminalReadoutInputWidth, input, eval_add, eval_mul, eval_one, eval_C]
      gcongr
    obtain ⟨D, hD, hEval⟩ := compileRead (terminalReadoutAdviceFor S ins levels) n (viewWidth.eval Y)
    refine ⟨D, ?_, hEval⟩
    rw [eval_terminalReadoutSizeFormula]
    refine (circuitSize_le_of_gateCount D hD).trans ?_
    unfold terminalReadoutSizeFormula
    simp only [Nat.cast_id]
    gcongr
  · exact ⟨0, fun I shape => (h ⟨I, shape⟩).elim⟩

end Obfuscation.FE1.PublicWorkNetwork

end
