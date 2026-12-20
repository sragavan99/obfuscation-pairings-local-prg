module

public import Obfuscation.Lib.FE1.TerminalSweepAssembly
public import Obfuscation.Lib.FE1.OrderSuffixSize
import Obfuscation.Lib.CircuitSize
import Obfuscation.Lib.FE1.TerminalInstructionReserve
import Obfuscation.Lib.FE1.TerminalQuadMajorant

/-!
Checks the uniform circuit size bound for the composed live terminal view evaluator.
The input and output ports, constant description wires, level transitions,
instruction word, root matrix, and final view readout are included.
Outside Lean: Mathlib's polynomial evaluation and arithmetic monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling PublicWorkNetwork Polynomial
open scoped Cslib.Probability.PMF

private def terminalCompilerSize {R : Type} [Semiring R] (levels later : ℕ)
    (wired view dims ins matrix read root suffix : R) : R :=
  let sweep := ((2 ^ later : ℕ) : R) * (root + suffix + 5)
  wired + 2 * view + 3 * ((levels : R) * dims + (sweep + ins + matrix + (levels : R) * sweep + read) + 2)

private theorem eval_terminalCompilerSize (Y levels later : ℕ)
    (wired view dims ins matrix read root suffix : Polynomial ℕ) :
    (terminalCompilerSize levels later wired view dims ins matrix read root suffix).eval Y =
      terminalCompilerSize levels later (wired.eval Y) (view.eval Y) (dims.eval Y) (ins.eval Y)
        (matrix.eval Y) (read.eval Y) (root.eval Y) (suffix.eval Y) := by
  simp only [terminalCompilerSize, eval_add, eval_mul, eval_natCast, eval_ofNat, Nat.cast_id]

private theorem eval_orderQuadWordMajorant (Y : ℕ) (b : Polynomial ℕ) :
    (orderQuadWordMajorant b).eval Y = orderQuadWordMajorant (b.eval Y) := by
  simp only [orderQuadWordMajorant, eval_add, eval_mul, eval_ofNat]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- One fixed reserve for wired evaluation, using the separately bounded local circuits. -/
theorem exists_nativeWiredTerminalCompiler_of_local (C : Configuration) (valid : C.Valid)
    (viewWidth dims rootGates suffixGates : Polynomial ℕ)
    (hDims : ∀ I, C.ValidInstance I → ∀ {o : ℕ} (seed : SetupPlan C I o)
      (coin : TerminalPaddedCoin C I seed.hk) (p : TerminalLiveData C I),
      SuffixGateDimensions (seed.terminalPlanOn coin p) (orderFormWidth C I)
        (dims.eval (I.innerY C.generator C.compression C.constants)))
    (transitions : ∀ I, C.ValidInstance I →
      let Y := I.innerY C.generator C.compression C.constants
      let b := dims.eval Y
      ∀ {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
        (seed : SetupPlan C I o),
        selectedLayout (C.gridLog I) f.val = some seed.layout →
        sharingForLayout (C.formulaBound I) seed.layout = some seed.sharing →
        ∀ coin ∈ (terminalPaddedCoinLaw C I seed.hk).support,
          TerminalRootComputes seed coin x b b b (rootGates.eval Y) ∧
          TerminalSuffixComputes seed coin b b b (suffixGates.eval Y)) :
    ∃ reserve, NativeWiredTerminalCompiler C viewWidth reserve := by
  obtain ⟨wire, hWire⟩ := exists_terminalWiringCompiler C valid
  obtain ⟨matrix, hMatrix⟩ := exists_terminalRootPowersReserve C valid
  obtain ⟨insWidth, insRawGates, instruction⟩ := exists_terminalInstructionCompiler C valid
  let insGates := insRawGates + 1
  obtain ⟨read, hRead⟩ := exists_terminalPackedReadoutReserve C valid viewWidth insWidth (orderQuadWordMajorant dims)
  let later := ((List.finRange C.levels).drop 1).length
  refine ⟨terminalCompilerSize C.levels later wire viewWidth dims insGates matrix read rootGates suffixGates, ?_⟩
  intro I shape Y o f x seed hLayout hSharing coin hCoin
  let b := dims.eval Y
  let width := quadViewLength C.pairing (C.groupIndex I) b b b
  let S := seed.terminalPlanOn coin
  let src := terminalLiveSource seed coin
  obtain ⟨sample, hSample⟩ := (orderIndexLaw C I).support_nonempty
  obtain ⟨wirings, hw⟩ := C.wiringsFromIndices_some I shape sample
  let first : TerminalLiveData C I := ⟨(wirings, fun _ _ _ _ => false), ⟨sample, hSample, hw⟩⟩
  have desc : C.pairing.descriptionLength (C.groupIndex I) ≤ b := (hDims I shape seed coin first).description
  have elem : ∀ s, C.pairing.elementLength s (C.groupIndex I) ≤ b := (hDims I shape seed coin first).element
  have widthBound : width ≤ (orderQuadWordMajorant dims).eval Y := by
    rw [eval_orderQuadWordMajorant]
    have h := terminalQuadResultWidth_le_majorant C.pairing (κ := C.groupIndex I)
      (u := b) (v := b) (q := b) le_rfl le_rfl le_rfl desc elem
    exact Nat.le_of_add_le_add_left h
  obtain ⟨hInsFits, hInsRaw⟩ := instruction I shape seed.hk
  have hInsRestricted : QuadComputes (fun p : TerminalLiveData C I => terminalWiringSource p.val)
      (fun p => BitString.ofList (insWidth.eval Y) (S p).plan.instructions.word) (insRawGates.eval Y) := by
    obtain ⟨code, synthesis, heval⟩ := hInsRaw
    exact ⟨code, synthesis, fun p => heval p.val⟩
  have hIns := terminalCommon_lift coin.1 (fun p : TerminalLiveData C I => p.val) hInsRestricted
  have hInsBudget : QuadComputes (terminalLiveSource seed coin)
      (fun p => BitString.ofList (insWidth.eval Y) (S p).plan.instructions.word) (insGates.eval Y) := by
    simpa only [insGates, eval_add, eval_one] using hIns
  obtain ⟨hRoot, hSuffix⟩ := transitions I shape f x seed hLayout hSharing coin hCoin
  let sweep := terminalLiveSweep seed coin x hRoot hSuffix
  obtain ⟨M, hMSize, hMEval⟩ := hMatrix I shape seed x coin.1 coin.2.1 coin.2.2.1
  have hMat := terminalCommon_matrix seed x coin M ((gateCount_le_circuitSize M).trans hMSize) hMEval
  obtain ⟨R, hRSize, hREval⟩ := hRead I shape f seed width widthBound
  let mat (p : TerminalLiveData C I) := encodeGroupMatrix C.pairing (C.groupIndex I) .two
    (coin.1 seed.rootLevel) (seed.terminalPowersOn coin x p).matrixPower
  have hWords (p : TerminalLiveData C I) (t : Fin C.levels) :
      quadViewLength C.pairing (C.groupIndex I) ((S p).plan.firstWidth t) ((S p).plan.secondWidth t)
        ((S p).plan.columns t) ≤ width := by
    have h := hDims I shape seed coin p
    exact terminalQuadViewLength_mono C.pairing (C.groupIndex I) (h.first t) (h.second t) (h.columns t)
  have hAdvice (p : TerminalLiveData C I) :
      terminalReadoutAdviceFor (S p) (insWidth.eval Y) width = terminalReadoutAdviceFor seed (insWidth.eval Y) width := rfl
  have budgeted := sweep.readout (seed.terminalLiveInstructionsCorrect coin valid shape) (fun p => hInsFits p.val) hWords
    mat hInsBudget (terminalCommon_wirings coin.1 (fun p : TerminalLiveData C I => p.val)) hMat _ hAdvice R
    ((gateCount_le_circuitSize R).trans hRSize) hREval
  have computed := budgeted.eq_output (f' := fun p =>
      seed.terminalPaddedView (n := viewWidth.eval Y) x p.val.1 p.val.2 coin) fun p =>
    (seed.terminalPaddedView_eq_live coin x p).symm
  obtain ⟨D, hDSize, hDEval⟩ := computed.exists_circuit
  have raw := (terminalCommon_computes coin.1 (fun p : TerminalLiveData C I => p.val)).via_bounded D hDSize hDEval
  obtain ⟨F, hFSize, hFEval⟩ := raw.exists_circuit
  refine ⟨F, ?_, fun wirings hSupported slots => hFEval ⟨(wirings, slots), hSupported⟩⟩
  obtain ⟨W, hW, _⟩ := hWire I shape
  have ports : C.terminalWiringInputWidth I ≤ wire.eval Y :=
    (Nat.le_add_left _ _).trans ((ports_le_circuitSize W).trans hW)
  rw [eval_terminalCompilerSize]
  refine (circuitSize_le_of_gateCount F hFSize).trans ?_
  simp only [terminalCompilerSize, Nat.cast_id, TerminalSweepComputes.terminalSweepGateBound, Nat.zero_add]
  have setup : C.levels * C.pairing.descriptionLength (C.groupIndex I) ≤ C.levels * b :=
    Nat.mul_le_mul_left _ desc
  have hSetup : C.levels * C.pairing.descriptionLength (C.groupIndex I) +
      (2 ^ later * (rootGates.eval Y + suffixGates.eval Y + 5) +
        (insGates.eval Y + (matrix.eval Y + C.levels * (2 ^ later * (rootGates.eval Y + suffixGates.eval Y + 5)))) +
       read.eval Y + 1) + 1 ≤
      C.levels * b +
        (2 ^ later * (rootGates.eval Y + suffixGates.eval Y + 5) +
          insGates.eval Y + matrix.eval Y + C.levels * (2 ^ later * (rootGates.eval Y + suffixGates.eval Y + 5)) +
          read.eval Y) + 2 := by omega
  exact Nat.add_le_add (Nat.add_le_add_right ports _) (Nat.mul_le_mul_left 3 hSetup)

end Obfuscation.FE1

end
