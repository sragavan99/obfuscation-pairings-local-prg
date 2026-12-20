module

public import Obfuscation.Lib.FE1.SelectiveShareReserve
import Obfuscation.Lib.FE1.PublicWorkDimensionBounds
import Obfuscation.Lib.FE1.PublicWorkUnits
import Obfuscation.Lib.SPRG.TapePrefixCircuits

/-!
Outside Lean: cslib's `Circuit.eval_mapInputs`, `Circuit.eval_comapOutputs`,
`Circuit.eval_append`, and `Circuit.eval_wiring`; cslib-frontier's
`Circuit.eval_pi`, `BitString.blocksEquiv_symm_apply`, and `PolyBounded`
composition laws; Mathlib's finite sums and product indices.
Checks live wiring compilation for the PRG terminal, retaining the full slot array.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM

variable {C : Configuration} {I : Instance}

abbrev Configuration.terminalIndexInputWidth (C : Configuration) (I : Instance) : ℕ :=
  shareTerminalInputWidth (C.nativeGenerator I).indexWidth (C.shares I) (C.matrixTypes I) (C.matrixSide I)

abbrev Configuration.terminalWiringInputWidth (C : Configuration) (I : Instance) : ℕ :=
  shareTerminalInputWidth (C.wiringWidth I) (C.shares I) (C.matrixTypes I) (C.matrixSide I)

/-- The live compiled wiring and slot array use the block order of the raw terminal input. -/
abbrev encodeWiredTerminalInput (wirings : C.CompiledWirings I)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) :
    def_bits (C.terminalWiringInputWidth I) := encodeShareTerminalInput wirings slots

abbrev slotInputWidth (C : Configuration) (I : Instance) : ℕ :=
  C.shares I * (C.matrixTypes I * (C.matrixSide I * C.matrixSide I))

def terminalWiringBit (compiler : def_circuit (C.nativeGenerator I).indexWidth (C.wiringWidth I))
    (i : Fin (C.shares I * C.wiringWidth I)) : def_circuit (C.terminalIndexInputWidth I) 1 :=
  let ix := finProdFinEquiv.symm i
  let mapped := compiler.mapInputs (fun j => Fin.castAdd (slotInputWidth C I) (finProdFinEquiv (ix.1, j)))
  mapped.comapOutputs (fun _ => ix.2)

/-- Compile every live index and copy the actual slots through their own ports. -/
def terminalWiringCircuit (compiler : def_circuit (C.nativeGenerator I).indexWidth (C.wiringWidth I)) :
    def_circuit (C.terminalIndexInputWidth I) (C.terminalWiringInputWidth I) :=
  (Circuit.pi (terminalWiringBit compiler)).append
    (Circuit.wiring Boolean.signature (Fin.natAdd (C.shares I * (C.nativeGenerator I).indexWidth)))

/-- Each block of the circuit output is the compile of the corresponding raw index. -/
theorem eval_terminalWiringCircuit (compiler : def_circuit (C.nativeGenerator I).indexWidth (C.wiringWidth I))
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) :
    evalCircuit (terminalWiringCircuit compiler) (encodeShareTerminalInput indices slots) =
      encodeWiredTerminalInput (fun share => evalCircuit compiler (indices share)) slots := by
  let ix := BitString.blocksEquiv.symm indices
  let cols := BitString.blocksEquiv.symm fun share => encodeSlotColumns (slots share)
  change evalCircuit (terminalWiringCircuit compiler) (bitsAppend ix cols) =
    bitsAppend (BitString.blocksEquiv.symm fun share => evalCircuit compiler (indices share)) cols
  simp only [terminalWiringCircuit, evalCircuit, Circuit.eval_append, Circuit.eval_wiring, bitsAppend]
  congr 1
  · funext i
    simp only [Circuit.eval_pi, terminalWiringBit, Circuit.eval_comapOutputs, Circuit.eval_mapInputs,
      Function.comp_def, Fin.append_left, ix, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  · exact funext (Fin.append_right ix cols)

private theorem circuitSize_terminalWiringCircuit_le
    (compiler : def_circuit (C.nativeGenerator I).indexWidth (C.wiringWidth I)) :
    circuitSize (terminalWiringCircuit compiler) ≤ C.terminalIndexInputWidth I +
      2 * C.terminalWiringInputWidth I + C.shares I * C.wiringWidth I * circuitSize compiler := by
  rw [circuitSize_eq_ports_add_gateCost]
  simp only [terminalWiringCircuit, terminalWiringBit, circuitGateCost_append, circuitGateCost_wiring, Nat.add_zero,
    circuitGateCost_pi, circuitGateCost_comapOutputs, circuitGateCost_mapInputs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (circuitGateCost_le_circuitSize compiler)) _

/-- A single polynomial bounds the live-index-to-live-wiring compilation circuit. -/
theorem exists_terminalWiringCompiler (C : Configuration) (valid : C.Valid) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      ∃ compiler : def_circuit (C.terminalIndexInputWidth I) (C.terminalWiringInputWidth I),
        circuitSize compiler ≤ reserve.eval (I.innerY C.generator C.compression C.constants) ∧
        ∀ (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth),
          (∀ u, indices u ∈ (C.nativeGenerator I).indexLaw.support) →
          ∀ wirings, C.wiringsFromIndices I indices = some wirings →
            ∀ slots, evalCircuit compiler (encodeShareTerminalInput indices slots) =
              encodeWiredTerminalInput wirings slots := by
  let Shape := { I // C.ValidInstance I }
  let Y (s : Shape) := s.val.innerY C.generator C.compression C.constants
  by_cases hShape : Nonempty Shape
  · obtain ⟨w⟩ := hShape
    obtain ⟨compile⟩ := SPRG.exists_tapePrefixCircuits C.generator valid.1 C.constants.tapeExponent
    obtain ⟨c, d, hCompile⟩ := compile.compile_sizeBound valid.1.2.2.2.1
    obtain ⟨degree, hUnits⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1
      w.property.2.2.2.2.2.1 w.property.2.2.2.2.2.2.1 valid.2.2.1
    obtain ⟨coefficient, _, hUnit⟩ := hUnits C.constants.functionRootDegree w.property.2.2.2.2.2.2.2
    let P (s : Shape) := c * (C.nativeLength s.val + C.matrixSide s.val + 1) ^ d
    let shares (s : Shape) := C.shares s.val
    let wiring (s : Shape) := C.wiringWidth s.val
    let constant (n : ℕ) : PolyBounded Y (fun _ => n) := PolyBounded.const n
    have hPub : PolyBounded Y (fun s => publicWorkUnit C s.val) :=
      ((constant coefficient).mul ((PolyBounded.self (size := Y)).pow degree)).mono fun s => hUnit s.val s.property
    have hM : PolyBounded Y (fun s => C.matrixSide s.val) :=
      ((PolyBounded.self (size := Y)).pow C.constants.functionRootDegree).mono fun s =>
        publicWork_matrixSide_le C s.val s.property
    have hm : PolyBounded Y (fun s => C.nativeLength s.val) :=
      hM.mono fun s => publicWork_nativeLength_le_matrixSide C s.val
    have hWireCoeff : PolyBounded Y (fun s =>
        2 * SPRG.logLength (C.nativeLength s.val) ^ C.constants.tapeExponent +
          C.generator.arity * SPRG.logLength (C.nativeLength s.val) + 2 ^ C.generator.arity) := by
      have hLog := hPub.mono fun s => le_publicWorkUnit (C := C) (I := s.val)
        (x := SPRG.logLength (C.nativeLength s.val)) (by simp [publicWorkUnits])
      exact (((constant 2).mul (hLog.pow C.constants.tapeExponent)).add
        ((constant C.generator.arity).mul hLog)).add (constant (2 ^ C.generator.arity))
    have hShares : PolyBounded Y shares := hPub.mono fun s => le_publicWorkUnit (by simp [shares, publicWorkUnits])
    have hShareWire : PolyBounded Y (fun s => shares s * wiring s) :=
      ((hShares.mul hWireCoeff).mul (hM.mul hm)).mono fun s => publicWork_wiringWidth_le C s.val
    have hSlots : PolyBounded Y (slotInputWidth C ∘ Subtype.val) :=
      hShares.mul ((hPub.mono fun s => le_publicWorkUnit (by simp [publicWorkUnits])).mul (hM.mul hM))
    have hIdx : PolyBounded Y (fun s => C.terminalIndexInputWidth s.val) :=
      (hShares.mul (nativeIndexWidth_polyBounded C valid)).add hSlots
    have hWiring : PolyBounded Y (fun s => C.terminalWiringInputWidth s.val) := hShareWire.add hSlots
    have hP : PolyBounded Y P := (constant c).mul (((hm.add hM).add (constant 1)).pow d)
    have hCost : PolyBounded Y (fun s => C.terminalIndexInputWidth s.val +
        2 * C.terminalWiringInputWidth s.val + shares s * wiring s * P s) :=
      (hIdx.add ((constant 2).mul hWiring)).add (hShareWire.mul hP)
    obtain ⟨reserve, hReserve⟩ := hCost.exists_polynomial
    refine ⟨reserve, fun I shape => ?_⟩
    let localCompiler := compile.compile (C.nativeLength I) (C.matrixSide I)
    refine ⟨terminalWiringCircuit localCompiler, ?_, ?_⟩
    · refine (circuitSize_terminalWiringCircuit_le localCompiler).trans ?_
      refine le_trans ?_ (hReserve ⟨I, shape⟩)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hCompile _ _)) _
    · intro indices support wirings hw slots
      have fit := C.matrixFits I shape
      rw [Configuration.wiringsFromIndices, dite_eq_left fit] at hw
      rw [← Option.some.inj hw, eval_terminalWiringCircuit]
      have h : (fun share => evalCircuit localCompiler (indices share)) =
          fun share => (C.nativeGenerator I).tapeWiring C.generator.arity C.constants.tapeExponent (indices share) fit :=
        funext fun share => compile.compileCorrect _ _ (C.nativeLength_pos I) fit (indices share) (support share)
      rw [h]
  · exact ⟨0, fun I shape => False.elim (hShape ⟨⟨I, shape⟩⟩)⟩

end Obfuscation.FE1

end
