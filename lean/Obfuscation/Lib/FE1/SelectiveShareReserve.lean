module

public import Obfuscation.Lib.FE1.SharePreparation
public import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.PublicWorkUnits
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
Outside Lean: cslib-frontier's `ComputableInPolyTime.polyBounded`,
`PolyBounded.comp`, `PolyBounded.add`, `PolyBounded.mul`, `PolyBounded.pow`,
`PolyBounded.exists_polynomial`, and Mathlib's `Nat.floor_le_of_le`,
`Nat.le_ceil`, and `Real.rpow_le_rpow_of_exponent_le`.
Checks one polynomial in Y bounding the share-switch circuit overhead,
including the index and the full SPRG challenge input port list.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Turing.MultiTapeTM

private theorem nativeLength_polyBounded (C : Configuration) :
    PolyBounded (fun s : { I // C.ValidInstance I } => s.val.innerY C.generator C.compression C.constants)
      (fun s => C.nativeLength s.val) :=
  ((PolyBounded.self
    (size := fun s : { I // C.ValidInstance I } => s.val.innerY C.generator C.compression C.constants)).pow
    C.constants.functionRootDegree).mono fun s =>
      (publicWork_nativeLength_le_matrixSide C s.val).trans (publicWork_matrixSide_le C s.val s.property)

/-- The index sampler's uniform printer bounds the number of index ports. -/
theorem nativeIndexWidth_polyBounded (C : Configuration) (valid : C.Valid) :
    PolyBounded (fun s : { I // C.ValidInstance I } => s.val.innerY C.generator C.compression C.constants)
      (fun s => (C.nativeGenerator s.val).indexWidth) := by
  have hw : PolyBounded (fun m : ℕ => m) (fun m => (C.generator.atLength m).indexWidth) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (SPRG.computable_indexWidth valid.1.2.2.2.1).polyBounded
  exact hw.comp (nativeLength_polyBounded C)

/-- The full challenge width is polynomial even though only its first grid bits are used. -/
theorem nativeOutputLength_polyBounded (C : Configuration) :
    PolyBounded (fun s : { I // C.ValidInstance I } => s.val.innerY C.generator C.compression C.constants)
      (fun s => SPRG.outputLength (C.nativeLength s.val) C.generator.stretch) := by
  refine ((nativeLength_polyBounded C).pow ⌈1 + C.generator.stretch⌉₊).mono fun s => ?_
  unfold SPRG.outputLength
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast C.nativeLength_pos s.val) (Nat.le_ceil _)

/-- One reserve bounds the preparation circuit for every selected column and every tape. -/
theorem exists_nativeSharePreparation (C : Configuration) (valid : C.Valid) :
    ∃ reserve : Polynomial ℕ, ∀ I (shape : C.ValidInstance I),
      ∃ seedSize : ℕ,
        SharePreparationFitsOnSupport (types := C.matrixTypes I) (C.nativeGenerator I)
          (C.matrixFits I shape) (C.seedFits I valid) seedSize ∧
        sharePreparationSize seedSize 1 (C.nativeGenerator I).indexWidth (C.matrixTypes I) (C.matrixSide I)
          (SPRG.outputLength (C.nativeLength I) C.generator.stretch) ≤
          reserve.eval (I.innerY C.generator C.compression C.constants) := by
  let Shape := { I // C.ValidInstance I }
  let Y (s : Shape) := s.val.innerY C.generator C.compression C.constants
  by_cases hShape : Nonempty Shape
  · obtain ⟨w⟩ := hShape
    obtain ⟨degree, hUnits⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1
      w.property.2.2.2.2.2.1 w.property.2.2.2.2.2.2.1 valid.2.2.1
    obtain ⟨coefficient, _, hUnit⟩ := hUnits C.constants.functionRootDegree w.property.2.2.2.2.2.2.2
    obtain ⟨a, d, hColumn⟩ := SPRGPreparation.exists_columnCircuit C.generator valid.1 C.constants.tapeExponent
    let M (s : Shape) := C.matrixSide s.val
    let types (s : Shape) := C.matrixTypes s.val
    let cost (s : Shape) := a * (C.nativeLength s.val + M s + 1) ^ d
    let seeds (s : Shape) := (types s * (M s * M s)) * (cost s + 2)
    let constant (n : ℕ) : PolyBounded Y (fun _ => n) := PolyBounded.const n
    have hM : PolyBounded Y M := ((PolyBounded.self (size := Y)).pow C.constants.functionRootDegree).mono
      fun s => publicWork_matrixSide_le C s.val s.property
    have hType : PolyBounded Y types := ((constant coefficient).mul ((PolyBounded.self (size := Y)).pow degree)).mono
      fun s => (le_publicWorkUnit (by simp [types, publicWorkUnits])).trans (hUnit s.val s.property)
    have hDimensions := ((nativeLength_polyBounded C).add hM).add (constant 1)
    have hCost : PolyBounded Y cost := (constant a).mul (hDimensions.pow d)
    have hSeeds : PolyBounded Y seeds := (hType.mul (hM.mul hM)).mul (hCost.add (constant 2))
    have hOverhead : PolyBounded Y (fun s => sharePreparationSize (seeds s) 1 (C.nativeGenerator s.val).indexWidth
        (types s) (M s) (SPRG.outputLength (C.nativeLength s.val) C.generator.stretch)) := by
      simp only [sharePreparationSize, one_mul]
      exact ((hSeeds.add ((nativeIndexWidth_polyBounded C valid).add ((hType.mul hM).mul hM))).add
        (nativeOutputLength_polyBounded C))
    obtain ⟨reserve, hReserve⟩ := hOverhead.exists_polynomial
    refine ⟨reserve, fun I shape => ?_⟩
    have tapeFits : (C.nativeGenerator I).TapeFits C.constants.tapeExponent :=
      (C.nativeGenerator I).tapeFits_of_seedCosts (valid.1.2.2.1 _ (C.nativeLength_pos I)).2.2 valid.2.2.2
    obtain ⟨run, hRun, hEval⟩ := hColumn (C.nativeLength I) (C.matrixSide I) (C.nativeLength_pos I)
      (C.matrixFits I shape) tapeFits
    exact ⟨seeds ⟨I, shape⟩, sharePreparationFitsOnSupport_of_columns (C.nativeGenerator I) (C.matrixFits I shape)
      tapeFits.2.1 _ run hRun hEval, hReserve ⟨I, shape⟩⟩
  · exact ⟨0, fun I shape => False.elim (hShape ⟨⟨I, shape⟩⟩)⟩

end Obfuscation.FE1

end
