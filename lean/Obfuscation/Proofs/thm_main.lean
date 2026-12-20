module

public import Obfuscation.Statements.thm_main
public import Obfuscation.Proofs.lem_fe_selective
public import Obfuscation.Proofs.thm_compiler
public import Obfuscation.Proofs.thm_fe_1key
public import Obfuscation.Proofs.thm_univ
public import Obfuscation.Lib.Main.FE
public import Obfuscation.Lib.Main.Generator
public import Obfuscation.Lib.Main.Implementation
public import Obfuscation.Lib.Main.Majorants
public import Obfuscation.Lib.Main.Parameters
public import Obfuscation.Lib.Main.ParametersBounds
public import Obfuscation.Lib.Main.Security

/-!
Outside Lean: Mathlib.Order.Interval.Finset.Defs (Finset.mem_Icc).
This file proves the concrete Theorem 1, `thm:main`, for the padded FE scheme
and the [BV15] compiler. It uses the generator from `rem:prg-from-hypothesis`.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Theorem Theorem.MainProof

theorem thm_main : Statements.thm_main := by
  intro B F P c jP hB hP _ hc hjP
  let tape := B.costExponent
  obtain ⟨floor, capacity, tapeCapacity⟩ := exists_capacityFloor B c tape hB.2.1
  obtain ⟨fe⟩ := mainFEData_nonempty thm_fe_1key B P c jP floor tape hB hP hc capacity hjP le_rfl
  obtain ⟨gen⟩ := exists_generatorSupply B hB tape (constructionExponent B c) le_rfl
  let scale := mainCompilerScale B fe.absorptionExponent fe.efficiencyExponent gen.seedExponent
    gen.generatorExponent
  have valid : fe.scheme.Valid := ⟨hB, hP, hjP, le_rfl⟩
  let levelsPos : 0 < fe.scheme.levels := fe.scheme.levels_pos valid
  obtain ⟨_, nativeReserve, _, native⟩ := lem_fe_selective fe.scheme valid
  let base : MainConstruction :=
    { scale := scale
      capacityFloor := floor
      functionRootDegree := feRootDegree B c fe.publicWorkExponent
      publicWorkExponent := fe.publicWorkExponent
      publicWorkCoefficient := feEnlargedCoefficient B fe.coefficient
      compression := gen.compression
      tapeExponent := tape
      fe := fe.family
      generator := gen.generator
      publicChoices := fun s i =>
        fe.scheme.publicChoices
          (FE1.Instance.ofCompiler (compilerDimensions scale s.security s.inputs s.size s.outputs) i)
          levelsPos
      feOverhead := 0
      generatorOverhead := gen.reserve
      lossMajorant := 0
      statisticsMajorant := 0 }
  have rootPos : 0 < base.functionRootDegree := by
    change 0 < feRootDegree B c fe.publicWorkExponent
    exact (show 0 < feMinimumRootDegree B c by unfold feMinimumRootDegree; positivity).trans_le
      (le_max_left _ _)
  obtain ⟨innerYBound, innerY⟩ := exists_innerY_bound base B c rootPos
  let reserve := feOverhead nativeReserve fe.reductionReserve innerYBound
  let statistics := statisticsMajorant reserve scale
  let C : MainConstruction :=
    { base with
      feOverhead := reserve
      lossMajorant := lossMajorant statistics scale
      statisticsMajorant := statistics }
  have tierValid (s : PublicShape) (i : ℕ) :
      fe.scheme.ValidInstance (FE1.Instance.ofCompiler (C.dimensions s) i) :=
    compiler_tier_valid C B P c jP hB hc capacity rfl s i
  have resources : Statements.CompilerResources C.scale (succinctnessSaving B) C.fe C.generator :=
    mainFECompilerResources fe gen.generator gen.seedExponent gen.generatorExponent hB
      gen.seedExponent_pos gen.generatorExponent_pos
      (fun lambda s n o _ => gen.compilerBounded scale rfl rfl lambda s n o)
  have choices (s : PublicShape) (i : ℕ) :
      C.publicChoices s i =
        fe.scheme.publicChoices (FE1.Instance.ofCompiler (C.dimensions s) i) levelsPos := rfl
  have tierWidth (s : PublicShape) (i : ℕ) (hi : i ∈ Finset.Icc 2 s.inputs) :
      C.innerY s B c i ≤ innerYBound.eval (C.width s) :=
    innerY s i (Finset.mem_Icc.mp hi).2
  have tierStatistics (s : PublicShape) (i : ℕ) (hi : i ∈ Finset.Icc 2 s.inputs) :
      C.feComparisons s B c i + 1 + C.fieldCharge s B c i ≤
        C.statisticsMajorant.eval (C.width s) :=
    tier_statistics_majorant C s fe.scheme rfl valid i (tierValid s i) (choices s i)
      native (tierWidth s i hi)
  have fixed : C.FixedParameters B P c jP :=
    fixedParameters_of_bounds C B P c jP hB hP capacity (Nat.le_refl 16) tapeCapacity rfl
      (coefficientFactor_le_enlarged B fe.coefficient_pos) rfl gen.compression_pos gen.compression_lt
      le_rfl resources fe.uniform gen.uniform gen.realizes
      (fun s => gen.widthBounds (C.width s) (width_ge C s)) tierValid choices
      tierStatistics (fun s => computational_loss_le C s B c reserve (tierStatistics s))
      (fun s => generator_comparisons_le C s reserve)
  refine ⟨C, fixed, implementsIO_of_compiler thm_compiler thm_univ.2 C _
    resources fe.uniform gen.uniform, ⟨fe.data, rfl, fun s _ _ _ _ i _ => choices s i⟩, ?_⟩
  intro theta hMass
  exact secure_from_compiler C B P c jP fixed fe.reductionReserve valid tierValid
    (fun s _ _ _ _ i _ => choices s i) (fe.selective valid)
    (fun s _ _ _ i hi => (feOverhead_bounds nativeReserve fe.reductionReserve innerYBound
      (tierWidth s i hi)).2)
    theta hMass
    (fun s _ _ _ t eps source => gen.secure (C.width s) (width_ge C s) theta hMass t eps source)

end Obfuscation

end
