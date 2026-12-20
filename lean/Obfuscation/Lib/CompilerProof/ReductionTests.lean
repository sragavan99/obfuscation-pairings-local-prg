module

public import Obfuscation.Lib.CompilerProof.ReductionProcessors
public import Obfuscation.Lib.CompilerProof.PointProcessors

@[expose] public noncomputable section

namespace Obfuscation

open Compiler Cslib.Circuits

/-- All three comparisons have concrete tests with room for the generator reductions'
own circuit overhead. Both point comparisons share the same lower-chain observer. -/
theorem compiler_level_reduction_tests (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (universal : Statements.thm_univ) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let q := a.reductionOverhead d.w
    ∀ (cap : EmitCap I) (t : ℕ) (D : EmitTest (d := d) n o), def_test t D →
      LevelReductionTests I cap D (t + q / 2) (t + q / 2) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  let K := compilerStageBudget a d
  intro cap t D hD
  have hGate : circuitGateCost D ≤ t := (circuitGateCost_le_circuitSize _).trans hD
  have hM : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hLocal : M ^ 6 ≤ K :=
    (Nat.pow_le_pow_right (show 0 < M by omega) (by decide : 6 ≤ 10)).trans (Nat.le_add_right _ _)
  have sizeBound {w : ℕ} (T : def_circuit w 1)
      (hT : circuitSize T ≤ circuitGateCost D + n * K + M ^ 6) :
      circuitSize T ≤ t + a.reductionOverhead d.w / 2 := by
    refine compiler_reduction_size_le a lambda s n o T ?_
    change circuitSize T ≤ t + n * K + 2 * K
    omega
  constructor
  · intro i within suffix valid bound program coins r
    exact compiler_exposed_slot_test a delta E G resources universal lambda s n o i within
      cap t D hD suffix valid bound program coins r
  · intro i within suffix valid bound p₀ p₁ slots hole side r j
    let F := I.feAt (i + 2)
    let f := slots.function bound p₀ p₁
    let consume := fun child key => I.observeChild cap D suffix within child key r
    let w := punctureKeyWidth d.d I.generator.wiringWidth (i + 2) + d.R
    let cutCost := 2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3
    obtain ⟨test, testCost, testOk⟩ :=
      compiler_lower_observer a delta E G resources universal lambda s n o i within cap D suffix valid r
    have caps := compiler_point_cut_caps a delta E G resources lambda s n o i within
    have level := compiler_level_resources a delta E G resources lambda s n o (i + 2) (by omega) within
    obtain ⟨T, oneCost, agrees⟩ := exists_puncturedPointTapeTest I within caps f slots hole
      (slots.message hole side) j level.succinct (level.encSize f j) consume test testOk
    refine ⟨T, sizeBound T ?_, agrees⟩
    have extra : w + 3 * F.pkLen + F.keyLen + d.messageWidth (i + 2) + d.R + cutCost + 5 ≤ M ^ 6 :=
      (compiler_point_reduction_overheads a delta E G resources lambda s n o i within).1
    change circuitGateCost test ≤ circuitGateCost D + n * K at testCost
    change circuitSize T ≤ w + 3 * F.pkLen + F.keyLen + d.messageWidth (i + 2) + d.R +
      2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3 + circuitGateCost test + 5 at oneCost
    dsimp only [cutCost] at extra
    omega
  · intro i within suffix valid bound p₀ p₁ slots hole r tape
    let F := I.feAt (i + 2)
    let f := slots.function bound p₀ p₁
    let consume := fun child key => I.observeChild cap D suffix within child key r
    let w := (F.pkLen + F.keyLen) + F.ctLen
    let cutCost := 2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3
    obtain ⟨test, testCost, testOk⟩ :=
      compiler_lower_observer a delta E G resources universal lambda s n o i within cap D suffix valid r
    have caps := compiler_point_cut_caps a delta E G resources lambda s n o i within
    obtain ⟨T, oneCost, agrees⟩ :=
      exists_puncturedPointFETest I within caps f slots hole tape consume test testOk
    refine ⟨T, sizeBound T ?_, agrees⟩
    have extra : w + cutCost + 4 ≤ M ^ 6 :=
      (compiler_point_reduction_overheads a delta E G resources lambda s n o i within).2
    change circuitGateCost test ≤ circuitGateCost D + n * K at testCost
    change circuitSize T ≤ w + 2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3 +
      circuitGateCost test + 4 at oneCost
    dsimp only [cutCost] at extra
    omega

end Obfuscation

end
