module

public import Obfuscation.Defs.SPRG.CompiledWiring
public import Obfuscation.Lib.SPRG.IdentitySeed
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Outside Lean: cslib-frontier multitape `ComputableInPolyTime.const`, `.snd`, `.snd'` and
`.polyBounded_length`, `PolyBounded.exists_le`, `length_encProd`, `encUnary_apply`,
`CslibFrontier.Probability.PMF.Variance` (`expect`, `expect_const`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_apply`,
`uniformOfFintype_pi_map_comp_embedding`), and cslib's `Circuit.wiring` and
`Program.empty`. Mathlib supplies `PMF.map_id`, `PMF.map_const`,
`PMF.mem_support_pure_iff`, `PMF.pure_apply_of_ne`, `Fintype.sum_equiv`,
`Fintype.sum_bool`, `Equiv.funUnique`, `Real.logb_pow`, `Real.logb_self_eq_one`, `Real.logb_le_iff_le_rpow`, and
`tendsto_pow_const_div_const_pow_of_one_lt`.

The one-bit boundary gives a capped test with exactly the necessary input and output
ports. The examples independently change all-seed exactness, row arity, stretch,
the conditional output law, the good-mass threshold and the sampler's budget.
The security comparisons use both a fair index and an index with singleton support.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Turing.MultiTapeTM
open Cslib.Probability.PMF (expect expect_const)
open scoped NNReal Topology

example {m out : ℕ} (A : AtLength m out) (theta : unitInterval) (t : ℕ) (eps : ℝ≥0) :
    A.Secure theta t eps ↔
      ∃ g : def_bits A.indexWidth → unitInterval,
        (theta : ℝ) ≤ A.weightMean g ∧
        ∀ D : def_circuit (A.indexWidth + out) 1,
          circuitSize D ≤ t → |A.weightedGap g D| ≤ (eps : ℝ) :=
  Iff.rfl

private def emptyIndex : def_algo 0 0 :=
  ⟨0, .wiring Boolean.signature Fin.elim0⟩

private def toyRow (m extra : ℕ) (table : Bool → Bool) : Row m :=
  if hm : 0 < m then
    ⟨extra + 1, fun _ => ⟨0, hm⟩, fun s => table (s ⟨0, Nat.zero_lt_succ extra⟩)⟩
  else
    ⟨0, Fin.elim0, fun _ => false⟩

private def toy (extra : ℕ) (gen table : Bool → Bool) (stretch : ℝ := 1) : Family where
  arity := 1
  stretch := stretch
  costExponent := 3
  atLength m := {
    indexWidth := 0
    idSampler := emptyIndex
    wire := fun _ _ => toyRow m extra table
    evaluate := fun _ s _ => if h : 0 < m then gen (s ⟨0, h⟩) else false
    publicCapacity := 0
    publicString := fun _ => []
    seedSampler := copySeed m
  }

private theorem toy_indexLaw (extra : ℕ) (gen table : Bool → Bool) (m : ℕ) (stretch : ℝ := 1) :
    ((toy extra gen table stretch).atLength m).indexLaw = PMF.pure Fin.elim0 := by
  change (uniformBits 0).map (emptyIndex.run Fin.elim0) = _
  rw [show emptyIndex.run Fin.elim0 = (fun _ => Fin.elim0) from Subsingleton.elim _ _]
  exact PMF.map_const _ _

private theorem toy_seedCosts (extra : ℕ) (gen table : Bool → Bool)
    (m : ℕ) (hm : 0 < m) (stretch : ℝ := 1) :
    ((toy extra gen table stretch).atLength m).SeedCosts 3 := by
  unfold AtLength.SeedCosts
  dsimp [toy]
  have hl := copySeed_log_bound m hm
  have hbudget : 0 ≤ (m : ℝ) * Real.logb 2 ((m : ℝ) + 2)^3 :=
    mul_nonneg (by positivity) (by linarith)
  refine ⟨fun _ _ => ⟨by simp, by simpa using hbudget⟩, ?_, ?_⟩
  · change (m : ℝ) ≤ _
    calc
      (m : ℝ) ≤ (m : ℝ) * 3 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  · rw [copySeed_size, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [mul_comm (3 : ℝ) (m : ℝ)] using
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (m : ℝ))

private theorem toy_uniform (extra : ℕ) (gen table : Bool → Bool) (stretch : ℝ := 1) :
    let B := toy extra gen table stretch
    B.IdUniform ∧ B.WireUniform ∧ B.PublicUniform ∧ B.SeedUniform ∧ B.SeedPrinter := by
  refine ⟨⟨_, ComputableInPolyTime.const (samplerWord emptyIndex), fun _ _ => rfl⟩,
    ⟨_, ComputableInPolyTime.const ((toyRow 1 extra table).machineWord), ?_⟩,
    ⟨_, ComputableInPolyTime.const [], fun _ _ _ _ => rfl⟩,
    ⟨fun p => p.2.2, (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).snd',
      fun m _ _ _ r => congrArg List.ofFn (copySeed_run m _ r).symm⟩,
    ⟨_, copySeed_printer, fun _ _ => rfl⟩⟩
  intro m hm I hI j
  change (toyRow 1 extra table).machineWord = (toyRow m extra table).machineWord
  simp only [toyRow, dite_eq_left hm, dite_eq_left (by decide : 0 < 1)]
  rfl

private theorem toy_fixed (gen table : Bool → Bool) (m : ℕ) (hm : 0 < m) (stretch : ℝ := 1) :
    ((toy 0 gen table stretch).atLength m).FixedArity 1 := by
  intro I hI j
  simp [toy, toyRow, hm]

private theorem toy_exact (extra : ℕ) (f : Bool → Bool) (m : ℕ) (hm : 0 < m) (stretch : ℝ := 1) :
    ((toy extra f f stretch).atLength m).Exact := by
  intro I hI s j
  change (if h : 0 < m then f (s ⟨0, h⟩) else false) = (toyRow m extra f).eval s
  simp only [toyRow, dite_eq_left hm]
  rfl

private theorem toy_valid (f : Bool → Bool) : (toy 0 f f).Valid := by
  refine ⟨by change 0 < 1; decide, by norm_num [toy],
    fun m hm => ⟨toy_fixed _ _ m hm, toy_exact _ _ m hm, toy_seedCosts _ _ _ m hm⟩,
    toy_uniform _ _ _⟩

private theorem oneBitOutput (stretch : ℝ) : outputLength 1 stretch = 1 := by
  simp [outputLength]

private theorem toy_outputLength : outputLength 1 1 = 1 := oneBitOutput 1

private def onlyOutput : Fin (outputLength 1 1) :=
  Fin.cast toy_outputLength.symm 0

private theorem toy_support (extra : ℕ) (gen table : Bool → Bool) :
    Fin.elim0 ∈ ((toy extra gen table).atLength 1).indexLaw.support := by
  rw [toy_indexLaw]
  exact (PMF.mem_support_pure_iff (Fin.elim0 : def_bits 0) Fin.elim0).mpr rfl

private theorem toy_seedLaw (extra : ℕ) (gen table : Bool → Bool) (m : ℕ) (stretch : ℝ)
    (I : def_bits ((toy extra gen table stretch).atLength m).indexWidth) :
    ((toy extra gen table stretch).atLength m).seedLaw I = uniformBits m := by
  change (uniformBits m).map ((copySeed m).run (frame 0 [])) = uniformBits m
  rw [show (copySeed m).run _ = id from funext (copySeed_run m _)]
  exact PMF.map_id (uniformBits m)

private theorem toy_copy_secure (extra : ℕ) (table : Bool → Bool) (stretch : ℝ := 1) :
    ((toy extra id table stretch).atLength 1).Secure 1 3 0 := by
  let A := (toy extra id table stretch).atLength 1
  have hwidth : outputLength 1 (toy extra id table stretch).stretch = 1 := oneBitOutput stretch
  have hg : ∀ (I : def_bits A.indexWidth) (r : def_bits 1), A.evaluate I r =
      fun j => r (Fin.cast hwidth j) := by
    intro I r
    funext j
    change r 0 = r (Fin.cast hwidth j)
    rw [Subsingleton.elim (Fin.cast hwidth j) 0]
  refine ⟨fun _ => 1, ?_, fun D _ => ?_⟩
  · change (1 : ℝ) ≤ expect A.indexLaw fun _ => (1 : ℝ)
    simp [expect_const]
  · let reindex : def_bits 1 ≃ def_bits (outputLength 1 (toy extra id table stretch).stretch) :=
      Equiv.arrowCongr (finCongr hwidth).symm (Equiv.refl Bool)
    have hc (I : def_bits A.indexWidth) : A.conditionalGap D I = 0 := by
      unfold AtLength.conditionalGap
      change expect (A.seedLaw I) _ - _ = 0
      rw [toy_seedLaw]
      apply sub_eq_zero.mpr
      simp only [expect, uniformBits, Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [Fintype.card_congr reindex]
      exact Fintype.sum_equiv reindex _ _ (fun r => by rw [hg I r]; rfl)
    change |A.weightedGap (fun _ => 1) D| ≤ (0 : ℝ)
    simp [AtLength.weightedGap, hc, expect_const]

private theorem expect_point {α : Type} [Fintype α] (a : α) (f : α → ℝ) :
    expect (PMF.pure a) f = f a := by
  classical
  rw [expect, Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [PMF.pure_apply_of_ne a b h]
  · simp

private theorem fairBitMean {w : ℕ} (hw : w = 1) (j : Fin w) :
    expect (uniformBits w) (fun s => BitString.bitVal ℝ (s j)) = 1 / 2 := by
  subst w
  rw [Subsingleton.elim j 0]
  let read := Equiv.funUnique (Fin 1) Bool
  calc
    _ = expect (Cslib.Probability.PMF.uniformOfFintype Bool) (BitString.bitVal ℝ) := by
      simp only [expect, uniformBits, Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [Fintype.card_congr read]
      exact Fintype.sum_equiv read _ _ (fun _ => rfl)
    _ = _ := by
      norm_num [expect, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_bool]

private def readOutput : def_circuit (0 + outputLength 1 1) 1 :=
  .wiring Boolean.signature (fun _ => Fin.natAdd 0 onlyOutput)

private theorem readOutput_size : def_test 3 readOutput := by
  have hg : readOutput.size ≤ 0 := by simp [readOutput]
  exact (circuitSize_le_of_gateCount readOutput hg).trans (by simp [toy_outputLength])

-- The fair one-bit example admits the output-reading test at its actual port count.
example : def_sprg (toy 0 id id) 1 1 3 0 ∧ ¬ def_sprg (toy 0 id id) 0 1 3 0 := by
  refine ⟨⟨toy_valid id, by decide, by norm_num, toy_copy_secure 0 id⟩, ?_⟩
  rintro ⟨_, _, hMass, _⟩
  norm_num at hMass

-- At zero stretch the one-bit output is still fair, and every other structural clause holds.
example :
    let B := toy 0 id id 0
    (∀ m, 0 < m → (B.atLength m).FixedArity 1 ∧ (B.atLength m).Exact ∧ (B.atLength m).SeedCosts 3) ∧
    (B.IdUniform ∧ B.WireUniform ∧ B.PublicUniform ∧ B.SeedUniform ∧ B.SeedPrinter) ∧
    (B.atLength 1).Secure 1 3 0 ∧ ¬ def_sprg B 1 1 3 0 := by
  refine ⟨fun m hm => ⟨toy_fixed _ _ m hm 0, toy_exact _ _ m hm 0, toy_seedCosts _ _ _ m hm 0⟩,
    toy_uniform _ _ _ 0, toy_copy_secure _ _ 0, ?_⟩
  rintro ⟨hValid, _, _, _⟩
  exact lt_irrefl (0 : ℝ) hValid.2.1

-- Only exactness fails when Wire gives the negated table for an otherwise fair copy.
example :
    let B := toy 0 id Bool.not
    (∀ m, 0 < m → (B.atLength m).FixedArity 1 ∧ (B.atLength m).SeedCosts 3) ∧
    (B.IdUniform ∧ B.WireUniform ∧ B.PublicUniform ∧ B.SeedUniform ∧ B.SeedPrinter) ∧
    (B.atLength 1).Secure 1 3 0 ∧ ¬ def_sprg B 1 1 3 0 := by
  refine ⟨fun m hm => ⟨toy_fixed _ _ m hm, toy_seedCosts _ _ _ m hm⟩,
    toy_uniform _ _ _, toy_copy_secure _ _, ?_⟩
  rintro ⟨hv, _, _, _⟩
  have h := (hv.2.2.1 1 (by decide)).2.1 Fin.elim0 (toy_support 0 id Bool.not)
    (fun _ => false) onlyOutput
  change false = true at h
  cases h

-- Only fixed arity fails when Wire uses an extra, ignored address.
example :
    let B := toy 1 id id
    (∀ m, 0 < m → (B.atLength m).Exact ∧ (B.atLength m).SeedCosts 3) ∧
    (B.IdUniform ∧ B.WireUniform ∧ B.PublicUniform ∧ B.SeedUniform ∧ B.SeedPrinter) ∧
    (B.atLength 1).Secure 1 3 0 ∧ ¬ def_sprg B 1 1 3 0 := by
  refine ⟨fun m hm => ⟨toy_exact _ _ m hm, toy_seedCosts _ _ _ m hm⟩,
    toy_uniform _ _ _, toy_copy_secure _ _, ?_⟩
  rintro ⟨hv, _, _, _⟩
  have h := (hv.2.2.1 1 (by decide)).1 Fin.elim0 (toy_support 1 id id) onlyOutput
  change 2 = 1 at h
  omega

-- A generator with exact, arity-one constant rows meets every structural clause.
-- With mass one its signed gap for the output-reading test is −1/2.
example :
    let B := toy 0 (fun _ => false) (fun _ => false)
    B.Valid ∧ ¬ def_sprg B 1 1 3 0 := by
  let B := toy 0 (fun _ => false) (fun _ => false)
  let A := B.atLength 1
  refine ⟨toy_valid _, ?_⟩
  rintro ⟨_, _, _, g, hg, htests⟩
  have hlaw : A.indexLaw = PMF.pure (Fin.elim0 : def_bits A.indexWidth) := toy_indexLaw ..
  have hmean (f : def_bits A.indexWidth → ℝ) : expect A.indexLaw f = f Fin.elim0 :=
    (congrArg (fun P : BitLaw A.indexWidth => expect P f) hlaw).trans (expect_point _ _)
  have hg' : (1 : ℝ) ≤ expect A.indexLaw (fun I => (g I : ℝ)) := hg
  rw [hmean] at hg'
  have hweight : (g Fin.elim0 : ℝ) = 1 := le_antisymm (g Fin.elim0).property.2 hg'
  have hcond : A.conditionalGap readOutput Fin.elim0 = -(1 / 2 : ℝ) := by
    change expect (A.seedLaw Fin.elim0) (fun _ => BitString.bitVal ℝ false) -
      expect (uniformBits (outputLength 1 1)) (fun y => BitString.bitVal ℝ (y onlyOutput)) = _
    simp [expect_const, fairBitMean toy_outputLength]
  have htest := htests readOutput readOutput_size
  change |expect A.indexLaw (fun I => (g I : ℝ) * A.conditionalGap readOutput I)| ≤ (0 : ℝ)
    at htest
  rw [hmean, hweight, hcond] at htest
  norm_num at htest

private def fairIndex : def_algo 0 1 :=
  ⟨1, .wiring Boolean.signature (fun _ => 0)⟩

private def splitIndex : AtLength 1 1 where
  indexWidth := 1
  idSampler := fairIndex
  wire := fun I _ => ⟨1, fun _ => 0, fun seed => !I 0 && seed 0⟩
  evaluate := fun I seed _ => !I 0 && seed 0
  publicCapacity := 0
  publicString := fun _ => []
  seedSampler := copySeed 1

private def low : def_bits 1 := fun _ => false

private def high : def_bits 1 := fun _ => true

private theorem splitIndex_expect (f : def_bits 1 → ℝ) :
    expect splitIndex.indexLaw f = (f low + f high) / 2 := by
  change expect ((uniformBits 1).map (fairIndex.run Fin.elim0)) f = _
  have hRun : fairIndex.run Fin.elim0 = id := by
    funext r j
    rw [Subsingleton.elim j 0]
    rfl
  rw [hRun]
  change expect ((uniformBits 1).map (id : def_bits 1 → def_bits 1)) _ = _
  rw [PMF.map_id]
  let read := Equiv.funUnique (Fin 1) Bool
  calc
    _ = expect (Cslib.Probability.PMF.uniformOfFintype Bool) (f ∘ read.symm) := by
      simp only [expect, uniformBits, Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [Fintype.card_congr read]
      exact Fintype.sum_equiv read _ _ (fun I => by simp)
    _ = _ := by
      norm_num [expect, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.sum_bool, low, high, read]
      change (1 / 2) * f high + (1 / 2) * f low = (f low + f high) / 2
      ring

private theorem splitIndex_seedLaw (I : def_bits 1) : splitIndex.seedLaw I = uniformBits 1 := by
  change (uniformBits 1).map ((copySeed 1).run (frame 0 [])) = uniformBits 1
  rw [show (copySeed 1).run _ = id from funext (copySeed_run 1 _)]
  exact PMF.map_id (uniformBits 1)

private theorem splitIndex_good (D : def_circuit 2 1) : splitIndex.conditionalGap D low = 0 := by
  unfold AtLength.conditionalGap
  rw [splitIndex_seedLaw]
  have hEval (seed : def_bits 1) : splitIndex.evaluate low seed = seed := by
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  simp only [hEval, sub_self]

private def readSplitOutput : def_circuit 2 1 :=
  .wiring Boolean.signature (fun _ => 1)

private theorem readSplitOutput_size : def_test 4 readSplitOutput := by
  have hg : readSplitOutput.size ≤ 0 := by simp [readSplitOutput]
  exact (circuitSize_le_of_gateCount readSplitOutput hg).trans (by decide)

private theorem splitIndex_bad : splitIndex.conditionalGap readSplitOutput high = -(1 / 2 : ℝ) := by
  change expect (splitIndex.seedLaw high) (fun _ => BitString.bitVal ℝ false) -
    expect (uniformBits 1) (fun y => BitString.bitVal ℝ (y 0)) = _
  simp [expect_const, fairBitMean rfl]

-- With two equally likely indices, a single indicator of the fair branch handles all tests.
-- At mass one the output-reading test sees the constant branch and has gap 1/4.
example : splitIndex.Secure (⟨1 / 2, by norm_num⟩ : unitInterval) 4 0 ∧
    ¬ splitIndex.Secure 1 4 0 := by
  constructor
  · let g : def_bits 1 → unitInterval := fun I => if I 0 then 0 else 1
    refine ⟨g, ?_, fun D _ => ?_⟩
    · change (1 / 2 : ℝ) ≤ expect splitIndex.indexLaw (fun I : def_bits 1 => (g I : ℝ))
      rw [splitIndex_expect]
      norm_num [g, low, high]
    · change |expect splitIndex.indexLaw (fun I : def_bits 1 => (g I : ℝ) * splitIndex.conditionalGap D I)| ≤ 0
      rw [splitIndex_expect, splitIndex_good D]
      norm_num [g, low, high]
  · rintro ⟨g, hMean, hTests⟩
    change (1 : ℝ) ≤ expect splitIndex.indexLaw (fun I : def_bits 1 => (g I : ℝ)) at hMean
    rw [splitIndex_expect] at hMean
    have highWeight : (g high : ℝ) = 1 := le_antisymm (g high).property.2 (by
      have lowWeight := (g low).property.2
      linarith)
    have h := hTests readSplitOutput readSplitOutput_size
    change |expect splitIndex.indexLaw (fun I : def_bits 1 => (g I : ℝ) *
      splitIndex.conditionalGap readSplitOutput I)| ≤ 0 at h
    rw [splitIndex_expect, splitIndex_good, splitIndex_bad, highWeight] at h
    norm_num at h

private abbrev publicSeed : AtLength 1 1 where
  indexWidth := 1
  idSampler := fairIndex
  wire := fun _ _ => ⟨1, fun _ => 0, fun seed => seed 0⟩
  evaluate := fun _ seed j => seed j
  publicCapacity := 1
  publicString := fun I => [I 0]
  seedSampler := ⟨0, .wiring Boolean.signature (fun _ => ⟨1, by decide⟩)⟩

-- With no private coins the framed public bit still changes the seed and tape output.
example : publicSeed.seedFromTape (q := 0) (by decide) low Fin.elim0 0 = false ∧
    publicSeed.seedFromTape (q := 0) (by decide) high Fin.elim0 0 = true ∧
    publicSeed.tapeEval (q := 0) (by decide) low Fin.elim0 0 = false ∧
    publicSeed.tapeEval (q := 0) (by decide) high Fin.elim0 0 = true := by decide

private theorem publicSeed_seedLaw (I : def_bits 1) :
    publicSeed.seedLaw I = PMF.pure (fun _ => I 0) := by
  change (uniformBits 0).map (publicSeed.seedSampler.run (publicSeed.publicInput I)) = _
  have hRun : publicSeed.seedSampler.run (publicSeed.publicInput I) = fun _ _ => I 0 := by
    funext r j
    change (([I 0] : List Bool)[0]?).getD false = I 0
    rfl
  rw [hRun]
  exact PMF.map_const _ _

private theorem publicSeed_gap (D : def_circuit 2 1) (I : def_bits 1) :
    publicSeed.conditionalGap D I = BitString.bitVal ℝ (evalCircuit D (bitsAppend I I) 0) -
      expect (uniformBits 1) (fun y => BitString.bitVal ℝ (evalCircuit D (bitsAppend I y) 0)) := by
  dsimp only [AtLength.conditionalGap]
  rw [publicSeed_seedLaw, expect_point]
  have h : (fun _ : Fin 1 => I 0) = I := by
    funext j
    rw [Subsingleton.elim j 0]
  change BitString.bitVal ℝ (evalCircuit D (bitsAppend I (fun _ : Fin 1 => I 0)) 0) - _ = _
  rw [h]

private def readIndex : def_circuit 2 1 := .wiring Boolean.signature (fun _ => 0)

private def readBoth : def_circuit 2 1 :=
  ⟨.gate .empty ⟨.and, fun i => .input i⟩, fun _ => .gate 0⟩

private theorem readIndex_gap (I : def_bits 1) : publicSeed.conditionalGap readIndex I = 0 := by
  rw [publicSeed_gap]
  change BitString.bitVal ℝ (I 0) - expect (uniformBits 1) (fun _ => BitString.bitVal ℝ (I 0)) = _
  simp [expect_const]

private theorem readSplitOutput_gap (I : def_bits 1) :
    publicSeed.conditionalGap readSplitOutput I = BitString.bitVal ℝ (I 0) - 1 / 2 := by
  rw [publicSeed_gap]
  change _ - expect (uniformBits 1) (fun y => BitString.bitVal ℝ (y 0)) = _
  rw [fairBitMean rfl]
  rfl

private theorem portCap_projections (D : def_circuit 2 1) (hD : def_test 4 D) :
    D = readIndex ∨ D = readSplitOutput := by
  have hSize : D.size = 0 := by
    unfold def_test circuitSize at hD
    omega
  cases D with
  | @mk size program outputs =>
    change size = 0 at hSize
    subst size
    cases program
    have hWire : ∃ i : Fin 2, outputs 0 = Wire.input i := by
      cases outputs 0 with
      | input i => exact ⟨i, rfl⟩
      | gate i => exact i.elim0
    obtain ⟨i, hi⟩ := hWire
    have hOutput : outputs = fun _ => Wire.input i := by
      funext j
      rw [Subsingleton.elim j 0, hi]
    subst outputs
    have hCases : i = 0 ∨ i = 1 := by omega
    rcases hCases with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

-- With the private seed equal to the public bit, the output projection has opposite
-- conditional gaps on the two indices. At the port cap every test is a projection.
-- One AND gate at cap seven distinguishes the joint index-output view.
example : publicSeed.Secure 1 4 0 ∧
    expect publicSeed.indexLaw (fun I => |publicSeed.conditionalGap readSplitOutput I|) = 1 / 2 ∧
    ¬ publicSeed.Secure 1 7 0 := by
  have hIndex (f : def_bits 1 → ℝ) : expect publicSeed.indexLaw f = (f low + f high) / 2 :=
    splitIndex_expect f
  refine ⟨⟨fun _ => 1, ?_, ?_⟩, ?_, ?_⟩
  · simp [AtLength.weightMean, expect_const]
  · intro D hD
    change |expect publicSeed.indexLaw (fun I => (1 : ℝ) * publicSeed.conditionalGap D I)| ≤ 0
    rw [hIndex]
    rcases portCap_projections D hD with rfl | rfl
    · simp [readIndex_gap]
    · norm_num [readSplitOutput_gap, BitString.bitVal, low, high]
  · rw [hIndex]
    norm_num [readSplitOutput_gap, BitString.bitVal, low, high]
  · rintro ⟨g, hMass, hTests⟩
    change (1 : ℝ) ≤ expect publicSeed.indexLaw (fun I => (g I : ℝ)) at hMass
    rw [hIndex] at hMass
    have hWeight : (g high : ℝ) = 1 := le_antisymm (g high).property.2 (by
      have hLow := (g low).property.2
      linarith)
    have hLowGap : publicSeed.conditionalGap readBoth low = 0 := by
      rw [publicSeed_gap]
      change (0 : ℝ) - expect (uniformBits 1) (fun _ => 0) = 0
      simp [expect_const]
    have hHighGap : publicSeed.conditionalGap readBoth high = 1 / 2 := by
      rw [publicSeed_gap]
      change (1 : ℝ) - expect (uniformBits 1) (fun y => BitString.bitVal ℝ (y 0)) = 1 / 2
      rw [fairBitMean rfl]
      norm_num
    have h := hTests readBoth (by change circuitSize readBoth ≤ 7; decide)
    change |expect publicSeed.indexLaw (fun I => (g I : ℝ) * publicSeed.conditionalGap readBoth I)| ≤ 0 at h
    rw [hIndex, hLowGap, hHighGap, hWeight] at h
    norm_num at h

private abbrev oneIndex : AtLength 1 1 where
  indexWidth := 1
  idSampler := ⟨0, constBitCircuit 0 true⟩
  wire := splitIndex.wire
  evaluate := splitIndex.evaluate
  publicCapacity := splitIndex.publicCapacity
  publicString := splitIndex.publicString
  seedSampler := splitIndex.seedSampler

private theorem oneIndex_indexLaw : oneIndex.indexLaw = PMF.pure high := by
  change (uniformBits 0).map (oneIndex.idSampler.run Fin.elim0) = _
  rw [show oneIndex.idSampler.run Fin.elim0 = fun _ => high from rfl]
  exact PMF.map_const _ _

-- Under the actual sampler the good low branch has mass zero. A uniform
-- average would give mass 1/2 and would halve the full-weight gap.
example : low ∉ oneIndex.indexLaw.support ∧
    oneIndex.weightMean (fun I => if I 0 then 0 else 1) = 0 ∧
    oneIndex.weightedGap (fun _ => 1) readSplitOutput = -(1 / 2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [oneIndex_indexLaw, PMF.mem_support_pure_iff]
    exact fun h => (by decide : false ≠ true) (congrFun h 0)
  · rw [AtLength.weightMean, oneIndex_indexLaw, expect_point]
    rfl
  · rw [AtLength.weightedGap, oneIndex_indexLaw, expect_point]
    change 1 * splitIndex.conditionalGap readSplitOutput high = _
    rw [splitIndex_bad, one_mul]

private abbrev unsupportedRow : AtLength 1 1 :=
  { oneIndex with wire := fun _ _ => ⟨1, fun _ => 0, fun _ => false⟩ }

-- The only supported index agrees with its row at every seed. The row for the
-- unsupported low index disagrees at the true seed, so support matters here.
example : unsupportedRow.Exact ∧
    unsupportedRow.evaluate low high 0 ≠ (unsupportedRow.wire low 0).eval high := by
  refine ⟨?_, by decide⟩
  intro I hI seed j
  change I ∈ oneIndex.indexLaw.support at hI
  rw [oneIndex_indexLaw, PMF.mem_support_pure_iff] at hI
  subst I
  rfl

-- The zero seed agrees with the constant-false table, but a different seed must
-- also agree even though the zero-seed check alone succeeds.
example :
    let A := (toy 0 id (fun _ => false)).atLength 1
    (∀ I ∈ A.indexLaw.support, ∀ j, A.evaluate I (fun _ => false) j =
      (A.wire I j).eval (fun _ => false)) ∧ ¬ A.Exact := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro h
  have hWrong := h Fin.elim0 (toy_support 0 id (fun _ => false)) (fun _ => true) onlyOutput
  change true = false at hWrong
  cases hWrong

-- The seed sampler has the same tape and circuit at fixed capacity. Its public
-- string must still fit that capacity, even when the actual budget is larger.
example :
    let A := (toy 0 id id).atLength 1
    A.SeedCosts 3 ∧ ¬ ({ A with publicString := fun _ => [true] } : AtLength 1 (outputLength 1 1)).SeedCosts 3 := by
  refine ⟨toy_seedCosts 0 id id 1 (by decide), ?_⟩
  intro h
  have hFit := (h.1 Fin.elim0 (toy_support 0 id id)).1
  change 1 ≤ 0 at hFit
  omega

-- At zero length the family and mass are allowed in isolation, and size zero
-- leaves no admissible test. The hypothesis itself only applies at positive length.
example : ((toy 0 id id).atLength 0).Secure 1 0 0 ∧ ¬ def_sprg (toy 0 id id) 1 0 0 0 := by
  refine ⟨⟨fun _ => 1, ?_, ?_⟩, fun h => Nat.lt_irrefl 0 h.2.1⟩
  · simp [AtLength.weightMean, expect_const]
  · intro D hD
    unfold def_test circuitSize at hD
    omega

private def invertSampler : def_algo (framedWidth 1) 1 :=
  ⟨0, ⟨.gate .empty ⟨.not, fun _ => .input ⟨1, by decide⟩⟩, fun _ => .gate 0⟩⟩

private abbrev invertPublicSeed : AtLength 1 1 := { publicSeed with seedSampler := invertSampler }

-- Both samplers use zero coins, and the public field fits the same tape envelope.
-- One NOT gate and its wire make the second circuit too large for that envelope.
example : publicSeed.TapeFits 2 ∧
    (∀ I ∈ invertPublicSeed.indexLaw.support, (invertPublicSeed.publicString I).length ≤ tapeLength 1 2) ∧
    invertPublicSeed.seedSampler.coins ≤ tapeLength 1 2 ∧ ¬ invertPublicSeed.TapeFits 2 := by
  refine ⟨⟨fun _ _ => (by decide : 1 ≤ tapeLength 1 2), by decide, by decide⟩,
    fun _ _ => (by decide : 1 ≤ tapeLength 1 2), by decide, ?_⟩
  exact fun h => (by decide : ¬ circuitSize invertPublicSeed.seedSampler.circuit ≤ tapeLength 1 2) h.2.2

private def andSampler : def_algo (framedWidth 0) 2 :=
  ⟨2, ⟨.gate .empty ⟨.and, fun i => .input i⟩, fun j => if j.val = 0 then .gate 0 else .input 1⟩⟩

private abbrev andSeedToy : AtLength 2 (outputLength 2 1) :=
  { (toy 0 id id).atLength 2 with seedSampler := andSampler }

-- The unrounded seed-sampler budget is exactly eight. The AND sampler keeps the same
-- public field and two coins as the identity sampler, but costs nine units of circuit size.
example :
    let budget := (2 : ℝ) * Real.logb 2 (2 + 2) ^ 2
    ((toy 0 id id).atLength 2).SeedCosts 2 ∧
    (∀ I ∈ andSeedToy.indexLaw.support, (andSeedToy.publicString I).length ≤ andSeedToy.publicCapacity ∧
      ((andSeedToy.publicString I).length : ℝ) ≤ budget) ∧
    (andSeedToy.seedSampler.coins : ℝ) ≤ budget ∧ ¬ andSeedToy.SeedCosts 2 := by
  dsimp only
  have hLog : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hPublic (I : def_bits 0) : (andSeedToy.publicString I).length ≤ andSeedToy.publicCapacity ∧
      ((andSeedToy.publicString I).length : ℝ) ≤ 2 * Real.logb 2 (2 + 2) ^ 2 := by
    refine ⟨(by decide : (0 : ℕ) ≤ 0), ?_⟩
    change ((0 : ℕ) : ℝ) ≤ _
    norm_num [hLog]
  have hCoins : (2 : ℝ) ≤ 2 * Real.logb 2 (2 + 2) ^ 2 := by norm_num [hLog]
  refine ⟨⟨fun I _ => hPublic I, hCoins, ?_⟩, fun I _ => hPublic I, hCoins, ?_⟩
  · change ((6 : ℕ) : ℝ) ≤ _
    norm_num [hLog]
  · intro h
    have hSize := h.2.2
    change ((9 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (2 + 2) ^ 2 at hSize
    norm_num [hLog] at hSize

-- Extra fair tape suffix bits have no effect on the public seed, whereas
-- a sampler that consumes one private bit still produces a fair output.
example : publicSeed.tapeLaw (q := 2) (by decide) low = PMF.pure low ∧
    publicSeed.tapeLaw (q := 2) (by decide) high = PMF.pure high ∧
    splitIndex.tapeLaw (q := 2) (by decide) low = uniformBits 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change (uniformBits 2).map (fun _ => low) = PMF.pure low
    exact PMF.map_const _ _
  · change (uniformBits 2).map (fun _ => high) = PMF.pure high
    exact PMF.map_const _ _
  · have hEval (r : def_bits 2) : splitIndex.tapeEval (by decide) low r =
        fun j => r (Fin.castLE (by decide : 1 ≤ 2) j) := by
      funext j
      rw [Subsingleton.elim j 0]
      rfl
    exact (congrArg (fun f => (uniformBits 2).map f) (funext hEval)).trans
      (Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding
        ⟨Fin.castLE (by decide : 1 ≤ 2), Fin.castLE_injective _⟩)

private def squareTapeToy : AtLength 4096 (outputLength 4096 1) :=
  { (toy 0 id id).atLength 4096 with
    seedSampler := ⟨4096 ^ 2, .wiring Boolean.signature (fun j => Fin.castLE (by decide) j)⟩ }

-- At m=4096 the identity tape fits the e₀=3 budget. A square-length tape exceeds
-- the budget from coin count alone, even if the sampler reads only its first m bits.
example : ((toy 0 id id).atLength 4096).SeedCosts 3 ∧ ¬ squareTapeToy.SeedCosts 3 := by
  refine ⟨toy_seedCosts 0 id id 4096 (by decide), fun h => ?_⟩
  have hLog : Real.logb 2 (4096 + 2) ≤ 13 :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr (by
      rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num)
  have hCoins := h.2.1
  change ((4096 ^ 2 : ℕ) : ℝ) ≤ 4096 * Real.logb 2 (4096 + 2) ^ 3 at hCoins
  have hCube := pow_le_pow_left₀ (Real.logb_nonneg (by norm_num) (by norm_num)) hLog 3
  norm_num at hCoins hCube
  linarith

private def lengthDependentWire : Family :=
  { toy 0 id id with atLength := fun m =>
      { (toy 0 id id).atLength m with wire := fun _ j =>
          if hm : 0 < m then
            ⟨1, fun _ => ⟨j.val % m, Nat.mod_lt _ hm⟩, fun seed => seed 0⟩
          else
            ⟨0, Fin.elim0, fun _ => false⟩ } }

-- At m=2 and m=3 the supported empty index and position 3 coincide, but the
-- prescribed addresses are different. A Wire machine that ignores m cannot agree.
example : ¬ ∃ run : ℕ × List Bool × ℕ → List Bool,
    (∀ m n I j, run (m, I, j) = run (n, I, j)) ∧
    ∀ m, 0 < m → ∀ I ∈ (lengthDependentWire.atLength m).indexLaw.support, ∀ j,
      run (m, List.ofFn I, j.val) = ((lengthDependentWire.atLength m).wire I j).machineWord := by
  rintro ⟨run, hBlind, hEq⟩
  have hSupport (m : ℕ) : Fin.elim0 ∈ (lengthDependentWire.atLength m).indexLaw.support := by
    change Fin.elim0 ∈ ((toy 0 id id).atLength m).indexLaw.support
    rw [toy_indexLaw]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  let j₂ : Fin (outputLength 2 1) := ⟨3, by
    norm_num [outputLength, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]⟩
  let j₃ : Fin (outputLength 3 1) := ⟨3, by
    norm_num [outputLength, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]⟩
  have differs : ((lengthDependentWire.atLength 2).wire Fin.elim0 j₂).machineWord ≠
      ((lengthDependentWire.atLength 3).wire Fin.elim0 j₃).machineWord := by decide
  have h₂ := hEq 2 (by decide) Fin.elim0 (hSupport 2) j₂
  have h₃ := hEq 3 (by decide) Fin.elim0 (hSupport 3) j₃
  change run (2, [], 3) = _ at h₂
  change run (3, [], 3) = _ at h₃
  exact differs (h₂.symm.trans ((hBlind 2 3 [] 3).trans h₃))

private def longWire : Family :=
  { toy 0 id id with atLength := fun m =>
      { (toy 0 id id).atLength m with wire := fun _ _ => toyRow m (m - 1) id } }

-- Giving Wire unary m still requires polynomial time. On empty index and row
-- zero this malformed family prints a truth table with 2^m entries.
example : ¬ longWire.WireUniform := by
  rintro ⟨run, hTime, hRun⟩
  obtain ⟨coefficient, degree, hBound⟩ := hTime.polyBounded_length.exists_le
  let tail := (encProd encBits encNat ([], 0)).length
  let limitConstant : ℝ := (coefficient : ℝ) * ((tail : ℝ) + 4) ^ degree
  have hLimit : Filter.Tendsto (fun m : ℕ => limitConstant * ((m : ℝ) ^ degree / 2 ^ m))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt degree (r := 2) (by norm_num)).const_mul limitConstant
  obtain ⟨onset, hSmall⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hLimit).2 1 zero_lt_one)
  let m := max onset 1
  have hm : 0 < m := lt_of_lt_of_le (by decide) (le_max_right _ _)
  have hout : 0 < outputLength m 1 := by
    change 0 < Nat.floor ((m : ℝ) ^ (1 + 1 : ℝ))
    rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow, Nat.floor_natCast]
    exact pow_pos hm _
  have hSupport : Fin.elim0 ∈ (longWire.atLength m).indexLaw.support := by
    change Fin.elim0 ∈ ((toy 0 id id).atLength m).indexLaw.support
    rw [toy_indexLaw]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have hPrinted := hRun m hm Fin.elim0 hSupport ⟨0, hout⟩
  change run (m, [], 0) = (toyRow m (m - 1) id).machineWord at hPrinted
  have hLower : 2 ^ m ≤ (run (m, [], 0)).length := by
    rw [hPrinted]
    have hArity : m - 1 + 1 = m := by omega
    simp only [toyRow, dite_eq_left hm, Row.machineWord, List.length_append, List.length_ofFn, hArity]
    exact Nat.le_add_left _ _
  have hLength : (encProd encUnary (encProd encBits encNat) (m, [], 0)).length + 1 ≤ (tail + 4) * m := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    change 2 * m + 1 + tail + 1 ≤ _
    rw [Nat.add_mul]
    have hTail : tail ≤ tail * m := Nat.le_mul_of_pos_right _ hm
    omega
  have hUpper := hLower.trans ((hBound (m, [], 0)).trans <| Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hLength _))
  have hUpperReal : (2 : ℝ) ^ m ≤ limitConstant * (m : ℝ) ^ degree := by
    unfold limitConstant
    rw [mul_assoc, ← mul_pow]
    exact_mod_cast hUpper
  have hLarge : (1 : ℝ) ≤ limitConstant * ((m : ℝ) ^ degree / 2 ^ m) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    simpa only [one_mul] using hUpperReal
  exact (not_lt_of_ge hLarge) (hSmall m (le_max_left _ _))

-- The framing preserves a trailing zero in the string rather than treating it as padding.
example : unframe (frame 3 [true, false]) = [true, false] ∧
    unframe (frame 3 [true]) = [true] := by decide

-- Stretch alone gives no capacity guarantee before the logarithmic envelope fits.
example : outputLength 2 1 < 2 * tapeLength 2 2 := by
  have hwidth : outputLength 2 1 = 4 := by
    norm_num [outputLength, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hwidth]
  decide

end Obfuscation.SPRG

end
