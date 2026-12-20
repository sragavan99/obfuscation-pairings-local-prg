module

public import Obfuscation.Statements.Assumptions.asm_lfn
public import Obfuscation.Lib.LFN.Regimes
public import Mathlib.Data.Finset.Sort

/-!
Outside Lean: `CslibFrontier.Probability.BitString.BinarySymmetricChannel`
(`BitString.bscNoise_eq_pi`), `CslibFrontier.Probability.PMF.Coin` (`PMF.coin_apply`,
`PMF.coin_eq_uniformOfFintype`), `CslibFrontier.Probability.PMF.Uniform`
(`PMF.uniformOfFintype_map_equiv`), and `CslibFrontier.GameTheory.VonNeumannMorgenstern`
(`mix_eq_coin_bind`, `mix_apply_toReal`, `mix_one`, `mix_self`).
-/

@[expose] public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits Cslib.Crypto Cslib.GameTheory.VonNeumannMorgenstern
open scoped ENNReal NNReal

-- At the stated cap and gap, one pair of laws must witness security for all tests.
example {n m d : ℕ} (hn : 0 < n) (law : PMF (LocalDesc n m d))
    (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0) :
    lfn_secure hn law eta mu t eps ↔
      0 < m ∧ 0 < d ∧ 0 < (mu : ℝ) ∧
        ∃ good bad : PMF (LocalDesc n m d), law = lfnMixture mu good bad ∧
          ∀ test : def_circuit (localDescLength n m d + m) 1,
            circuitSize test ≤ t → def_adv test (lfnPlanted hn eta good) (lfnRand good) ≤ eps :=
  Iff.rfl

-- The high bit is read first, and an unused code point wraps at a non-power-of-two width.
example : lfnBinaryIndex (w := 2) (fun i => i == 0) = 2 := by decide

example : lfnAddressWidth 3 = 2 ∧
    lfnDecodeAddress (n := 3) (by decide) (fun _ => true) = 0 := by decide

-- Even an empty address field reads the unique coordinate, and this table copies it.
example : lfnAddressWidth 1 = 0 ∧
    localEval (n := 1) (m := 1) (d := 1) (by decide)
      (fun i => i.val == 1) (fun _ => true) 0 = true := by decide

-- There is no restriction to canonical address fields, distinct addresses, or balanced tables.
example {n m d : ℕ} (hn : 0 < n) (F : LocalDesc n m d) :
    IsLocal d (localEval hn F) := by
  intro j
  let addr := localAddresses hn F j
  refine ⟨Finset.univ.image addr, Finset.card_image_le.trans (by simp), ?_⟩
  intro x y hxy
  have hagree : (fun i => x (addr i)) = (fun i => y (addr i)) := by
    funext i
    exact hxy (addr i) (Finset.mem_image_of_mem addr (Finset.mem_univ i))
  unfold localEval
  rw [hagree]

-- All functions with the stated locality have a description, including constant coordinate
-- functions and the case d > n. Padded addresses are ignored by the table.
example {n m d : ℕ} (hn : 0 < n) (f : def_bits n → def_bits m) (hf : IsLocal d f) :
    ∃ F : LocalDesc n m d, localEval hn F = f := by
  classical
  choose S hcard hdepends using hf
  let atAddress (j : Fin m) (i : Fin d) : Fin n :=
    if hi : i.val < (S j).card then ((S j).orderIsoOfFin rfl ⟨i.val, hi⟩).val else ⟨0, hn⟩
  let fromInput (j : Fin m) (x : def_bits d) (a : Fin n) : Bool :=
    if ha : a ∈ S j then
      x (Fin.castLE (hcard j) (((S j).orderIsoOfFin rfl).symm ⟨a, ha⟩))
    else false
  let table (j : Fin m) (k : Fin (2 ^ d)) : Bool :=
    f (fromInput j (fun i => (BitString.equivFin d).symm k i.rev)) j
  refine ⟨localDescEncode atAddress table, ?_⟩
  funext s j
  rw [localEval_encode]
  have hread (x : def_bits d) (i : Fin d) :
      (BitString.equivFin d).symm (lfnBinaryIndex x) i.rev = x i := by
    simp only [lfnBinaryIndex, Equiv.symm_apply_apply, Fin.rev_rev]
  simp only [lfnTableEval, table, hread]
  apply hdepends j
  intro a ha
  let i := ((S j).orderIsoOfFin rfl).symm ⟨a, ha⟩
  have hi : (i : ℕ) < (S j).card := i.isLt
  have he : (S j).orderIsoOfFin rfl i = ⟨a, ha⟩ :=
    OrderIso.apply_symm_apply _ _
  simp only [fromInput, ha, dite_true]
  change s (atAddress j (Fin.castLE (hcard j) i)) = s a
  simp only [atAddress, Fin.val_castLE, hi, dite_true]
  exact congrArg (fun a : S j => s a.val) he

private def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

-- Both coordinates receive independent draws. One shared fair coin would give this word mass zero.
example : lfnBernoulli 2 half (fun i => i == 0) = (1 / 4 : ℝ≥0∞) := by
  rw [lfnBernoulli, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_two]
  norm_num [Cslib.Probability.PMF.coin_apply, half, ← ENNReal.ofReal_mul]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

-- The two coordinates use independent copies of the biased coin.
example : lfnBernoulli 2 quarter (fun i => i == 0) = (3 / 16 : ℝ≥0∞) := by
  rw [lfnBernoulli, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_two]
  norm_num [Cslib.Probability.PMF.coin_apply, quarter, ← ENNReal.ofReal_mul]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

-- A single bit checks the orientation that the mixed two-bit word leaves symmetric.
example : lfnBernoulli 1 quarter (fun _ => true) = (1 / 4 : ℝ≥0∞) := by
  rw [lfnBernoulli, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_one]
  norm_num [Cslib.Probability.PMF.coin_apply, quarter]
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private def zeroDesc : LocalDesc 1 1 1 := fun _ => false

private def copyDesc : LocalDesc 1 1 1 := fun i => i.val == 1

private theorem zeroNoiseOne : lfnBernoulli 1 0 = PMF.pure (fun _ => false) := by
  classical
  ext x
  have h : x = (fun _ => false) ↔ x 0 = false := by
    constructor
    · intro hx
      exact congrFun hx 0
    · intro hx
      funext i
      rw [Subsingleton.elim i 0]
      exact hx
  rw [lfnBernoulli, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_one,
    PMF.pure_apply, h]
  cases x 0 <;> simp [Cslib.Probability.PMF.coin_apply]

private theorem evalCopy (s : def_bits 1) :
    localEval (n := 1) (m := 1) (d := 1) (by decide) copyDesc s = s := by
  funext i
  rw [Subsingleton.elim i 0]
  have evalAtZero (b : Bool) :
      localEval (n := 1) (m := 1) (d := 1) (by decide) copyDesc (fun _ => b) 0 = b := by
    cases b <;> decide
  have hs : s = fun _ => s 0 := by
    funext j
    rw [Subsingleton.elim j 0]
  calc
    localEval (n := 1) (m := 1) (d := 1) (by decide) copyDesc s 0 =
        localEval (n := 1) (m := 1) (d := 1) (by decide) copyDesc (fun _ => s 0) 0 :=
      congrArg (fun x => localEval (n := 1) (m := 1) (d := 1) (by decide) copyDesc x 0) hs
    _ = s 0 := evalAtZero (s 0)

private theorem evalZero (s : def_bits 1) :
    localEval (n := 1) (m := 1) (d := 1) (by decide) zeroDesc s = fun _ => false := rfl

private theorem xorZeroOne (x : def_bits 1) : lfnXor x (fun _ => false) = x := by
  funext i
  exact Bool.xor_false _

private theorem copyPlantedEq :
    lfnPlanted (n := 1) (m := 1) (d := 1) (by decide) 0 (PMF.pure copyDesc) =
      lfnRand (n := 1) (m := 1) (d := 1) (PMF.pure copyDesc) := by
  simp only [lfnPlanted, lfnPlantedView, lfnRand, lfnRandomView, PMF.pure_bind, id_eq,
    zeroNoiseOne, PMF.pure_map, evalCopy, xorZeroOne]
  rfl

private def mixedDescLaw : PMF (LocalDesc 1 1 1) :=
  lfnMixture half (PMF.pure copyDesc) (PMF.pure zeroDesc)

-- With half good mass, only the copy table contributes to the tested laws.
private theorem mixedHalfSecure :
    lfn_secure (n := 1) (m := 1) (d := 1) (by decide) mixedDescLaw 0 half 5 0 := by
  refine ⟨by decide, by decide, by norm_num [half], PMF.pure copyDesc, PMF.pure zeroDesc, rfl, ?_⟩
  rw [copyPlantedEq]
  intro D _
  simp only [def_adv, Game.advantage_self, le_refl]

private def readLabel : def_circuit (localDescLength 1 1 1 + 1) 1 :=
  Circuit.wiring Boolean.signature (Fin.natAdd (localDescLength 1 1 1))

private theorem readLabel_append (F : LocalDesc 1 1 1) (y : def_bits 1) :
    evalCircuit readLabel (bitsAppend F y) 0 = y 0 := by
  change (bitsAppend F y) (Fin.natAdd (localDescLength 1 1 1) (0 : Fin 1)) = y 0
  exact Fin.append_right F y (0 : Fin 1)

private theorem readLabelRand (F : LocalDesc 1 1 1) :
    testGame readLabel (lfnRand (n := 1) (m := 1) (d := 1) (PMF.pure F)) =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
  simp only [testGame, lfnRand, lfnRandomView, PMF.pure_bind, id_eq, PMF.map_comp,
    Function.comp_def, readLabel_append, uniformBits]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool)

private theorem readLabelPlantedZero :
    testGame readLabel (lfnPlanted (n := 1) (m := 1) (d := 1) (by decide) 0 (PMF.pure zeroDesc)) =
      PMF.pure false := by
  simp only [testGame, lfnPlanted, lfnPlantedView, PMF.pure_bind, id_eq, zeroNoiseOne,
    PMF.pure_map, evalZero, xorZeroOne, PMF.bind_const, readLabel_append]

-- A test of the whole mixture sees a constant label on the bad half.
private theorem mixedFullInsecure :
    ¬ lfn_secure (n := 1) (m := 1) (d := 1) (by decide) mixedDescLaw 0 1 5 0 := by
  rintro ⟨_, _, _, G, B, hm, hs⟩
  have heq : mixedDescLaw = G :=
    hm.trans (mix_one G B)
  subst G
  have hd : def_test 5 readLabel := by
    change circuitSize readLabel ≤ 5
    decide
  have ht := hs readLabel hd
  let η0 : unitInterval := 0
  let plant := lfnPlanted (n := 1) (m := 1) (d := 1) (by decide) η0
  let rand := lfnRand (n := 1) (m := 1) (d := 1)
  let fair := Cslib.Probability.PMF.uniformOfFintype Bool
  have hplant : testGame readLabel (plant mixedDescLaw) =
      lfnMixture half fair (PMF.pure false) := by
    have h :
        testGame readLabel (plant mixedDescLaw) =
          lfnMixture half (testGame readLabel (plant (PMF.pure copyDesc)))
            (testGame readLabel (plant (PMF.pure zeroDesc))) := by
      simp only [plant, testGame, lfnPlanted, lfnPlantedView, mixedDescLaw, mix_eq_coin_bind,
        PMF.bind_bind, PMF.map_bind]
      congr 1
      funext b
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    rw [h]
    change lfnMixture half (testGame readLabel (lfnPlanted _ 0 (PMF.pure copyDesc))) _ = _
    rw [copyPlantedEq, readLabelRand, readLabelPlantedZero]
  have hrand : testGame readLabel (rand mixedDescLaw) = fair := by
    have h :
        testGame readLabel (rand mixedDescLaw) =
          lfnMixture half (testGame readLabel (rand (PMF.pure copyDesc)))
            (testGame readLabel (rand (PMF.pure zeroDesc))) := by
      simp only [rand, testGame, lfnRand, lfnRandomView, mixedDescLaw, mix_eq_coin_bind,
        PMF.bind_bind, PMF.map_bind]
      congr 1
      funext b
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    rw [h]
    simp only [rand, readLabelRand]
    exact mix_self half fair
  change def_adv readLabel (plant mixedDescLaw) (rand mixedDescLaw) ≤ 0 at ht
  have hgap : def_adv readLabel (plant mixedDescLaw) (rand mixedDescLaw) = (1 / 4 : ℝ≥0) := by
    apply NNReal.eq
    rw [def_adv, hplant, hrand, Game.coe_advantage]
    change |(mix half fair (PMF.pure false) true).toReal - (fair true).toReal| =
      ((1 / 4 : ℝ≥0) : ℝ)
    rw [mix_apply_toReal]
    norm_num [fair, Cslib.Probability.PMF.uniformOfFintype_apply, PMF.pure_apply, half]
  rw [hgap] at ht
  norm_num at ht

private abbrev mixedDescSampler : def_algo 0 (localDescLength 1 1 1) :=
  ⟨1, (constBitCircuit 1 false).append
    (Circuit.wiring Boolean.signature (fun (_ : Fin 1) => (0 : Fin 1)))⟩

private theorem mixedDescSamplerLaw : lfnSamplerLaw mixedDescSampler = mixedDescLaw := by
  let chooseDesc (b : Bool) : LocalDesc 1 1 1 := if b then copyDesc else zeroDesc
  have heval (r : def_bits 1) : mixedDescSampler.run Fin.elim0 r = chooseDesc (r 0) := by
    funext i
    change Fin 2 at i
    fin_cases i
    · change false = chooseDesc (r 0) (0 : Fin 2)
      cases r 0 <;> rfl
    · change r 0 = chooseDesc (r 0) (1 : Fin 2)
      cases r 0 <;> rfl
  have hfair : (uniformBits 1).map (fun r => r 0) = Cslib.Probability.PMF.coin half := by
    rw [Cslib.Probability.PMF.coin_eq_uniformOfFintype (by rfl : (half : ℝ) = 1 / 2)]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool)
  change (uniformBits 1).map (fun r => mixedDescSampler.run Fin.elim0 r) = mixedDescLaw
  have hRun : (fun r : def_bits 1 => mixedDescSampler.run Fin.elim0 r) =
      chooseDesc ∘ (fun r : def_bits 1 => r 0) := funext heval
  rw [hRun, ← PMF.map_comp, hfair]
  change (Cslib.Probability.PMF.coin half).map chooseDesc =
    mix half (PMF.pure copyDesc) (PMF.pure zeroDesc)
  rw [mix_eq_coin_bind, PMF.map]
  congr 1
  funext b
  cases b <;> rfl

-- One fair tape bit yields the exact half-and-half law. Both examples use that same sampler.
example : asm_lfn (n := 1) (m := 1) (d := 1) (by decide) mixedDescSampler 0 half 5 0 := by
  simpa only [asm_lfn, mixedDescSamplerLaw] using mixedHalfSecure

example : ¬ asm_lfn (n := 1) (m := 1) (d := 1) (by decide) mixedDescSampler 0 1 5 0 := by
  simpa only [asm_lfn, mixedDescSamplerLaw] using mixedFullInsecure

-- The boundary mass is excluded even if the gap bound and test cap are vacuous.
example (Λ : PMF (LocalDesc 1 1 1)) :
    ¬ lfn_secure (n := 1) (m := 1) (d := 1) (by decide) Λ 0 0 0 1 := by
  rintro ⟨_, _, hmu, _⟩
  norm_num at hmu

-- The family laws are defined at the first positive length.
example (tau : ℝ) : lfnStretch 1 tau = 1 := by
  simp [lfnStretch]

example (delta : Set.Ioo (0 : ℝ) 1) :
    (lfnNoiseRate 1 (by decide) delta : ℝ) = 1 := by
  simp [lfnNoiseRate]

example {d : ℕ} {tau : ℝ} {S : LFNSamplerFamily d tau} {delta : Set.Ioo (0 : ℝ) 1}
    {mu0 : unitInterval} {c : ℝ} {onset b : ℕ} (h : LFNSubexpFamily S delta mu0 c onset b) :
    LFNPolyFamily S delta mu0 c b :=
  ⟨LFN.lfnSubexp_to_lfnPoly h.1, h.2⟩

end Obfuscation

end
