module

public import Obfuscation.Statements.lem_prg_lfn
public import Obfuscation.Proofs.lem_coinfix
public import Obfuscation.Lib.LFNProcessing
public import Obfuscation.Lib.LFNProbeCircuit
public import Obfuscation.Lib.LFN.Sampler
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Foundations.Data.BitString.EssentialVars

/-!
Outside Lean: `CslibFrontier.Foundations.Data.BitString.EssentialVars`
(`BitString.mem_essVars_iff`, `BitString.eq_of_agree_on_essVars`),
`CslibFrontier.Probability.PMF.Bind` (`PMF.bind_congr_on_support`),
`Mathlib.Probability.ProbabilityMassFunction.Monad` (`PMF.bind_comm`),
`CslibFrontier.GameTheory.VonNeumannMorgenstern` (`mix_one`),
`Cslib.Computability.Circuit.Basic` (`Circuit.eval_mapInputs`) and
`Cslib.Computability.Circuit.Composition` (`Circuit.eval_append`).
-/

@[expose] public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits Cslib.GameTheory.VonNeumannMorgenstern
open scoped NNReal

private theorem prgPost_eval {w o m : ℕ} (Desc : def_circuit w o)
    (z y : def_bits m) (i : def_bits w) :
    evalCircuit (prgPostCircuit Desc z) (bitsAppend i y) =
      bitsAppend (evalCircuit Desc i) (lfnXor y z) := by
  simp only [prgPostCircuit, evalCircuit, Circuit.eval_append, Circuit.eval_mapInputs,
    eval_lfnFixedNoiseLabels]
  congr 1
  · congr 1
    funext j
    exact Fin.append_left i y j
  · congr 1
    funext j
    exact Fin.append_right i y j

private theorem prgPost_size {w o : ℕ} (m : ℕ) (Desc : def_circuit w o) :
    ov_prg m Desc ≤ circuitSize Desc + 5 * m := by
  apply Finset.sup_le
  intro z _
  have hz := circuitGateCost_lfnFixedNoiseLabels_le (w := w) z
  simp only [prgPostCircuit, circuitSize_eq_ports_add_gateCost, circuitGateCost_append,
    circuitGateCost_mapInputs]
  omega

private theorem prgPlanted_post {n m d w : ℕ} (hn : 0 < n)
    (I : def_algo 0 w) (E : def_circuit (w + n) m) (Desc : def_circuit w (localDescLength n m d))
    (hEval : ∀ i ∈ (lfnSamplerLaw I).support, localEval hn (evalCircuit Desc i) = localPRGEval E i)
    (eta : unitInterval) :
    processMixture (lfnBernoulli m eta) (fun _ => prgReal I E) (prgPostCircuit Desc) =
      lfnPlanted (m := m) (d := d) hn eta ((lfnSamplerLaw I).map (evalCircuit Desc)) := by
  simp only [processMixture, prgReal, lfnPlanted, lfnPlantedView, PMF.map, Function.comp_def,
    PMF.bind_bind, PMF.pure_bind, prgPost_eval, id_eq]
  rw [PMF.bind_comm (lfnBernoulli m eta) (lfnSamplerLaw I)]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro i hi
  rw [PMF.bind_comm (lfnBernoulli m eta) (uniformBits n), hEval i hi]

private theorem prgRand_post {n m d w : ℕ} (I : def_algo 0 w)
    (Desc : def_circuit w (localDescLength n m d)) (eta : unitInterval) :
    processMixture (lfnBernoulli m eta) (fun _ => prgRand (m := m) I) (prgPostCircuit Desc) =
      lfnRand (n := n) (m := m) (d := d) ((lfnSamplerLaw I).map (evalCircuit Desc)) := by
  have hmask (z : def_bits m) (i : def_bits w) :
      (uniformBits m).map (fun u => bitsAppend (evalCircuit Desc i) (lfnXor u z)) =
        (uniformBits m).map (bitsAppend (evalCircuit Desc i)) := by
    change (uniformBits m).map (bitsAppend (evalCircuit Desc i) ∘ fun u => lfnXor u z) = _
    rw [← PMF.map_comp, uniformBits_map_lfnXor]
  simp only [processMixture, prgRand, lfnRand, lfnRandomView, PMF.bind_map, PMF.map_bind,
    PMF.map_comp, Function.comp_def, id_eq, prgPost_eval, hmask, PMF.bind_const]

private theorem essVars_subset_of_determines {n : ℕ} (f : def_bits n → Bool)
    {T : Finset (Fin n)}
    (hT : ∀ x y, (∀ a ∈ T, x a = y a) → f x = f y) :
    BitString.essVars f ⊆ T := by
  intro a ha
  obtain ⟨x, hx⟩ := (BitString.mem_essVars_iff f a).mp ha
  by_contra hat
  apply hx
  exact hT _ _ fun b hb => (Function.update_of_ne (ne_of_mem_of_not_mem hb hat) _ _).symm

/-- Under d-locality, the weight-at-most-d probe pairs find exactly the essential addresses. -/
theorem prgProbeAddresses_eq_essVars {n m w d : ℕ}
    (E : def_circuit (w + n) m) (i : def_bits w) (j : Fin m)
    (hlocal : IsLocal d (localPRGEval E i)) :
    prgProbeAddresses E i d j = BitString.essVars (fun x => localPRGEval E i x j) := by
  let f := fun x => localPRGEval E i x j
  have hclear (A : Finset (Fin n)) (a : Fin n) :
      (fun b => decide (b ∈ A.erase a)) =
        Function.update (fun b => decide (b ∈ A)) a false := by
    funext b
    by_cases hba : b = a
    · subst b
      simp
    · simp [hba]
  ext a
  simp only [prgProbeAddresses, Finset.mem_filter, Finset.mem_univ, true_and, BitString.mem_essVars_iff]
  change (∃ A ∈ prgProbeSets n d, a ∈ A ∧ f (fun b => decide (b ∈ A)) ≠
    f (fun b => decide (b ∈ A.erase a))) ↔
      ∃ x, f x ≠ f (Function.update x a (!x a))
  constructor
  · rintro ⟨A, _, ha, hdiff⟩
    refine ⟨fun b => decide (b ∈ A), ?_⟩
    simpa only [decide_eq_true ha, Bool.not_true, ← hclear A a] using hdiff
  · rintro ⟨x, hx⟩
    obtain ⟨T, hcard, hT⟩ := hlocal j
    have ha := essVars_subset_of_determines f hT
      ((BitString.mem_essVars_iff f a).mpr ⟨x, hx⟩)
    have hflip : ∃ x, x a = true ∧ f x ≠ f (Function.update x a false) := by
      cases hxa : x a
      · refine ⟨Function.update x a true, Function.update_self _ _ _, ?_⟩
        have hreset : Function.update (Function.update x a true) a false = x := by
          rw [Function.update_idem, ← hxa, Function.update_eq_self]
        rw [hreset]
        have hx' : f x ≠ f (Function.update x a true) := by
          simpa only [hxa, Bool.not_false] using hx
        exact hx'.symm
      · exact ⟨x, hxa, by simpa only [hxa, Bool.not_true] using hx⟩
    obtain ⟨x, hxa, hx⟩ := hflip
    let A := T.filter fun b => x b = true
    have hA : a ∈ A := Finset.mem_filter.mpr ⟨ha, hxa⟩
    have hxA (b : Fin n) (hb : b ∈ T) : x b = decide (b ∈ A) := by
      cases hxb : x b <;> simp [A, hb, hxb]
    have hbefore := hT x (fun b => decide (b ∈ A)) hxA
    have hafter : f (Function.update x a false) = f (fun b => decide (b ∈ A.erase a)) := by
      rw [hclear A a]
      apply hT
      intro b hb
      by_cases hba : b = a
      · subst b
        simp
      · simp only [Function.update_of_ne hba, hxA b hb]
    exact ⟨A, (mem_prgProbeSets_iff A).mpr ((Finset.card_filter_le _ _).trans hcard), hA,
      fun he => hx (hbefore.trans (he.trans hafter.symm))⟩

private theorem prgTableSeed_agrees {n d : ℕ} (hn : 0 < n)
    (as : List (Fin n)) (hlen : as.length ≤ d) (s : def_bits n) (a : Fin n) (ha : a ∈ as) :
    prgTableSeed (d := d) as (lfnBinaryIndex (fun r => s (as.getD r.val ⟨0, hn⟩))) a = s a := by
  have hbit (r : Fin d) : (BitString.equivFin d).symm
      (lfnBinaryIndex (fun q : Fin d => s (as.getD q.val ⟨0, hn⟩))) r.rev =
        s (as.getD r.val ⟨0, hn⟩) := by
    simp only [lfnBinaryIndex, Equiv.symm_apply_apply, Fin.rev_rev]
  unfold prgTableSeed
  simp only [hbit]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hbtrue⟩
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨hget, hseed⟩ := Bool.and_eq_true_iff.mp hbtrue
    have heq := (beq_iff_eq.mp hget)
    simpa only [List.getD_eq_getElem?_getD, heq, Option.getD_some] using hseed
  · intro hs
    obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hget
    let r : Fin d := ⟨k, hk.trans_le hlen⟩
    refine ⟨_, List.mem_ofFn.mpr ⟨r, rfl⟩, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hget, ?_⟩⟩
    simpa only [r, List.getD_eq_getElem?_getD, hget, Option.getD_some] using hs

/-- At a d-local index, evaluating the probed description agrees with the indexed evaluator on
every seed. -/
theorem prgProbed_eval {n m d w : ℕ} (hn : 0 < n)
    (E : def_circuit (w + n) m) (i : def_bits w) (hlocal : IsLocal d (localPRGEval E i)) :
    localEval (m := m) (d := d) hn (prgProbedDescription (d := d) hn E i) = localPRGEval E i := by
  funext s j
  let f := fun x => localPRGEval E i x j
  let A := prgProbeAddresses E i d j
  have hA : A = BitString.essVars f := prgProbeAddresses_eq_essVars E i j hlocal
  obtain ⟨T, hcard, hT⟩ := hlocal j
  have hlen : A.sort.length ≤ d := by
    rw [Finset.length_sort, hA]
    exact (Finset.card_le_card (essVars_subset_of_determines f hT)).trans hcard
  let addresses := prgAddressList E d j i
  let reconstructed : def_bits n := prgTableSeed (d := d) addresses
    (lfnBinaryIndex (fun r : Fin d => s (addresses.getD r.val ⟨0, hn⟩)))
  have heval :
      localEval (m := m) (d := d) hn (prgProbedDescription (d := d) hn E i) s j =
        f reconstructed := by
    simp only [prgProbedDescription, localEval_encode, lfnTableEval, f, reconstructed, addresses]
  have htake : addresses = A.sort := List.take_of_length_le hlen
  have hlength : addresses.length ≤ d := htake ▸ hlen
  have hagree : ∀ a ∈ BitString.essVars f, reconstructed a = s a := by
    intro a ha
    have hmem : a ∈ addresses := by simpa only [htake, Finset.mem_sort, hA] using ha
    exact prgTableSeed_agrees (n := n) (d := d) hn addresses hlength s a hmem
  exact heval.trans (BitString.eq_of_agree_on_essVars f hagree)

theorem lem_prg_lfn : Statements.lem_prg_lfn := by
  intro n m d w sI sE hn I E hm hd hI hE hlocal
  obtain ⟨Desc, hDesc, hSize⟩ := prgProbeCircuit hn hd E hE
  have hEval (i : def_bits w) (hi : i ∈ (lfnSamplerLaw I).support) :
      localEval (m := m) (d := d) hn (evalCircuit Desc i) = localPRGEval E i := by
    rw [hDesc]
    exact prgProbed_eval hn E i (hlocal i hi)
  have hBound := LFN.samplerPostBound I Desc hI
  have hLaw := LFN.samplerPostLaw I Desc
  refine ⟨Desc, hDesc, hEval, hSize, prgPost_size m Desc, hBound, hLaw, ?_⟩
  intro eta t eps hprg
  let G := (lfnSamplerLaw I).map (evalCircuit Desc)
  refine ⟨hm, hd, by norm_num, G, G, hLaw.trans (mix_one _ _).symm, ?_⟩
  have htest := lem_coinfix (lfnBernoulli m eta) (fun _ => prgReal I E)
    (fun _ => prgRand (m := m) I) (prgPostCircuit Desc) (c := ov_prg m Desc) (t := t) (eps := eps)
    (fun z _ => ⟨Finset.le_sup (f := fun z => circuitSize (prgPostCircuit Desc z)) (Finset.mem_univ z), hprg⟩)
  rwa [prgPlanted_post hn I E Desc hEval eta, prgRand_post I Desc eta] at htest

end Obfuscation

end
