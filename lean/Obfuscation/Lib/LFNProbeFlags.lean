module

public import Obfuscation.Defs.LFN.PRGDesc
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Circuit.Synthesis
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace Obfuscation

open Cslib Cslib.Circuits

/-- The probe supports are exactly the sets of weight at most `d`. -/
theorem mem_prgProbeSets_iff {n d : ℕ} (S : Finset (Fin n)) :
    S ∈ prgProbeSets n d ↔ S.card ≤ d := by
  simp [prgProbeSets, Finset.mem_biUnion]

/-- The number of probes of weight at most `d` is at most `(d + 1) * n ^ d`. -/
theorem prgProbeSets_card_le {n d : ℕ} (hn : 0 < n) :
    (prgProbeSets n d).card ≤ (d + 1) * n ^ d := by
  have perWeight (r : ℕ) (hr : r ∈ Finset.range (d + 1)) :
      ((Finset.univ : Finset (Fin n)).powersetCard r).card ≤ n ^ d := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow n r).trans
      (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
  simpa only [prgProbeSets, Finset.card_range] using
    Finset.card_biUnion_le_card_mul (Finset.range (d + 1))
      (fun r => (Finset.univ : Finset (Fin n)).powersetCard r) (n ^ d) perWeight

private def probeWires {n m w : ℕ} (E : def_circuit (w + n) m) (S : Finset (Fin n)) :
    Set (BooleanFunction w) :=
  Set.range fun (j : Fin m) (I : def_bits w) =>
    localPRGEval E I (fun a => decide (a ∈ S)) j

private def probeOutputs {n m w : ℕ} (E : def_circuit (w + n) m) (d : ℕ) :
    Set (BooleanFunction w) :=
  ⋃ S ∈ prgProbeSets n d, probeWires E S

private theorem oneProbe_synthesis {n m w sE : ℕ} (E : def_circuit (w + n) m)
    (hE : circuitSize E ≤ sE) (S : Finset (Fin n)) :
    Synthesis Boolean.interpretation (inputs w) (probeWires E S) (sE + 2) := by
  let subst : Fin (w + n) → Fin w ⊕ Bool :=
    Fin.addCases Sum.inl (fun a => Sum.inr (decide (a ∈ S)))
  let fixed : def_circuit w m := E.comp (Boolean.substituteCircuit subst)
  have heval (I : def_bits w) : evalCircuit fixed I = localPRGEval E I (fun a => decide (a ∈ S)) := by
    simp only [fixed, evalCircuit, Circuit.eval_comp, Boolean.eval_substituteCircuit, localPRGEval]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [subst, Boolean.substitute, bitsAppend]
  have hs : Synthesis Boolean.interpretation (inputs w)
      (Set.range fun (j : Fin m) (I : def_bits w) => evalCircuit fixed I j) fixed.size :=
    Synthesis.circuit fixed (fun i (I : def_bits w) => I i) (fun i => ⟨i, rfl⟩)
  refine hs.mono Set.Subset.rfl ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨j, funext fun I => congrFun (heval I) j⟩
  · simp only [fixed, Circuit.size_comp, Boolean.size_substituteCircuit]
    have h := (gateCount_le_circuitSize E).trans hE
    omega

private theorem probeOutputs_synthesis {n m w d sE : ℕ}
    (E : def_circuit (w + n) m) (hE : circuitSize E ≤ sE) :
    Synthesis Boolean.interpretation (inputs w) (probeOutputs E d)
      ((prgProbeSets n d).card * (sE + 2)) := by
  simpa only [probeOutputs, Finset.sum_const, Nat.nsmul_eq_mul] using
    Synthesis.biUnion (prgProbeSets n d) (probeWires E) (fun _ => sE + 2)
      (fun S _ => oneProbe_synthesis E hE S)

private theorem probeOutput_mem {n m w d : ℕ} (E : def_circuit (w + n) m)
    {S : Finset (Fin n)} (hS : S ∈ prgProbeSets n d) (j : Fin m) :
    (fun I : def_bits w => localPRGEval E I (fun a => decide (a ∈ S)) j) ∈ probeOutputs E d := by
  exact Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨hS, ⟨j, rfl⟩⟩⟩

private theorem xor_true_iff_ne (b c : Bool) : (b ^^ c) = true ↔ b ≠ c := by
  cases b <;> cases c <;> decide

private theorem oneProbeFlag_synthesis {n m w d : ℕ} (E : def_circuit (w + n) m)
    (p : Fin m × Fin n) :
    Synthesis Boolean.interpretation (inputs w ∪ probeOutputs E d)
      {fun I : def_bits w => decide (p.2 ∈ prgProbeAddresses E I d p.1)}
      (5 * (prgProbeSets n d).card + 1) := by
  let probes := (prgProbeSets n d).filter fun S => p.2 ∈ S
  let difference (S : Finset (Fin n)) : BooleanFunction w := fun I =>
    localPRGEval E I (fun a => decide (a ∈ S)) p.1 ^^
      localPRGEval E I (fun a => decide (a ∈ S.erase p.2)) p.1
  have hxor (S : Finset (Fin n)) (hS : S ∈ probes) :
      Synthesis Boolean.interpretation (inputs w ∪ probeOutputs E d) {difference S} 4 := by
    have hmem : S ∈ prgProbeSets n d := (Finset.mem_filter.mp hS).1
    have herase : S.erase p.2 ∈ prgProbeSets n d :=
      (mem_prgProbeSets_iff _).mpr
        (Finset.card_erase_le.trans ((mem_prgProbeSets_iff _).mp hmem))
    exact (Synthesis.of_mem (Set.mem_union_right _ (probeOutput_mem E hmem p.1))).xor
      (Synthesis.of_mem (Set.mem_union_right _ (probeOutput_mem E herase p.1)))
  obtain ⟨flag, hflag, hs⟩ := Synthesis.exists_exists_mem (s := inputs w ∪ probeOutputs E d)
    probes difference (Finset.card_filter_le _ _) hxor
  rw [Nat.mul_comm 5]
  refine Synthesis.congr_iff hs (fun I => ?_)
  rw [hflag, decide_eq_true_eq]
  simp only [prgProbeAddresses, Finset.mem_filter, Finset.mem_univ, true_and, probes,
    difference, xor_true_iff_ne, and_assoc]

/-- Make every locality flag available with one evaluator copy per probe and bounded
disjunctions of probe differences for each output and address. -/
theorem prgProbeFlags_synthesis {n m w d sE : ℕ} (E : def_circuit (w + n) m)
    (hE : circuitSize E ≤ sE) :
    Synthesis Boolean.interpretation (inputs w)
      (Set.range fun (p : Fin m × Fin n) (I : def_bits w) =>
        decide (p.2 ∈ prgProbeAddresses E I d p.1))
      ((prgProbeSets n d).card * (sE + 2) + m * n * (5 * (prgProbeSets n d).card + 1)) := by
  have hflags : Synthesis Boolean.interpretation (inputs w ∪ probeOutputs E d)
      (Set.range fun (p : Fin m × Fin n) (I : def_bits w) =>
        decide (p.2 ∈ prgProbeAddresses E I d p.1))
      (m * n * (5 * (prgProbeSets n d).card + 1)) := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] using
      Synthesis.family _ (fun _ : Fin m × Fin n => 5 * (prgProbeSets n d).card + 1)
        (oneProbeFlag_synthesis E)
  exact (probeOutputs_synthesis E hE).trans hflags

end Obfuscation

end
