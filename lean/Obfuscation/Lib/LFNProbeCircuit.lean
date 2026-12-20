module

public import Obfuscation.Lib.LFNProbeFlags
public import Obfuscation.Lib.LFNRank
public import Obfuscation.Lib.CircuitSize
public import CslibFrontier.Computability.Circuit.Synthesis
public import CslibFrontier.Foundations.Data.BitString.Binary

@[expose] public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits

private def probedRank {n m d w : ℕ} (E : def_circuit (w + n) m)
    (j : Fin m) (a : Fin n) (r : Fin d) (I : def_bits w) : Bool :=
  lfnRankMark (fun b => decide (b ∈ prgProbeAddresses E I d j)) a r

private theorem probedRank_iff {n m d w : ℕ} (E : def_circuit (w + n) m)
    (j : Fin m) (a : Fin n) (r : Fin d) (I : def_bits w) :
    probedRank E j a r I = true ↔ (prgAddressList E d j I)[r.val]? = some a := by
  rw [probedRank, lfnRankMark_iff_getElem?, prgAddressList, List.getElem?_take_of_lt r.isLt]
  have h : sparseRowSupport (fun b => decide (b ∈ prgProbeAddresses E I d j)) =
      prgProbeAddresses E I d j := by
    ext b
    simp [sparseRowSupport]
  rw [h]

private theorem probedRanks_synthesis {n m d w : ℕ} (E : def_circuit (w + n) m)
    {sources : Set (BooleanFunction w)}
    (hflags : ∀ j a, (fun I => decide (a ∈ prgProbeAddresses E I d j)) ∈ sources) :
    Synthesis Boolean.interpretation sources
      (Set.range fun p : Fin m × (Fin n × Fin d) => probedRank E p.1 p.2.1 p.2.2)
      (m * (5 * n * d + 2)) := by
  have h (j : Fin m) := lfnRankMark_synthesis (k := d)
    (fun a I => decide (a ∈ prgProbeAddresses E I d j)) (hflags j)
  have hall := Synthesis.iUnion
    (fun j : Fin m => Set.range fun p : Fin n × Fin d => probedRank E j p.1 p.2)
    (fun _ => 5 * n * d + 2) h
  refine hall.mono Set.Subset.rfl ?_ (by simp)
  rintro _ ⟨⟨j, p⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨j, ⟨p, rfl⟩⟩

private def probedAddressBit {n m d w : ℕ} (hn : 0 < n) (E : def_circuit (w + n) m)
    (j : Fin m) (r : Fin d) (b : Fin (lfnAddressWidth n)) (I : def_bits w) : Bool :=
  lfnEncodeAddress ((prgAddressList E d j I).getD r.val ⟨0, hn⟩) b

private theorem probedAddressBit_synthesis {n m d w : ℕ} (hn : 0 < n) (E : def_circuit (w + n) m)
    (j : Fin m) (r : Fin d) (b : Fin (lfnAddressWidth n))
    {sources : Set (BooleanFunction w)}
    (hranks : ∀ a, probedRank E j a r ∈ sources) :
    Synthesis Boolean.interpretation sources {probedAddressBit hn E j r b} (n + 1) := by
  let addresses := (Finset.univ : Finset (Fin n)).filter fun a => lfnEncodeAddress a b = true
  have hs := Synthesis.exists_mem addresses (fun a => probedRank E j a r) (fun _ => 0)
    (fun a _ => Synthesis.of_mem (hranks a))
  refine (Synthesis.congr_iff hs (fun I => ?_)).mono Set.Subset.rfl Set.Subset.rfl ?_
  · simp only [decide_eq_true_eq, probedRank_iff, probedAddressBit, List.getD_eq_getElem?_getD]
    cases h : (prgAddressList E d j I)[r.val]? with
    | none =>
      have hzero : lfnEncodeAddress (⟨0, hn⟩ : Fin n) b = false := by
        simp [lfnEncodeAddress]
      simp [hzero]
    | some a =>
      simp [addresses, and_comm]
  · simp only [Nat.zero_add, Finset.sum_const, nsmul_eq_mul, Nat.mul_one]
    change addresses.card + 1 ≤ n + 1
    simpa only [Fintype.card_fin] using Nat.add_le_add_right (Finset.card_le_univ addresses) 1

private theorem probedTableSeed_synthesis {n m d w : ℕ} (E : def_circuit (w + n) m)
    (j : Fin m) (entry : Fin (2 ^ d)) (a : Fin n) {sources : Set (BooleanFunction w)}
    (hranks : ∀ r : Fin d, probedRank E j a r ∈ sources) :
    Synthesis Boolean.interpretation sources {fun I => prgTableSeed (d := d) (prgAddressList E d j I) entry a} (d + 1) := by
  let ranks := (Finset.univ : Finset (Fin d)).filter fun r =>
    (BitString.equivFin d).symm entry r.rev = true
  have hs := Synthesis.exists_mem ranks (fun r => probedRank E j a r) (fun _ => 0)
    (fun r _ => Synthesis.of_mem (hranks r))
  refine (Synthesis.congr_iff hs (fun I => ?_)).mono Set.Subset.rfl Set.Subset.rfl ?_
  · simp only [decide_eq_true_eq, prgTableSeed, probedRank_iff, List.any_eq_true, List.mem_ofFn,
      id_eq, ranks, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, htable, hget⟩
      exact ⟨_, ⟨r, rfl⟩, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hget, htable⟩⟩
    · rintro ⟨_, ⟨r, rfl⟩, h⟩
      obtain ⟨hget, htable⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨r, htable, beq_iff_eq.mp hget⟩
  · simp only [Nat.zero_add, Finset.sum_const, nsmul_eq_mul, Nat.mul_one]
    change ranks.card + 1 ≤ d + 1
    simpa only [Fintype.card_fin] using Nat.add_le_add_right (Finset.card_le_univ ranks) 1

private theorem probedTableEntry_synthesis {n m d w sE : ℕ}
    (E : def_circuit (w + n) m) (hE : circuitSize E ≤ sE)
    (j : Fin m) (entry : Fin (2 ^ d)) {sources : Set (BooleanFunction w)}
    (hinputs : inputs w ⊆ sources)
    (hranks : ∀ a (r : Fin d), probedRank E j a r ∈ sources) :
    Synthesis Boolean.interpretation sources
      {fun I => localPRGEval E I (prgTableSeed (d := d) (prgAddressList E d j I) entry) j}
      (n * (d + 1) + sE) := by
  let seed (a : Fin n) (I : def_bits w) := prgTableSeed (d := d) (prgAddressList E d j I) entry a
  have hSeed : Synthesis Boolean.interpretation sources (Set.range seed) (n * (d + 1)) := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
      Synthesis.family seed (fun _ => d + 1) (fun a => probedTableSeed_synthesis E j entry a (hranks a))
  let feed : Fin (w + n) → BooleanFunction w :=
    Fin.addCases (fun a I => I a) seed
  have hfeed (a : Fin (w + n)) : feed a ∈ sources ∪ Set.range seed := by
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · exact Set.mem_union_left _ (hinputs ⟨b, by simp only [feed, Fin.addCases_left]⟩)
    · exact Set.mem_union_right _ ⟨b, by simp only [feed, Fin.addCases_right]⟩
  have hFeedEq (I : def_bits w) : (fun a => feed a I) = bitsAppend I (fun a => seed a I) := by
    funext a
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · simp only [feed, Fin.addCases_left, bitsAppend, Fin.append_left]
    · simp only [feed, Fin.addCases_right, bitsAppend, Fin.append_right]
  have hEval := Synthesis.circuit (I := Boolean.interpretation) E feed hfeed
  refine hSeed.trans (hEval.mono Set.Subset.rfl ?_
    ((gateCount_le_circuitSize E).trans hE))
  apply Set.singleton_subset_iff.mpr
  refine ⟨j, ?_⟩
  funext I
  change evalCircuit E (fun a => feed a I) j = _
  rw [hFeedEq]
  rfl

private theorem prgProbed_outputs {n m d w : ℕ} (hn : 0 < n) (E : def_circuit (w + n) m)
    {targets : Set (BooleanFunction w)}
    (haddr : ∀ j (r : Fin d) b, probedAddressBit hn E j r b ∈ targets)
    (htable : ∀ j (entry : Fin (2 ^ d)),
      (fun I => localPRGEval E I (prgTableSeed (d := d) (prgAddressList E d j I) entry) j) ∈ targets) :
    Set.range (fun k I => prgProbedDescription (d := d) hn E I k) ⊆ targets := by
  rintro _ ⟨k, rfl⟩
  let pos : Fin m × Fin (d * lfnAddressWidth n + 2 ^ d) := finProdFinEquiv.symm k
  change (fun I => bitsAppend (BitString.blocksEquiv.symm fun r =>
    lfnEncodeAddress ((prgAddressList E d pos.1 I).getD r.val ⟨0, hn⟩))
      (fun entry => localPRGEval E I (prgTableSeed (d := d) (prgAddressList E d pos.1 I) entry) pos.1)
        pos.2) ∈ targets
  generalize pos.2 = b
  refine Fin.addCases (fun a => ?_) (fun entry => ?_) b
  · simp only [bitsAppend, Fin.append_left]
    let addr : Fin d × Fin (lfnAddressWidth n) := finProdFinEquiv.symm a
    exact haddr pos.1 addr.1 addr.2
  · simp only [bitsAppend, Fin.append_right]
    exact htable pos.1 entry

private theorem probedDesc_synthesis {n m d w sE : ℕ} (hn : 0 < n)
    (E : def_circuit (w + n) m) (hE : circuitSize E ≤ sE) :
    Synthesis Boolean.interpretation (inputs w)
      (Set.range (fun k I => prgProbedDescription (d := d) hn E I k))
      (((prgProbeSets n d).card * (sE + 2) + m * n * (5 * (prgProbeSets n d).card + 1)) +
        m * (5 * n * d + 2) + (m * d * lfnAddressWidth n * (n + 1) +
          m * 2 ^ d * (n * (d + 1) + sE))) := by
  let flags := Set.range (fun (p : Fin m × Fin n) (I : def_bits w) =>
    decide (p.2 ∈ prgProbeAddresses E I d p.1))
  let ranks := Set.range (fun p : Fin m × (Fin n × Fin d) => probedRank E p.1 p.2.1 p.2.2)
  let wires := inputs w ∪ (flags ∪ ranks)
  have hflags := prgProbeFlags_synthesis (d := d) E hE
  have hranks := probedRanks_synthesis (d := d) E (sources := inputs w ∪ flags)
    (fun j a => Set.mem_union_right _ ⟨(j, a), rfl⟩)
  have hRank (j : Fin m) (a : Fin n) (r : Fin d) : probedRank E j a r ∈ wires :=
    Set.mem_union_right _ (Set.mem_union_right _ ⟨(j, a, r), rfl⟩)
  let addr (p : Fin m × (Fin d × Fin (lfnAddressWidth n))) :=
    probedAddressBit hn E p.1 p.2.1 p.2.2
  have hAddr : Synthesis Boolean.interpretation wires (Set.range addr)
      (m * d * lfnAddressWidth n * (n + 1)) := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_assoc] using
      Synthesis.family addr (fun _ => n + 1) (fun p =>
        probedAddressBit_synthesis hn E p.1 p.2.1 p.2.2 (fun a => hRank p.1 a p.2.1))
  let table (p : Fin m × Fin (2 ^ d)) (I : def_bits w) :=
    localPRGEval E I (prgTableSeed (d := d) (prgAddressList E d p.1 I) p.2) p.1
  have hTable : Synthesis Boolean.interpretation wires (Set.range table)
      (m * 2 ^ d * (n * (d + 1) + sE)) := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] using
      Synthesis.family table (fun _ => n * (d + 1) + sE) (fun p =>
        probedTableEntry_synthesis E hE p.1 p.2 Set.subset_union_left (hRank p.1))
  exact (hflags.comp hranks).trans ((hAddr.union hTable).mono Set.Subset.rfl
    (prgProbed_outputs hn E
      (fun j r b => Set.mem_union_left _ ⟨(j, r, b), rfl⟩)
      (fun j entry => Set.mem_union_right _ ⟨(j, entry), rfl⟩)) le_rfl)

/-- The circuit implements the full probing description algorithm with the stated size bound. -/
theorem prgProbeCircuit {n m d w sE : ℕ} (hn : 0 < n) (hd : 0 < d)
    (E : def_circuit (w + n) m) (hE : circuitSize E ≤ sE) :
    ∃ Desc : def_circuit w (localDescLength n m d),
      (∀ I : def_bits w, evalCircuit Desc I = prgProbedDescription (d := d) hn E I) ∧
      circuitSize Desc ≤ prgDescBound n d sE m := by
  obtain ⟨C, hC, hGate⟩ := (probedDesc_synthesis (d := d) hn E hE).exists_circuit_outputs
  refine ⟨C, hC, ?_⟩
  let p := (2 ^ d + 1) * (n ^ d + sE + m + 1)
  let P := (prgProbeSets n d).card
  have hp : 0 < p := by dsimp [p]; positivity
  have hright : n ^ d + sE + m + 1 ≤ p := by
    dsimp [p]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hleft : 2 ^ d + 1 ≤ p := by
    dsimp [p]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hP : P ≤ p :=
    (prgProbeSets_card_le hn).trans (Nat.mul_le_mul (by have := Nat.lt_two_pow_self (n := d); omega)
      (by omega))
  have hd' : d ≤ p := by have := Nat.lt_two_pow_self (n := d); omega
  have hm' : m ≤ p := by omega
  have hsE' : sE ≤ p := by omega
  have hw : w ≤ p := by
    have hports := (ports_le_circuitSize E).trans hE
    omega
  have hn' : n ≤ p := calc
    n = n ^ 1 := by simp
    _ ≤ n ^ d := Nat.pow_le_pow_right hn hd
    _ ≤ p := by omega
  have hL : lfnAddressWidth n ≤ p :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le).trans hn'
  have htables : 2 ^ d ≤ p := by omega
  have hp2 : 0 < p ^ 2 := by positivity
  have hp_le_sq : p ≤ p ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
  have hp_le_four : p ≤ p ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (by decide : 1 ≤ 4)
  have hp_sq_le_four : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by decide)
  have hp_cu_le_four : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp (by decide)

  have hProbe : P * (sE + 2) ≤ 3 * p ^ 2 := calc
    _ ≤ p * (3 * p) := Nat.mul_le_mul hP (by omega)
    _ = _ := by ring
  have hFlags : m * n * (5 * P + 1) ≤ 6 * p ^ 3 := calc
    _ ≤ p * p * (6 * p) := Nat.mul_le_mul (Nat.mul_le_mul hm' hn') (by omega)
    _ = _ := by ring
  have hRank : m * (5 * n * d + 2) ≤ 7 * p ^ 3 := calc
    _ ≤ p * (5 * (p * p) + 2) := Nat.mul_le_mul hm'
      (by simpa only [Nat.mul_assoc] using
        Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.mul_le_mul hn' hd')) 2)
    _ ≤ p * (7 * p ^ 2) := Nat.mul_le_mul_left p (by rw [← pow_two]; omega)
    _ = _ := by ring
  have hAddr : m * d * lfnAddressWidth n * (n + 1) ≤ 2 * p ^ 4 := calc
    _ ≤ p * p * p * (2 * p) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm' hd') hL) (by omega)
    _ = _ := by ring
  have hTable : m * 2 ^ d * (n * (d + 1) + sE) ≤ 2 * p ^ 4 := calc
    _ ≤ p * p * (p * p + p) :=
      Nat.mul_le_mul (Nat.mul_le_mul hm' htables)
        (Nat.add_le_add (Nat.mul_le_mul hn' (by have := Nat.lt_two_pow_self (n := d); omega)) hsE')
    _ ≤ p * p * (2 * p ^ 2) := Nat.mul_le_mul_left _ (by rw [← pow_two]; omega)
    _ = _ := by ring
  have hOut : localDescLength n m d ≤ 2 * p ^ 3 := calc
    _ ≤ p * (p * p + p) :=
      Nat.mul_le_mul hm' (Nat.add_le_add (Nat.mul_le_mul hd' hL) htables)
    _ ≤ p * (2 * p ^ 2) := Nat.mul_le_mul_left _ (by rw [← pow_two]; omega)
    _ = _ := by ring
  have hg : C.size ≤ 20 * p ^ 4 := by
    change C.size ≤ P * (sE + 2) + m * n * (5 * P + 1) +
      m * (5 * n * d + 2) + (m * d * lfnAddressWidth n * (n + 1) +
        m * 2 ^ d * (n * (d + 1) + sE)) at hGate
    omega
  have hSize := circuitSize_le_of_gateCount C hg
  have hBound : prgDescBound n d sE m = 256 * p ^ 4 := by unfold prgDescBound p; ring
  rw [hBound]
  omega

end Obfuscation

end
