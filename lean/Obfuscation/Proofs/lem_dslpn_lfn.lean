module

public import Obfuscation.Statements.lem_dslpn_lfn
public import Obfuscation.Lib.LFNRank
public import Obfuscation.Lib.LFNReencoding
public import Obfuscation.Lib.LFN.Sampler
public import CslibFrontier.Computability.Circuit.Replication

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Replication` (`Circuit.eval_replicate_apply`,
`Circuit.size_parallelFamily`), `Cslib.Computability.Circuit.Synthesis` (`Synthesis.family`,
`Synthesis.exists_circuit_outputs`), `Cslib.Computability.Circuit.Boolean.Synthesis`
(`Synthesis.exists_mem`),
`CslibFrontier.Foundations.Data.BitString.Parity.DotProduct` (`BitString.dotProduct_eq_parityOn`),
`CslibFrontier.Computability.Circuit.Parallel` (`Circuit.eval_parallel`, `Circuit.size_parallel`),
`Mathlib.Data.Finset.Sort` (`Finset.orderEmbOfFin_apply`, `Finset.map_orderEmbOfFin_univ`),
and `Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_comp`).
-/

@[expose] public section

namespace Obfuscation

open Cslib Cslib.Circuits
open scoped NNReal

private def sparseAddressCandidates {n : ℕ} (b : Fin (lfnAddressWidth n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => lfnEncodeAddress i b = true

private def sparseAddressBit {n k : ℕ} (r : Fin k) (b : Fin (lfnAddressWidth n))
    (row : def_bits n) : Bool :=
  decide (∃ i ∈ sparseAddressCandidates b, lfnRankMark row i r = true)

private def sparseRowBlock {n k : ℕ} (row : def_bits n) : def_bits (localBlockLength n k) :=
  bitsAppend (BitString.blocksEquiv.symm fun r : Fin k => fun b => sparseAddressBit r b row)
    (lfnParityTable k)

private def sparseRowGateBound (n k : ℕ) : ℕ :=
  5 * n * k + 2 + k * lfnAddressWidth n * (n + 1) + 2 ^ k

private theorem sparseRowBlock_of_weight {n k : ℕ} (row : SparseRow n k) :
    sparseRowBlock (k := k) row.val =
      bitsAppend
        (BitString.blocksEquiv.symm fun r => lfnEncodeAddress
          ((sparseRowSupport row.val).orderEmbOfFin row.property r))
        (lfnParityTable k) := by
  have hAddresses :
      (fun (r : Fin k) b => sparseAddressBit r b row.val) =
        fun r => lfnEncodeAddress ((sparseRowSupport row.val).orderEmbOfFin row.property r) := by
    funext r b
    let j := (sparseRowSupport row.val).orderEmbOfFin row.property r
    have hAt : (sparseRowSupport row.val).sort[r.val]? = some j := by
      rw [List.getElem?_eq_some_iff]
      exact ⟨by simpa only [Finset.length_sort, row.property] using r.isLt,
        (Finset.orderEmbOfFin_apply _ row.property r).symm⟩
    have hPick : ∀ i, lfnRankMark row.val i r = true ↔ i = j := by
      intro i
      rw [lfnRankMark_iff_getElem?, hAt, Option.some_inj]
      exact eq_comm
    apply Bool.eq_iff_iff.mpr
    simp [sparseAddressBit, sparseAddressCandidates, hPick, j]
  rw [sparseRowBlock, hAddresses]

private theorem sparseRowCircuit_exists (n k : ℕ) :
    ∃ C : def_circuit n (localBlockLength n k),
      evalCircuit C = sparseRowBlock (k := k) ∧ C.size ≤ sparseRowGateBound n k := by
  let row : Fin n → BooleanFunction n := fun i x => x i
  let rankWires : Set (BooleanFunction n) :=
    Set.range fun p : Fin n × Fin k => fun x => lfnRankMark x p.1 p.2
  let W : Set (BooleanFunction n) := inputs n ∪ rankWires
  have hRank : Synthesis Boolean.interpretation (inputs n) rankWires (5 * n * k + 2) :=
    lfnRankMark_synthesis row (fun i => ⟨i, rfl⟩)
  have hBit (r : Fin k) (b : Fin (lfnAddressWidth n)) :
      Synthesis Boolean.interpretation W {sparseAddressBit r b} (n + 1) := by
    have hAvailable (i : Fin n) : (fun x : def_bits n => lfnRankMark x i r) ∈ W :=
      Set.mem_union_right _ (show _ ∈ rankWires from ⟨(i, r), rfl⟩)
    have hExists := Synthesis.exists_mem (s := W) (sparseAddressCandidates b)
      (fun i x => lfnRankMark x i r) (fun _ => 0)
      (fun i _ => Synthesis.of_mem (hAvailable i))
    have hAddress := hExists.congr_iff (g := sparseAddressBit r b) (fun x => by
      simp only [sparseAddressBit, decide_eq_true_eq])
    refine hAddress.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Nat.zero_add, Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.add_le_add_iff_right]
    simpa using Finset.card_le_univ (sparseAddressCandidates b)
  let cost : Fin (k * lfnAddressWidth n + 2 ^ k) → ℕ :=
    Fin.addCases (fun _ => n + 1) (fun _ => 1)
  have hOutput (p : Fin (k * lfnAddressWidth n + 2 ^ k)) :
      Synthesis Boolean.interpretation W {fun x => sparseRowBlock (k := k) x p} (cost p) := by
    induction p using Fin.addCases with
    | left p =>
      let q : Fin k × Fin (lfnAddressWidth n) := finProdFinEquiv.symm p
      simpa only [sparseRowBlock, bitsAppend, Fin.append_left, BitString.blocksEquiv_symm_apply,
        cost, Fin.addCases_left] using hBit q.1 q.2
    | right p =>
      simpa only [sparseRowBlock, bitsAppend, Fin.append_right, cost, Fin.addCases_right] using
        (Synthesis.const (s := W) (lfnParityTable k p))
  have hSynth := hRank.trans (Synthesis.family _ cost hOutput)
  have hBudget : ∑ p, cost p = k * lfnAddressWidth n * (n + 1) + 2 ^ k := by
    simp [cost, Fin.sum_univ_add]
  rw [hBudget, ← Nat.add_assoc] at hSynth
  obtain ⟨C, hC, hSize⟩ := hSynth.exists_circuit_outputs
  exact ⟨C, funext hC, hSize⟩

/-- The sparse parity description computes exactly the binary matrix product. -/
theorem sparseDescription_eval {n m k : ℕ} (hn : 0 < n) (A : SparseMat n m k) :
    localEval (m := m) (d := k) hn (sparseDescription A) = sparseMatEval A := by
  funext s j
  rw [sparseDescription, localEval_encode]
  simp only [lfnTableEval, lfnParityTable, lfnBinaryIndex, Equiv.symm_apply_apply, Fin.rev_rev,
    sparseMatEval, BitString.dotProduct_eq_parityOn, parity, parityOn_eq_sum]
  change (∑ r : Fin k, s ((sparseRowSupport (A j).val).orderEmbOfFin (A j).property r)) =
    ∑ i ∈ sparseRowSupport (A j).val, s i
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ _ (A j).property, Finset.sum_map]
  rfl

private theorem sparsePost_bound {n m k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (Desc : def_circuit (m * n) (localDescLength n m k))
    (hSize : Desc.size ≤ m * sparseRowGateBound n k) :
    ov_sp (n := n) (m := m) (k := k) Desc ≤ sparsePostBound n m k := by
  have hG : (sparsePostCircuit (n := n) (m := m) (k := k) Desc).size ≤
      m * sparseRowGateBound n k := by
    simpa only [sparsePostCircuit, Circuit.size_parallel, Circuit.size_wiring, Nat.add_zero] using hSize
  have hPorts := circuitSize_le_of_gateCount _ hG
  refine hPorts.trans ?_
  let L := lfnAddressWidth n
  change m * n + m + 2 * (m * (k * L + 2 ^ k) + m) +
    3 * (m * (5 * n * k + 2 + k * L * (n + 1) + 2 ^ k)) ≤
      64 * m * (n * k * (L + 1) + 2 ^ k)
  have hNk : n ≤ n * k := by exact Nat.le_mul_of_pos_right _ hk
  have hKL : k * L ≤ n * k * L := by
    have hnK : k ≤ n * k := Nat.le_mul_of_pos_left _ hn
    exact Nat.mul_le_mul_right L hnK
  have htable : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  calc
    _ = m * (n + 9 + 15 * (n * k) + 3 * (n * k * L) + 5 * (k * L) + 5 * 2 ^ k) := by ring
    _ ≤ m * (64 * (n * k * (L + 1) + 2 ^ k)) := by
      apply Nat.mul_le_mul_left
      rw [show n * k * (L + 1) = n * k * L + n * k by ring]
      simp only [Nat.mul_add]
      omega
    _ = _ := by ring

private theorem sparseDescriptionCircuit_exists {n m k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∃ Desc : def_circuit (m * n) (localDescLength n m k),
      (∀ A : SparseMat n m k, evalCircuit Desc (sparseMatEncode A) = sparseDescription A) ∧
      ov_sp (n := n) (m := m) (k := k) Desc ≤ sparsePostBound n m k := by
  obtain ⟨C, hEval, hSize⟩ := sparseRowCircuit_exists n k
  let Desc : def_circuit (m * n) (localDescLength n m k) := C.replicate m
  refine ⟨Desc, ?_, ?_⟩
  · intro A
    apply BitString.blocksEquiv.injective
    funext j i
    change evalCircuit (C.replicate m) (sparseMatEncode A) (finProdFinEquiv (j, i)) =
      BitString.block (sparseDescription A) j i
    have hRep : evalCircuit (C.replicate m) (sparseMatEncode A) (finProdFinEquiv (j, i)) =
        evalCircuit C (BitString.block (sparseMatEncode A) j) i :=
      Circuit.eval_replicate_apply C m Boolean.interpretation (sparseMatEncode A) j i
    have hRow : BitString.block (sparseMatEncode A) j = (A j).val :=
      congrFun (BitString.block_blocksEquiv_symm fun j => (A j).val) j
    let blocks : Fin m → def_bits (k * lfnAddressWidth n + 2 ^ k) := fun j =>
      bitsAppend
        (BitString.blocksEquiv.symm fun r => lfnEncodeAddress
          ((sparseRowSupport (A j).val).orderEmbOfFin (A j).property r))
        (lfnParityTable k)
    have hBlock : blocks j i = BitString.block (sparseDescription A) j i :=
      (congrFun (congrFun (BitString.block_blocksEquiv_symm blocks) j) i).symm
    refine hRep.trans ?_
    rw [hRow, hEval, sparseRowBlock_of_weight]
    exact hBlock
  · apply sparsePost_bound hn hk
    change (Circuit.replicate C m).size ≤ m * sparseRowGateBound n k
    rw [Circuit.replicate, Circuit.size_parallelFamily]
    simpa using Nat.mul_le_mul_left m hSize

theorem lem_dslpn_lfn : Statements.lem_dslpn_lfn := by
  intro n m k hn hm hk _hkn
  obtain ⟨Desc, hDesc, hCap⟩ := sparseDescriptionCircuit_exists (m := m) hn hk
  have transfer (Λ : PMF (SparseMat n m k)) (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0)
      (hSecure : dslpn_secure Λ eta mu (t + ov_sp (n := n) (m := m) (k := k) Desc) eps) :
      lfn_secure (m := m) (d := k) hn (Λ.map sparseDescription) eta mu t eps := by
    obtain ⟨_, _, _, hmu, G, B, hMix, hGame⟩ := hSecure
    refine lfn_secure_reencode hn hm hk hmu sparseMatEncode sparseMatEval sparseDescription
      (sparsePostCircuit Desc) (sparseDescription_eval hn) ?_ hMix hGame
    intro A y
    simp [sparsePostCircuit, Circuit.eval_parallel, Function.comp_def, hDesc]
  refine ⟨Desc, hDesc, hCap, transfer, ?_⟩
  intro S Λ sS eta mu t eps hSecure
  obtain ⟨hLaw, hSize, hGames⟩ := hSecure
  have hPost : lfnSamplerLaw (prgLFNSampler S Desc) = Λ.map sparseDescription := by
    rw [LFN.samplerPostLaw, hLaw]
    simp only [PMF.map_comp, Function.comp_def, hDesc]
  refine ⟨LFN.samplerPostBound S Desc hSize, hPost, ?_⟩
  unfold asm_lfn
  rw [hPost]
  exact transfer Λ eta mu t eps hGames

end Obfuscation

end
