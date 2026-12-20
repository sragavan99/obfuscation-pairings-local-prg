module

public import Obfuscation.Statements.cor_decision_sparse_lpn
public import Obfuscation.Proofs.lem_dslpn_lfn
public import Obfuscation.Proofs.lem_lfn_mono
public import Obfuscation.Proofs.lem_lfn_to_sprg
public import Obfuscation.Proofs.thm_main
public import Obfuscation.Lib.SPRG.MainRegimeSecurity
public import Obfuscation.Lib.SPRG.SubexponentialReserve
public import Obfuscation.Lib.SPRG.SparseSampler
public import Obfuscation.Lib.SPRG.SparseRowLaw
public import Obfuscation.Lib.SPRG.SparseParityCircuit
public import Obfuscation.Lib.CompilerProof.TwoStageSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Outside Lean: circuit evaluation and finite PMF functoriality
(CslibFrontier.Computability.Circuit.Parallel, Circuit.eval_parallel and
Mathlib.Probability.ProbabilityMassFunction.Constructions, PMF.map_comp),
Mathlib real and natural power arithmetic for the size and gap comparisons,
Mathlib.Algebra.Order.Ring.Pow (`one_add_mul_le_pow`), and
Mathlib.Analysis.SpecificLimits.Normed (`tendsto_pow_const_div_const_pow_of_one_lt`).
The printer uses `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic`
(`Decoder.decode_enc`), `CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.computableInPolyTime_code_comp`), and the multitape `Complexity.PolyTime.List`
and `Complexity.PolyTime.Nat.Div` modules for `ComputableInPolyTime.length_list` and unary division.

The concrete and family transfers use the existing parity encoding,
the mixture characterization with the same good component, and the
structured-seed generator and Theorem 1 interfaces.
Both regimes are derived from the concrete guarantee of the chosen construction.
The strict ideal-row sampler uses the compiled unranker, exact residue law,
and the characterization of a good component by pointwise domination.
The parity-description printer composes the supplied sampler code with the
prefix-count encoder. Its width is recovered from the supplied sampler's output list.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib.Circuits
open Turing.MultiTapeTM
open scoped NNReal
open Obfuscation.Statements (subexponentialGap subexponentialTestSize)

private theorem encodingSourceAt {k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho}
    {E : SparseLPNEncoding L} (hE : E.Valid) (hk : 0 < k)
    (delta : Set.Ioo (0 : ℝ) 1) (b : ℕ) (mu : unitInterval)
    (n t : ℕ) (hn : 0 < n) (eps : ℝ≥0) (h :
      L.SourceAt delta b mu n
        (t + ov_sp (n := n) (m := lfnStretch n rho) (k := k) (E.description n)) eps) :
    asm_lfn (m := lfnStretch n rho) (d := k) hn (E.lfnSampler n hn)
      (lfnNoiseRate n hn delta) mu t eps := by
  obtain ⟨_, hkn, hLaw, _, hm, _, _, hmu, G, B, hMix, hGames⟩ := h
  obtain ⟨hDesc, _, hSampler⟩ := hE.2.2 n hn hkn
  rw [hSampler hn]
  unfold asm_lfn
  rw [LFN.samplerPostLaw, hLaw]
  simp only [PMF.map_comp, Function.comp_def, hDesc]
  refine lfn_secure_reencode hn hm hk hmu sparseMatEncode sparseMatEval sparseDescription
    (sparsePostCircuit (E.description n)) (sparseDescription_eval hn) ?_ hMix hGames
  intro A y
  simp [sparsePostCircuit, Circuit.eval_parallel, Function.comp_def, hDesc]

private theorem sourceAt_mono {k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho}
    {delta : Set.Ioo (0 : ℝ) 1} {b : ℕ} {mu : unitInterval} {n t t' : ℕ} {eps : ℝ≥0}
    (h : L.SourceAt delta b mu n t eps) (ht : t' ≤ t) :
    L.SourceAt delta b mu n t' eps := by
  obtain ⟨hn, hkn, hLaw, hBound, hm, hk, _, hmu, G, B, hMix, hGames⟩ := h
  refine ⟨hn, hkn, hLaw, hBound, hm, hk, hkn, hmu, G, B, hMix, ?_⟩
  intro D hD
  exact hGames D (hD.trans ht)

private theorem secureFromLFN {A k : ℕ} {rho : ℝ} {S : LFNSamplerFamily k rho}
    {R : LFNReduction A S} {theta mu : unitInterval}
    {delta : Set.Ioo (0 : ℝ) 1} (hTransfer : R.Transfers delta)
    (hmu : (theta : ℝ) ≤ (mu : ℝ)) (m : ℕ) (active : lfnActivityOnset A ≤ m)
    (t : ℕ) (eps : ℝ≥0)
    (h : let n := lfnDimension A m
      let hn := lfnDimension_pos A m
      asm_lfn (m := lfnStretch n rho) (d := k) hn (S n hn)
        (lfnNoiseRate n hn delta) mu (t + R.overhead m active) eps) :
    (R.block.atLength m).Secure theta t (2 * eps) := by
  obtain ⟨_, _, _, G, B, hMix, hGames⟩ := h
  obtain ⟨g, _, hMean, _, hControl⟩ := hTransfer m active t eps mu G B hMix hGames
  refine ⟨g, hmu.trans_eq hMean.symm, ?_⟩
  intro D hD
  apply (hControl D hD).trans
  have hUnit : Real.toNNReal (mu : ℝ) ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ mu.property.1, NNReal.coe_one]
    exact mu.property.2
  have hBound : 2 * Real.toNNReal (mu : ℝ) * eps ≤ 2 * eps := by
    calc
      _ ≤ 2 * (1 : ℝ≥0) * eps := by gcongr
      _ = _ := by rw [mul_one]
  exact_mod_cast hBound

private theorem secureFromParity {A k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho}
    {E : SparseLPNEncoding L} (hE : E.Valid) (hk : 0 < k) {R : LFNReduction A E.lfnSampler}
    {theta mu0 : unitInterval}
    {delta : Set.Ioo (0 : ℝ) 1} (hTransfer : R.Transfers delta)
    (hmu0 : (theta : ℝ) ≤ (mu0 : ℝ)) (b : ℕ) {m t : ℕ} {eps : ℝ≥0}
    (h : E.PointAt R delta b mu0 m t eps) :
    (R.block.atLength m).Secure theta t (2 * eps) := by
  obtain ⟨active, mu, hmu, hSource⟩ := h
  exact secureFromLFN hTransfer (hmu0.trans hmu) m active t eps
    (encodingSourceAt hE hk delta b mu (lfnDimension A m) (t + R.overhead m active)
      (lfnDimension_pos A m) eps hSource)

private theorem lfnWidthBound (rho : ℝ) (hrho : 0 < rho) (n : ℕ) (hn : 0 < n) :
    lfnStretch n rho ≤ (n + 1) ^ Nat.ceil (1 + rho) := by
  unfold lfnStretch
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (1 + rho) ≤ ((n + 1 : ℕ) : ℝ) ^ Nat.ceil (1 + rho) := by
    rw [← Real.rpow_natCast]
    calc
      _ ≤ (n : ℝ) ^ (Nat.ceil (1 + rho) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnOne (Nat.le_ceil _)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by positivity)
  simpa only [← Nat.cast_pow, Nat.floor_natCast] using (Nat.floor_mono hpow)

private theorem postPolynomial (rho : ℝ) (hrho : 0 < rho) (k : ℕ) :
    ∃ degree : ℕ, ∀ n : ℕ, 0 < n → sparsePostBound n (lfnStretch n rho) k ≤ (n + 1) ^ degree := by
  let widthPower := Nat.ceil (1 + rho)
  let coefficient := 64 * (k + 2 ^ k)
  refine ⟨coefficient + widthPower + 2, fun n hn => ?_⟩
  have hWidth := lfnWidthBound rho hrho n hn
  have hAddress : lfnAddressWidth n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hFirst : n * k * (lfnAddressWidth n + 1) ≤ k * (n + 1) ^ 2 := calc
    _ ≤ (n + 1) * k * (n + 1) := by
      gcongr
      omega
    _ = _ := by ring
  have hSecond : 2 ^ k ≤ 2 ^ k * (n + 1) ^ 2 := by
    conv_lhs => rw [← mul_one (2 ^ k)]
    have hp : 0 < (n + 1) ^ 2 := by positivity
    exact Nat.mul_le_mul_left _ hp
  have hCoeff : coefficient ≤ (n + 1) ^ coefficient :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    sparsePostBound n (lfnStretch n rho) k ≤ 64 * ((n + 1) ^ widthPower) *
        ((k + 2 ^ k) * (n + 1) ^ 2) := by
      unfold sparsePostBound
      have hSum := Nat.add_le_add hFirst hSecond
      rw [← Nat.add_mul] at hSum
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 hWidth) hSum
    _ = coefficient * ((n + 1) ^ widthPower * (n + 1) ^ 2) := by dsimp [coefficient]; ring
    _ ≤ (n + 1) ^ coefficient * ((n + 1) ^ widthPower * (n + 1) ^ 2) :=
      Nat.mul_le_mul_right _ hCoeff
    _ = _ := by rw [← pow_add, ← pow_add, Nat.add_assoc]

/-- The source printer exposes its output count `M*n` and its unchanged tape width.
The uniform prefix-count processor for those dimensions fits the exact circuit size cap. -/
private theorem uniformParityEncoding {k : ℕ} {rho : ℝ} (L : SparseLPNFamily k rho)
    (b : ℕ) (hL : L.Valid b) : ∃ E : SparseLPNEncoding L, E.Valid := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  have hFields := (Decoder.list Decoder.bits).computableInPolyTime.comp hL.2.2.1
  have hFieldsExact (n : ℕ) : (Decoder.list Decoder.bits).decode (SPRG.samplerWord (L.sampler n)) =
      [encUnary 0, encUnary (L.sampler n).coins, circuitWord (L.sampler n).circuit] := by
    rw [SPRG.samplerWord, Decoder.decode_enc]
  have hTapeWord := listGetDWithInput hFields (const 1) []
  have hOriginal := Compiler.computable_projectCodeDecoder.comp (listGetDWithInput hFields (const 2) [])
  have hCode : ComputableInPolyTime (fun n => (L.sampler n).circuit.code) encUnary Boolean.encCode :=
    hOriginal.of_enc_eq fun n => by
      simp only [Function.comp_def, hFieldsExact, List.getD_cons_succ, List.getD_cons_zero,
        circuitWord, Decoder.decode_enc]
  have hCount : ComputableInPolyTime (fun n => lfnStretch n rho * n) encUnary encUnary :=
    ((length_list encNat).comp hCode.snd').of_enc_eq fun n => by simp [Circuit.code]
  have hWidth : ComputableInPolyTime (fun n => lfnStretch n rho) encUnary encUnary := by
    apply (unary_div' hCount id').of_enc_eq
    intro n
    apply congrArg encUnary
    by_cases hn : n = 0
    · subst n
      have hPower : 1 + rho ≠ 0 := by linarith [hL.2.1]
      simp [lfnStretch, Real.zero_rpow hPower]
    · exact (Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)).symm
  obtain ⟨D, hDCode, hDEval, hDCap⟩ := uniformSparseParityDescription k hWidth
  let S : LFNSamplerFamily k rho := fun n _ => prgLFNSampler (L.sampler n) (D n)
  have hInput : ComputableInPolyTime (fun n => 0 + (L.sampler n).coins) encUnary encNat :=
    (unary_to_binary.comp (length_bits.comp hTapeWord)).of_enc_eq fun n => by
      simp only [Function.comp_def, hFieldsExact, List.getD_cons_succ, List.getD_cons_zero,
        encUnary_apply, List.length_replicate, Nat.zero_add]
  have hPostCode := Circuit.computableInPolyTime_code_comp hInput hDCode hCode
  have hPostWord := Compiler.computable_projectCodeWord.comp hPostCode
  have hUniform : LFNUniform S := by
    refine ⟨fun n => lfnSamplerDescription (prgLFNSampler (L.sampler n) (D n)), ?_, fun _ _ => rfl⟩
    exact (cons' hTapeWord (cons' hPostWord (const ([] : List (List Bool))))).of_enc_eq
      (fun n => by
        simp only [Function.comp_def, hFieldsExact, List.getD_cons_succ, List.getD_cons_zero,
          lfnSamplerDescription, prgLFNSampler, circuitWord]
        rfl)
  obtain ⟨q, hPolynomial⟩ := postPolynomial rho hL.2.1 k
  let degree := max b q
  refine ⟨⟨D, S, degree + 1⟩, hUniform, ?_, ?_⟩
  · intro n hn
    have hDesc : circuitSize (D n) ≤ ov_sp (D n) := by
      simp only [ov_sp, sparsePostCircuit, Circuit.parallel, circuitSize_eq_ports_add_gateCost,
        circuitGateCost_append, circuitGateCost_comp, circuitGateCost_wiring, Nat.zero_add, Nat.add_zero]
      omega
    have hBound := LFN.samplerPostBound (L.sampler n) (D n) (hL.2.2.2.1 n hn)
    change circuitSize (prgLFNSampler (L.sampler n) (D n)).circuit ≤ _
    refine hBound.trans ?_
    have hD := (hDesc.trans (hDCap n hn hL.1)).trans (hPolynomial n hn)
    calc
      (n + 1) ^ b + circuitSize (D n) ≤ (n + 1) ^ b + (n + 1) ^ q := Nat.add_le_add_left hD _
      _ ≤ (n + 1) ^ degree + (n + 1) ^ degree := Nat.add_le_add
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      _ ≤ _ := by
        rw [pow_succ, ← Nat.mul_two]
        exact Nat.mul_le_mul_left _ (by omega)
  · exact fun n hn _ => ⟨hDEval n, hDCap n hn hL.1, fun _ => rfl⟩

private theorem nativeScaleBound (A m : ℕ) : m ≤ 2 ^ (A + 1) * lfnScaleBase A m ^ (A + 1) := by
  let r := Nat.log2 m / (A + 1)
  have hmod : Nat.log2 m % (A + 1) < A + 1 := Nat.mod_lt _ (by omega)
  have hdiv : (A + 1) * r + Nat.log2 m % (A + 1) = Nat.log2 m := Nat.div_add_mod _ _
  have hlog : Nat.log2 m + 1 ≤ (r + 1) * (A + 1) := calc
    _ ≤ (A + 1) * r + (A + 1) := by omega
    _ = _ := by ring
  calc
    m ≤ 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self.le
    _ ≤ 2 ^ ((r + 1) * (A + 1)) := Nat.pow_le_pow_right (by decide) hlog
    _ = _ := by rw [Nat.add_mul, one_mul, pow_add, pow_mul, mul_comm]; rfl

private theorem nativeCoarseBound {A : ℕ} (hA : 1 ≤ A) (m : ℕ) :
    m ≤ 2 ^ (A + 1) * lfnDimension A m ^ 2 := by
  have hz : 0 < lfnScaleBase A m := pow_pos (by decide) _
  apply (nativeScaleBound A m).trans
  apply Nat.mul_le_mul_left
  rw [lfnDimension, ← pow_mul]
  exact Nat.pow_le_pow_right hz (by omega)

private theorem nativePowerBound {A : ℕ} (hA : 2 ≤ A) (m : ℕ) :
    (m : ℝ) ≤ (2 : ℝ) ^ (A + 1) * (lfnDimension A m : ℝ) ^ (3 / 2 : ℝ) := by
  let z := lfnScaleBase A m
  have hz : (1 : ℝ) ≤ z := by exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) (Nat.log2 m / (A + 1)))
  have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (A + 1) * ((z : ℝ) ^ (A + 1)) := by
    exact_mod_cast nativeScaleBound A m
  apply hcast.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ((z : ℝ) ^ (A + 1)) ≤ (((z ^ A : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (z : ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le hz
  push_cast
  linarith

private theorem activityAtLeastTwo (A : ℕ) : 2 ≤ lfnActivityOnset A := by
  have h : 0 < (2 * A + 3) * (A + 1) := by positivity
  change 2 ^ 1 ≤ 2 ^ ((2 * A + 3) * (A + 1))
  exact Nat.pow_le_pow_right (by decide) h

private theorem nativeCutoff {A : ℕ} (hA : 1 ≤ A) (onset : ℕ) : ∃ nativeOnset : ℕ,
    ∀ m ≥ nativeOnset, lfnActivityOnset A ≤ m ∧ onset ≤ lfnDimension A m := by
  let limiting := 2 ^ (A + 1) * onset ^ 2
  refine ⟨max (lfnActivityOnset A) limiting, fun m hm => ⟨(le_max_left _ _).trans hm, ?_⟩⟩
  by_contra h
  have hsmall : lfnDimension A m ^ 2 < onset ^ 2 := Nat.pow_lt_pow_left (Nat.lt_of_not_ge h) (by decide)
  have hLimit : m < limiting := (nativeCoarseBound hA m).trans_lt
    (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  exact (not_lt_of_ge ((le_max_right _ _).trans hm)) hLimit

private theorem nativeAsDimensionPower {A : ℕ} (hA : 1 ≤ A) (m : ℕ) :
    m ≤ (lfnDimension A m + 1) ^ (A + 3) := by
  have hN := lfnDimension_pos A m
  calc
    m ≤ 2 ^ (A + 1) * lfnDimension A m ^ 2 := nativeCoarseBound hA m
    _ ≤ (lfnDimension A m + 1) ^ (A + 1) * (lfnDimension A m + 1) ^ 2 := by gcongr <;> omega
    _ = _ := by rw [← pow_add]

private theorem reservePolynomial {A k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho}
    {E : SparseLPNEncoding L} (hE : E.Valid) (hrho : 0 < rho)
    {R : LFNReduction A E.lfnSampler} (hR : R.Valid)
    (hA : 1 ≤ A) : ∃ degree : ℕ, ∀ m (active : lfnActivityOnset A ≤ m),
      let n := lfnDimension A m
      k ≤ n → R.overhead m active + ov_sp (n := n) (m := lfnStretch n rho) (k := k)
        (E.description n) ≤ (n + 1) ^ degree := by
  obtain ⟨p, hp⟩ := poly_eval_le_pow R.overheadMajorant
  obtain ⟨q, hq⟩ := postPolynomial rho hrho k
  refine ⟨max ((A + 3) * p) q + 1, fun m active hk => ?_⟩
  let n := lfnDimension A m
  have hn := lfnDimension_pos A m
  obtain ⟨_, _, _, hOver⟩ := hR.2.2.2.2.2 m active
  have hFirst : R.overhead m active ≤ (n + 1) ^ ((A + 3) * p) :=
    hOver.trans ((hp m ((activityAtLeastTwo A).trans active)).trans (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (nativeAsDimensionPower hA m) p))
  have hSecond : ov_sp (n := n) (m := lfnStretch n rho) (k := k)
      (E.description n) ≤ (n + 1) ^ q :=
    (hE.2.2 n hn hk).2.1.trans (hq n hn)
  let exponent := max ((A + 3) * p) q
  calc
    _ ≤ (n + 1) ^ exponent + (n + 1) ^ exponent :=
      Nat.add_le_add (hFirst.trans (Nat.pow_le_pow_right (by positivity) (le_max_left _ _)))
        (hSecond.trans (Nat.pow_le_pow_right (by positivity) (le_max_right _ _)))
    _ ≤ _ := by
      change _ ≤ (n + 1) ^ (exponent + 1)
      rw [pow_succ, ← Nat.mul_two]
      exact Nat.mul_le_mul_left _ (by omega)

private theorem hitCapAtLeastTwo {delta : Set.Ioo (0 : ℝ) 1} {A : ℕ}
    (hA : Nat.ceil (13 / (delta : ℝ)) ≤ A) : 2 ≤ A := by
  have hLower : (1 : ℝ) < 13 / (delta : ℝ) := (lt_div_iff₀ delta.property.1).mpr (by
    linarith [delta.property.2])
  have hUpper : 13 / (delta : ℝ) ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast hA)
  have h := hLower.trans_le hUpper
  exact_mod_cast h

private theorem eventualNativePower {A : ℕ} (hA : 2 ≤ A) {factor c q : ℝ}
    (hFactor : 0 < factor) (hc : 0 < c) (hStrict : 3 * c / 4 < q) : ∃ onset : ℕ,
    ∀ m : ℕ, lfnDimension A m ≥ onset →
      factor * (m : ℝ) ^ (c / 2) ≤ (lfnDimension A m : ℝ) ^ q := by
  let base := (2 : ℝ) ^ (A + 1)
  have hb : 0 < base := by dsimp [base]; positivity
  obtain ⟨onset, hOnset⟩ := SPRG.eventualPowerFactor (factor := factor * base ^ (c / 2))
    (by positivity) hStrict
  refine ⟨onset, fun m hm => ?_⟩
  let N := lfnDimension A m
  have hNonneg : (0 : ℝ) ≤ N := by positivity
  have hmp : (m : ℝ) ^ (c / 2) ≤ base ^ (c / 2) * (N : ℝ) ^ (3 * c / 4) := calc
    _ ≤ (base * (N : ℝ) ^ (3 / 2 : ℝ)) ^ (c / 2) :=
      Real.rpow_le_rpow (by positivity) (nativePowerBound hA m) (by positivity)
    _ = _ := by rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul hNonneg]; ring_nf
  exact (mul_le_mul_of_nonneg_left hmp hFactor.le).trans (by
    rw [← mul_assoc]
    exact hOnset N (lfnDimension_pos A m) hm)

private theorem gapDoubleLe {n m : ℕ} {c c' rate : ℝ}
    (h : (m : ℝ) ^ c' + 1 ≤ rate * (n : ℝ) ^ c) :
    2 * subexponentialGap n c rate ≤ subexponentialGap m c' 1 := by
  change 2 * (2 : ℝ≥0) ^ (-(rate * (n : ℝ) ^ c)) ≤ (2 : ℝ≥0) ^ (-(1 * (m : ℝ) ^ c'))
  calc
    _ = (2 : ℝ≥0) ^ (1 + -(rate * (n : ℝ) ^ c)) := by rw [NNReal.rpow_add (by norm_num), NNReal.rpow_one]
    _ ≤ _ := NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem secureGapMono {m o : ℕ} {B : SPRG.AtLength m o} {theta : unitInterval}
    {t : ℕ} {eps eps' : ℝ≥0} (h : B.Secure theta t eps) (hGap : eps ≤ eps') :
    B.Secure theta t eps' := by
  obtain ⟨g, hMean, hTests⟩ := h
  exact ⟨g, hMean, fun D hD => (hTests D hD).trans (by exact_mod_cast hGap)⟩

private theorem subexpParity {A k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho}
    {E : SparseLPNEncoding L} (hE : E.Valid) (hk : 0 < k) (hrho : 0 < rho)
    {R : LFNReduction A E.lfnSampler} {theta mu0 : unitInterval} (hR : R.Valid)
    {delta : Set.Ioo (0 : ℝ) 1} (hTransfer : R.Transfers delta)
    (hA : Nat.ceil (13 / (delta : ℝ)) ≤ A)
    (hmu : (theta : ℝ) ≤ (mu0 : ℝ)) {b : ℕ} {a : ℝ} (ha : 0 < a)
    {onset : ℕ} (h : L.Subexp delta b mu0 a onset) :
    ∃ nativeOnset, PRGSubexp R.block theta (a / 2) nativeOnset := by
  have hA2 := hitCapAtLeastTwo hA
  have hA1 : 1 ≤ A := by omega
  obtain ⟨degree, hDegree⟩ := reservePolynomial hE hrho hR hA1
  obtain ⟨capOnset, hCapOnset⟩ := SPRG.eventualSubexpReserve degree
    (c' := 7 * a / 8) (c := a) (by linarith) (by linarith)
  obtain ⟨powerOnset, hPower⟩ := eventualNativePower hA2 (factor := 2) (by norm_num)
    ha (show 3 * a / 4 < 7 * a / 8 by linarith)
  obtain ⟨nativeOnset, hOnset⟩ := nativeCutoff hA1 (max onset (max capOnset powerOnset))
  refine ⟨nativeOnset, fun m hm hmOn => ?_⟩
  obtain ⟨active, hAll⟩ := hOnset m hmOn
  let n := lfnDimension A m
  let t := subexponentialTestSize m (a / 2)
  let eps := subexponentialGap n a 1
  have hn := lfnDimension_pos A m
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hSrc : L.SourceAt delta b mu0 n (subexponentialTestSize n a) eps :=
    h n hn ((le_max_left _ _).trans hAll)
  have hkN : k ≤ n := by obtain ⟨_, hkN, _⟩ := hSrc; exact hkN
  have hReserve := hDegree m active hkN
  have hAbsorb := hCapOnset n hn ((le_max_left _ _).trans ((le_max_right _ _).trans hAll))
  have hP := hPower m ((le_max_right _ _).trans ((le_max_right _ _).trans hAll))
  have hT : t ≤ subexponentialTestSize n (7 * a / 8) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ (m : ℝ)) (a / 2)]))
  have hCap : t + R.overhead m active + ov_sp (n := n) (m := lfnStretch n rho)
      (k := k) (E.description n) ≤ subexponentialTestSize n a := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add hT hReserve).trans hAbsorb
  have hUnit : (1 : ℝ) ≤ (m : ℝ) ^ (a / 2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hmOne
      (show (0 : ℝ) ≤ a / 2 by positivity)
  have hUpper : (n : ℝ) ^ (7 * a / 8) ≤ (n : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hnOne (by linarith)
  have hGap : 2 * eps ≤ subexponentialGap m (a / 2) 1 :=
    gapDoubleLe (by simpa only [one_mul] using
      (show (m : ℝ) ^ (a / 2) + 1 ≤ (n : ℝ) ^ a by linarith))
  exact secureGapMono (secureFromLFN hTransfer hmu m active t eps
    (encodingSourceAt hE hk delta b mu0 n (t + R.overhead m active) hn eps
      (sourceAt_mono hSrc hCap))) hGap

private theorem polyParity {A k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho}
    {E : SparseLPNEncoding L} (hE : E.Valid) (hk : 0 < k) (hrho : 0 < rho)
    {R : LFNReduction A E.lfnSampler} {theta mu0 : unitInterval} (hR : R.Valid)
    {delta : Set.Ioo (0 : ℝ) 1} (hTransfer : R.Transfers delta)
    (hA : Nat.ceil (13 / (delta : ℝ)) ≤ A)
    (hmu : (theta : ℝ) ≤ (mu0 : ℝ)) {b : ℕ} {c0 : ℝ} (hC : 0 < c0)
    (h : L.Poly delta b mu0 c0) :
    PRGPoly R.block theta (c0 / 2) := by
  have hA2 := hitCapAtLeastTwo hA
  have hA1 : 1 ≤ A := by omega
  obtain ⟨reserveDegree, hDegree⟩ := reservePolynomial hE hrho hR hA1
  intro testDegree
  let adjusted := max ((A + 4) * testDegree) reserveDegree
  obtain ⟨rate, onset, hRate, _, hSource⟩ := h (adjusted + 1)
  obtain ⟨powerOnset, hPower⟩ := eventualNativePower hA2 (factor := 2 / rate) (by positivity)
    hC (show 3 * c0 / 4 < c0 by linarith)
  obtain ⟨nativeOnset, hOnset⟩ := nativeCutoff hA1 (max onset powerOnset)
  refine ⟨1, nativeOnset, one_pos, le_rfl, fun m hm hmOn => ?_⟩
  obtain ⟨active, hAll⟩ := hOnset m hmOn
  let n := lfnDimension A m
  let t := (m + 1) ^ testDegree
  let eps := subexponentialGap n c0 rate
  have hn := lfnDimension_pos A m
  have hSrc := hSource n hn ((le_max_left _ _).trans hAll)
  have hkN : k ≤ n := by obtain ⟨_, hkN, _⟩ := hSrc; exact hkN
  have hmOne : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hSize : m + 1 ≤ (n + 1) ^ (A + 4) := calc
    m + 1 ≤ (n + 1) ^ (A + 3) + (n + 1) ^ (A + 3) := by
      have hp : 0 < (n + 1) ^ (A + 3) := by positivity
      exact Nat.add_le_add (nativeAsDimensionPower hA1 m) hp
    _ ≤ _ := by rw [pow_succ, ← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega)
  have hT : t ≤ (n + 1) ^ adjusted := calc
    _ ≤ (n + 1) ^ ((A + 4) * testDegree) := by rw [pow_mul]; exact Nat.pow_le_pow_left hSize _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (le_max_left _ _)
  have hReserve := (hDegree m active hkN).trans
    (Nat.pow_le_pow_right (by positivity) (le_max_right ((A + 4) * testDegree) reserveDegree))
  have hCap : t + R.overhead m active + ov_sp (n := n) (m := lfnStretch n rho) (k := k)
      (E.description n) ≤ (n + 1) ^ (adjusted + 1) := by
    rw [Nat.add_assoc]
    apply (Nat.add_le_add hT hReserve).trans
    rw [pow_succ, ← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := hPower m ((le_max_right _ _).trans hAll)
  rw [div_mul_eq_mul_div] at hP
  have hRateP := (div_le_iff₀ hRate).mp hP
  have hUnit : (1 : ℝ) ≤ (m : ℝ) ^ (c0 / 2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hmOne
      (show (0 : ℝ) ≤ c0 / 2 by positivity)
  have hGap : 2 * eps ≤ subexponentialGap m (c0 / 2) 1 := gapDoubleLe (by linarith)
  exact secureGapMono (secureFromLFN hTransfer hmu m active t eps
    (encodingSourceAt hE hk delta b mu0 n (t + R.overhead m active) hn eps
      (sourceAt_mono hSrc hCap))) hGap

private theorem rowMassBounds {n : ℕ} (hn : 0 < n) (m : ℕ) :
    1 - (m : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ rowDominationMass n m ∧
      0 < rowDominationMass n m ∧ rowDominationMass n m ≤ 1 := by
  let loss := ((2 : ℝ) ^ n)⁻¹
  have hLossPos : 0 < loss := by positivity
  have hLossOne : loss < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hn.ne')
  have hBernoulli := one_add_mul_le_pow (show (-2 : ℝ) ≤ -loss by linarith) m
  change 1 - (m : ℝ) * loss ≤ (1 - loss) ^ m ∧ 0 < (1 - loss) ^ m ∧ (1 - loss) ^ m ≤ 1
  exact ⟨by simpa only [sub_eq_add_neg, mul_neg] using hBernoulli,
    pow_pos (sub_pos.mpr hLossOne) _, pow_le_one₀ (by linarith) (by linarith)⟩

private theorem rowMassOnset (rho : ℝ) :
    ∃ onset : ℕ, ∀ n ≥ onset, (1 : ℝ) / 2 ≤ rowDominationMass n (lfnStretch n rho) := by
  let degree := Nat.ceil (1 + rho)
  have hLimit := tendsto_pow_const_div_const_pow_of_one_lt degree (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hLimit.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnOne : 1 ≤ n := (le_max_right _ _).trans hn
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hnOne
  have hRow : (lfnStretch n rho : ℝ) ≤ (n : ℝ) ^ degree := by
    unfold lfnStretch
    apply (Nat.floor_le (by positivity)).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hnReal (Nat.le_ceil _)
  have hSmall : (n : ℝ) ^ degree * ((2 : ℝ) ^ n)⁻¹ < 1 / 2 := by
    simpa only [div_eq_mul_inv] using hN n ((le_max_left _ _).trans hn)
  have hTotal := mul_le_mul_of_nonneg_right hRow (by positivity : 0 ≤ ((2 : ℝ) ^ n)⁻¹)
  exact (show (1 : ℝ) / 2 ≤ 1 - (lfnStretch n rho : ℝ) * ((2 : ℝ) ^ n)⁻¹ by linarith).trans
    (rowMassBounds (by omega : 0 < n) (lfnStretch n rho)).1

private theorem strictSparseSamplerBound {rho : ℝ} (hrho : 0 < rho)
    (C : ∀ n, def_circuit (2 * n) n) (p : Polynomial ℕ) (hSize : ∀ n, (C n).size ≤ p.eval n) :
    ∃ b, ∀ n, 0 < n → LFNSamplerBounded (strictSparseMatrixSampler (C n) (lfnStretch n rho))
      ((n + 1) ^ b) := by
  obtain ⟨b, hb⟩ := poly_eval_le_pow p
  let a := Nat.ceil (1 + rho)
  let r := max 1 b
  refine ⟨a + (3 + r), fun n hn => ?_⟩
  let m := lfnStretch n rho
  have hm : m ≤ (n + 1) ^ a := lfnWidthBound rho hrho n hn
  have hPoly : p.eval n ≤ p.eval (n + 1) := by
    rw [Polynomial.eval_eq_sum (x := n), Polynomial.eval_eq_sum (x := n + 1)]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) i)
  have hGate : (C n).size ≤ (n + 1) ^ r :=
    ((hSize n).trans hPoly).trans
      ((hb (n + 1) (by omega)).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have hN : n ≤ (n + 1) ^ r := by
    calc
      n ≤ (n + 1) ^ (1 : ℕ) := by simp
      _ ≤ (n + 1) ^ r := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hSeven : 7 ≤ (n + 1) ^ 3 :=
    (show 7 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  have hCost := circuitSize_le_of_gateCount (strictSparseMatrixSampler (C n) m).circuit
    (strictSparseMatrixSampler_size (C n) m).le
  change circuitSize (strictSparseMatrixSampler (C n) m).circuit ≤ _
  refine hCost.trans ?_
  change 0 + m * (2 * n) + 2 * (m * n) + 3 * (m * (C n).size) ≤ _
  calc
    _ = m * (4 * n + 3 * (C n).size) := by ring
    _ ≤ m * (7 * (n + 1) ^ r) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (n + 1) ^ a * ((n + 1) ^ 3 * (n + 1) ^ r) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hSeven)
    _ = _ := by rw [← pow_add, ← pow_add]

private theorem strictSparseSampler {k : ℕ} {rho : ℝ} (hk : 0 < k) (hrho : 0 < rho)
    (hWidth : ComputableInPolyTime (fun n => lfnStretch n rho) encUnary encUnary) :
    ∃ (L : SparseLPNFamily k rho) (b : ℕ), L.Valid b ∧ L.DominatesUniform ∧
      ∃ massOnset, ∀ n ≥ massOnset, (1 : ℝ) / 2 ≤ rowDominationMass n (lfnStretch n rho) := by
  classical
  obtain ⟨C, p, hCode, hSize, hEval⟩ := strictSparseRowCircuit k
  obtain ⟨b, hBound⟩ := strictSparseSamplerBound hrho C p hSize
  have lawAt (n : ℕ) (hkn : k ≤ n) := strictSparseMatrixLaw (m := lfnStretch n rho)
    (hk.trans_le hkn) hkn (C n) (hEval n)
  let L : SparseLPNFamily k rho := {
    sampler := fun n => strictSparseMatrixSampler (C n) (lfnStretch n rho)
    law := fun n hkn => Classical.choose (lawAt n hkn) }
  refine ⟨L, b, ⟨hk, hrho, strictSparseMatrixSampler_printer hCode hWidth, hBound, ?_⟩,
    ?_, rowMassOnset rho⟩
  · intro n hkn
    exact (strictSparseMatrixSampler_law (C n) _).trans (Classical.choose_spec (lawAt n hkn)).1
  · intro n hn hkn
    let m := lfnStretch n rho
    let factor := rowDominationMass n m
    obtain ⟨hBernoulli, hPos, hOne⟩ := rowMassBounds hn m
    have hDom := (Classical.choose_spec (lawAt n hkn)).2
    refine ⟨Nat.mul_comm m (2 * n), hBernoulli, hPos, hOne, hDom, fun mu => ?_⟩
    let mu' : unitInterval := ⟨factor * (mu : ℝ), mul_nonneg hPos.le mu.property.1, by
      simpa only [one_mul] using mul_le_mul hOne mu.property.2 mu.property.1 (by norm_num : (0 : ℝ) ≤ 1)⟩
    refine ⟨mu', rfl, fun G B hMix => ?_⟩
    have hGood := (lfnMixture_exists_iff_domination (sparseUniform hkn) G mu).mp ⟨B, hMix⟩
    apply (lfnMixture_exists_iff_domination (L.law n hkn) G mu').mpr
    intro A
    change (factor * (mu : ℝ)) * (G A).toReal ≤ (L.law n hkn A).toReal
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hGood A) hPos.le).trans (hDom A)

private theorem transferIdealSparse {k : ℕ} {rho : ℝ} {L : SparseLPNFamily k rho}
    {b : ℕ} (hL : L.Valid b) (hDom : L.DominatesUniform)
    (delta : Set.Ioo (0 : ℝ) 1) (mu : unitInterval) (n : ℕ) (hn : 0 < n)
    (hkn : k ≤ n) (t : ℕ) (eps : ℝ≥0)
    (h : dslpn_uniform_secure (m := lfnStretch n rho) hkn (lfnNoiseRate n hn delta) mu t eps) :
    ∃ mu' : unitInterval, (mu' : ℝ) = rowDominationMass n (lfnStretch n rho) * (mu : ℝ) ∧
      L.SourceAt delta b mu' n t eps := by
  obtain ⟨_, _, hPos, _, _, hMixes⟩ := hDom n hn hkn
  obtain ⟨mu', hMass, hMix⟩ := hMixes mu
  obtain ⟨hm, hk, _, hmu, G, B, hGB, hGames⟩ := h
  obtain ⟨B', hGB'⟩ := hMix G B hGB
  refine ⟨mu', hMass, hn, hkn, hL.2.2.2.2 n hkn, hL.2.2.2.1 n hn, hm, hk, hkn, ?_,
    G, B', hGB', hGames⟩
  rw [hMass]
  exact mul_pos hPos hmu

end Obfuscation.Theorem

namespace Obfuscation

open Obfuscation.Theorem
open scoped NNReal

/-- The sparse LPN reduction conditional on the concrete Theorem 1. -/
theorem cor_decision_sparse_lpn_of_main (main : Statements.thm_main) :
    Statements.cor_decision_sparse_lpn := by
  intro k rho hk hrho
  constructor
  · intro L samplerExponent hL
    obtain ⟨E, hE⟩ := uniformParityEncoding L samplerExponent hL
    refine ⟨E, hE, ?_⟩
    intro delta A hA hARho
    obtain ⟨R, hR, hTransfer⟩ := lem_lfn_to_sprg E.lfnSampler delta A E.lfnExponent
      hk hrho hA hARho hE.1 hE.2.1
    have hStretch : ∃ tau : ℚ, (tau : ℝ) = R.block.stretch := ⟨lfnGeneratorStretch A, hR.2.2.1.symm⟩
    refine ⟨R, hR, hTransfer, fun F P hP c jP hc hjP => ?_⟩
    obtain ⟨C, hFixed, hIO, _, hSecurity⟩ := main R.block F P c jP hR.1 hP hStretch hc hjP
    refine ⟨C, hFixed, hIO, fun theta mu0 hTheta hMass => ?_⟩
    have hConcrete := hSecurity theta hTheta
    refine ⟨hConcrete.ofReduction (fun _ _ _ => secureFromParity hE hk hTransfer hMass samplerExponent),
      ?_, ?_⟩
    · intro a cP onsetS onsetP ha hCP hS hPair
      obtain ⟨nativeOnset, hPRG⟩ := subexpParity hE hk hrho hR hTransfer hA hMass ha hS
      exact ⟨⟨nativeOnset, hPRG⟩, fun hFit hFitP =>
        MainConstruction.subexpSecurity hFixed hConcrete hc hjP hTheta hFit hFitP hPRG hPair⟩
    · intro c0 cP hC hCP hS hPair
      have hPRG := polyParity hE hk hrho hR hTransfer hA hMass hC hS
      exact ⟨hPRG, fun hFit hFitP =>
        MainConstruction.polySecurity hFixed hConcrete hc hjP hTheta hFit hFitP hPRG hPair⟩
  · intro hWidth
    obtain ⟨L, b, hL, hDom, massOnset, hMass⟩ := strictSparseSampler hk hrho hWidth
    exact ⟨L, b, massOnset, hL, hDom, hMass, transferIdealSparse hL hDom⟩

theorem cor_decision_sparse_lpn : Statements.cor_decision_sparse_lpn :=
  cor_decision_sparse_lpn_of_main thm_main

end Obfuscation

end
