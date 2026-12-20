module

public import Obfuscation.Statements.cor_local_prg
public import Obfuscation.Lib.SPRG.LocalPRGUniform
public import Obfuscation.Lib.SPRG.LocalPRGSecurity
public import Obfuscation.Lib.SPRG.SubexponentialReserve
public import Obfuscation.Lib.SPRG.MainRegimeSecurity
public import Obfuscation.Proofs.thm_main

/-!
Outside Lean: `Mathlib.Analysis.SpecialFunctions.Pow.NNReal` and `.Real`
(`NNReal.rpow_le_rpow_of_exponent_le`, `Real.rpow_le_rpow_of_exponent_le`).

The direct instance uses the original uniform seed, a unary index header, and
the requested output prefix. The family bounds absorb the unused ports into
the source cap. The same construction serves every positive input mass.
The two regimes use its fixed-pair bound at compatible hardness powers.
-/

@[expose] public section

namespace Obfuscation

open SPRG Theorem
open Statements (subexponentialTestSize subexponentialGap)
open scoped NNReal

namespace SPRG

private theorem localSourceAt_mono {L : LocalPRGFamily} {d b n t t' : ℕ} {mass : unitInterval}
    {eps eps' : ℝ≥0} (h : L.SourceAt d b mass n t eps) (ht : t' ≤ t) (heps : eps ≤ eps') :
    L.SourceAt d b mass n t' eps' := by
  unfold LocalPRGFamily.SourceAt at h ⊢
  by_cases hMass : mass = 1
  · simp only [ite_eq_left hMass] at h ⊢
    obtain ⟨hn, hout, hd, hsamp, heval, hlocal, hHard⟩ := h
    exact ⟨hn, hout, hd, hsamp, heval, hlocal, fun D hD => (hHard D (le_trans hD ht)).trans heps⟩
  · simp only [ite_eq_right hMass] at h ⊢
    obtain ⟨hn, hout, hd, hsamp, heval, hlocal, hmu, G, Bad, hMix, hHard⟩ := h
    exact ⟨hn, hout, hd, hsamp, heval, hlocal, hmu, G, Bad, hMix,
      fun D hD => (hHard D (le_trans hD ht)).trans heps⟩

private theorem localSourceAt_pos {L : LocalPRGFamily} {d b n t : ℕ} {mass : unitInterval}
    {eps : ℝ≥0} (h : L.SourceAt d b mass n t eps) : 0 < n := by
  unfold LocalPRGFamily.SourceAt at h
  split at h <;> exact h.1

private theorem localUnusedPorts {L : LocalPRGFamily} {d b : ℕ} {tauPrime : ℝ}
    (hL : L.Valid d tauPrime b) (tau : ℚ) (n : ℕ) (hn : 0 < n) :
    L.outputWidth n - outputLength n (tau : ℝ) ≤ (n + 1) ^ b := by
  have hSize := (hL.2.2.2 n hn).2.2.1
  rw [circuitSize_eq_ports_add_gateCost] at hSize
  omega

private theorem localGap_mono {a a' : ℝ} (ha : a' ≤ a) (n : ℕ) (hn : 0 < n) :
    subexponentialGap n a 1 ≤ subexponentialGap n a' 1 := by
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPower := Real.rpow_le_rpow_of_exponent_le hnOne ha
  unfold subexponentialGap
  exact NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem localPolyCap (n p b : ℕ) (hn : 0 < n) :
    (n + 1) ^ p + (n + 1) ^ b ≤ (n + 1) ^ (max p b + 1) := by
  let bound := (n + 1) ^ max p b
  have hleft := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left p b)
  have hright := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right p b)
  calc
    _ ≤ bound + bound := Nat.add_le_add hleft hright
    _ = bound * 2 := by omega
    _ ≤ _ := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left bound (by omega)

private theorem localBlock_secure {L : LocalPRGFamily} {d b n t : ℕ} {tau : ℚ} {mass : unitInterval}
    {eps : ℝ≥0} {fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n}
    (h : L.PointAt d b tau mass n t eps) :
    ((localPRGBlock L d tau fit).atLength n).Secure mass t eps := by
  obtain ⟨g, hMean, _, hWeight⟩ := localPRGBlock_point (fit := fit) n (localSourceAt_pos h) t eps h
  exact ⟨g, hMean.ge, hWeight⟩

end SPRG

/-- The local PRG reduction conditional on the concrete Theorem 1. -/
theorem cor_local_prg_of_main (main : Statements.thm_main) : Statements.cor_local_prg := by
  intro L d b tauPrime tau hL htau hStretch
  let fit := localPRG_prefix_fits L hL hStretch
  let B := localPRGBlock L d tau fit
  have hDirect := localPRGBlock_direct hL htau
    (localPRGBlock_idUniform (fit := fit) hL.2.2.1)
    (localPRGBlock_wireUniform (fit := fit) hL.2.2.1)
  refine ⟨B, hDirect, ?_, ?_⟩
  · intro mass _
    refine ⟨fun n hn t eps h => localPRGBlock_point (fit := fit) n hn t eps h, ?_, ?_⟩
    · intro a a' onsetS ha' hlt hSource
      obtain ⟨reserveOnset, hReserve⟩ := eventualSubexpReserve b ha' hlt
      refine ⟨max reserveOnset onsetS, fun n hn hOnset => ?_⟩
      have hCap := Nat.add_le_add_left (localUnusedPorts hL tau n hn) (subexponentialTestSize n a')
      have hFit := hCap.trans (hReserve n hn ((le_max_left _ _).trans hOnset))
      have hPoint : L.PointAt d b tau mass n (subexponentialTestSize n a') (subexponentialGap n a' 1) :=
        localSourceAt_mono (hSource n hn ((le_max_right _ _).trans hOnset)) hFit (localGap_mono hlt.le n hn)
      exact localBlock_secure (fit := fit) hPoint
    · intro a _ hSource p
      obtain ⟨rate, onset, hRate, hRateOne, hFamily⟩ := hSource (max p b + 1)
      refine ⟨rate, onset, hRate, hRateOne, fun n hn hOnset => ?_⟩
      have hCap := Nat.add_le_add_left (localUnusedPorts hL tau n hn) ((n + 1) ^ p)
      have hPoint : L.PointAt d b tau mass n ((n + 1) ^ p) (subexponentialGap n a rate) :=
        localSourceAt_mono (hFamily n hn hOnset) (hCap.trans (localPolyCap n p b hn)) le_rfl
      exact localBlock_secure (fit := fit) hPoint
  · intro F P c jP hP hc hjP
    obtain ⟨C, hFixed, hIO, _, hSecure⟩ := main B F P c jP hDirect.1 hP ⟨tau, rfl⟩ hc hjP
    refine ⟨C, hFixed, hIO, fun mass hMass => ?_⟩
    have hConcrete := hSecure mass hMass
    refine ⟨hConcrete.ofReduction (fun m t eps h => ?_), ?_, ?_⟩
    · simpa only [one_mul] using localBlock_secure (fit := fit) (n := m) (t := t) (eps := eps) h
    · intro a cP onsetS onsetP hFit hFitP hSubexp hPairing
      exact MainConstruction.subexpSecurity hFixed hConcrete hc hjP hMass hFit hFitP hSubexp hPairing
    · intro a cP hFit hFitP hPoly hPairing
      exact MainConstruction.polySecurity hFixed hConcrete hc hjP hMass hFit hFitP hPoly hPairing

theorem cor_local_prg : Statements.cor_local_prg := cor_local_prg_of_main thm_main

end Obfuscation

end
