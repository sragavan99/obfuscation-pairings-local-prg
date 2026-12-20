module

public import Obfuscation.Defs.Pairing
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Lattice.Fold

public noncomputable section

namespace Obfuscation

open Cslib.Probability

private def quadBreakpoint (N t p : ℕ) : ℕ :=
  t / (N.factorial / p) * (N.factorial / p)

private def quadLastBreakpoint (N t : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup (quadBreakpoint N t)

private theorem quadCeil_bounds (x L : ℕ) (hL : 0 < L) :
    let k := (x + L - 1) / L
    x ≤ k * L ∧ k * L < x + L := by
  dsimp only
  have hsplit := Nat.div_add_mod (x + L - 1) L
  have hmod := Nat.mod_lt (x + L - 1) hL
  rw [Nat.mul_comm] at hsplit
  omega

/-- Round the last breakpoint at or below the uniform factorial-grid point upward to
the dyadic grid. Every interval defined by a denominator at most `N` is preserved. -/
private theorem quadRound_preserves (N t p : ℕ) (hp : 0 < p)
    (hpN : p ≤ N) :
    let D := N * N
    let k := (D * quadLastBreakpoint N t + N.factorial - 1) / N.factorial
    k * p / D = t / (N.factorial / p) := by
  dsimp only
  let L := N.factorial
  let D := N * N
  let M := quadLastBreakpoint N t
  let k := (D * M + L - 1) / L
  let j := t / (L / p)
  change k * p / D = j
  have hL : 0 < L := Nat.factorial_pos _
  have hfactor (q : ℕ) (hq : 0 < q) (hqn : q ≤ N) : L / q * q = L :=
    Nat.div_mul_cancel (Nat.dvd_factorial hq hqn)
  have hpMem : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hp, hpN⟩
  obtain ⟨q, hqMem, hqM⟩ := Finset.exists_mem_eq_sup _ ⟨p, hpMem⟩ (quadBreakpoint N t)
  obtain ⟨hq, hqN⟩ := Finset.mem_Icc.mp hqMem
  let i := t / (L / q)
  have hM : M = i * (L / q) := hqM
  have hMq : M * q = i * L := by
    rw [hM, Nat.mul_assoc, hfactor q hq hqN]
  have hMt : M ≤ t := hM ▸ (Nat.div_mul_le_self t (L / q))
  have hjM : j * (L / p) ≤ M := Finset.le_sup (f := quadBreakpoint N t) hpMem
  have hnext : M < (j + 1) * (L / p) := by
    have hpos : 0 < L / p := by
      by_contra! hn
      have h := hfactor p hp hpN
      rw [Nat.eq_zero_of_le_zero hn, Nat.zero_mul] at h
      omega
    exact hMt.trans_lt ((Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self j))
  have hceil := quadCeil_bounds (D * M) L hL
  change D * M ≤ k * L ∧ k * L < D * M + L at hceil
  apply Nat.div_eq_of_lt_le (k := j)
  · apply (Nat.le_of_mul_le_mul_right (c := L) ?_ hL)
    calc
      j * D * L = D * (j * (L / p)) * p := by
        calc
          j * D * L = j * D * (L / p * p) := by rw [hfactor p hp hpN]
          _ = _ := by ac_rfl
      _ ≤ (D * M) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjM)
      _ ≤ (k * L) * p := Nat.mul_le_mul_right _ hceil.1
      _ = k * p * L := by ac_rfl
  · apply (Nat.lt_of_mul_lt_mul_right (a := q) ?_)
    have hcross : i * p < (j + 1) * q := by
      apply (Nat.lt_of_mul_lt_mul_right (a := L) ?_)
      calc
        i * p * L = M * p * q := by
          rw [show i * p * L = i * L * p by ac_rfl, ← hMq]
          ac_rfl
        _ < ((j + 1) * (L / p)) * p * q :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hnext hp) hq
        _ = (j + 1) * q * L := by
          rw [Nat.mul_assoc (j + 1) (L / p) p, hfactor p hp hpN]
          ac_rfl
    have hscale : p * q ≤ D := Nat.mul_le_mul hpN hqN
    calc
      k * p * q < D * (i * p) + p * q := by
        apply (Nat.lt_of_mul_lt_mul_right (a := L) ?_)
        calc
          k * p * q * L = (k * L) * (p * q) := by ac_rfl
          _ < (D * M + L) * (p * q) :=
            Nat.mul_lt_mul_of_pos_right hceil.2 (Nat.mul_pos hp hq)
          _ = (D * (i * p) + p * q) * L := by
            rw [Nat.add_mul, Nat.add_mul]
            congr 1
            · calc
                D * M * (p * q) = D * (M * q) * p := by ac_rfl
                _ = D * (i * p) * L := by rw [hMq]; ac_rfl
            · ac_rfl
      _ ≤ D * (i * p) + D := Nat.add_le_add_left hscale _
      _ = D * (i * p + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ D * ((j + 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (j + 1) * D * q := by ac_rfl

private def quadRoundCoin (b : ℕ) (t : Fin (2 ^ b).factorial) : Fin (2 ^ (2 * b)) := by
  let N := 2 ^ b
  let k := (N * N * quadLastBreakpoint N t.val + N.factorial - 1) / N.factorial
  have hpow : N * N = 2 ^ (2 * b) := by simp [N, two_mul, pow_add]
  have hk := quadRound_preserves N t.val 1 (by decide) (Nat.two_pow_pos b)
  change k * 1 / (N * N) = t.val / (N.factorial / 1) at hk
  rw [Nat.mul_one, Nat.div_one, Nat.div_eq_of_lt t.isLt] at hk
  exact ⟨k, hpow ▸ (Nat.div_eq_zero_iff.mp hk).resolve_left (by positivity)⟩

/-- A description-independent coin whose fixed value is a dyadic numerator. -/
def quadScalarCoinLaw (b : ℕ) : PMF (Fin (2 ^ (2 * b))) := by
  letI : NeZero (2 ^ b).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  exact (PMF.uniformOfFintype _).map (quadRoundCoin b)

/-- A fixed coin is used by multiplying it with the public order and keeping the high bits. -/
@[expose] def quadScalarFromCoin {b : ℕ} (p : ℕ) (k : Fin (2 ^ (2 * b))) : ZMod p :=
  (k.val * p / 2 ^ (2 * b) : ℕ)

theorem quadScalarFromCoin_val {b p : ℕ} (hp : 0 < p) (k : Fin (2 ^ (2 * b))) :
    (quadScalarFromCoin p k).val = k.val * p / 2 ^ (2 * b) := by
  have hlt : k.val * p / 2 ^ (2 * b) < p := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right k.isLt hp
  rw [quadScalarFromCoin, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem quadScalarCoinLaw_uniform (b p : ℕ) [NeZero p] (hpN : p ≤ 2 ^ b) :
    (quadScalarCoinLaw b).map (quadScalarFromCoin p) = PMF.uniformOfFintype (ZMod p) := by
  let N := 2 ^ b
  let L := N.factorial
  let k := L / p
  let : NeZero L := ⟨(Nat.factorial_pos _).ne'⟩
  have hk : k * p = L := Nat.div_mul_cancel (Nat.dvd_factorial (NeZero.pos _) hpN)
  let : NeZero k := ⟨by intro h; rw [h, Nat.zero_mul] at hk; exact NeZero.ne L hk.symm⟩
  let e : Fin L ≃ Fin p × Fin k :=
    (finCongr (hk.symm.trans (Nat.mul_comm k p))).trans finProdFinEquiv.symm
  have he (t : Fin L) : (e t).1.val = t.val / k := rfl
  have hpow : N * N = 2 ^ (2 * b) := by simp [N, two_mul, pow_add]
  unfold quadScalarCoinLaw
  rw [PMF.map_comp]
  calc
    _ = (PMF.uniformOfFintype (Fin L)).map (fun t : Fin L => ((e t).1.val : ZMod p)) := by
      congr 1
      funext t
      simp only [Function.comp_apply, quadScalarFromCoin, he]
      congr 1
      change (N * N * quadLastBreakpoint N t.val + L - 1) / L * p /
        2 ^ (2 * b) = t.val / k
      rw [← hpow]
      exact quadRound_preserves N t.val p (NeZero.pos _) hpN
    _ = (PMF.uniformOfFintype (Fin p)).map (fun i : Fin p => (i.val : ZMod p)) := by
      rw [show (fun t : Fin L => ((e t).1.val : ZMod p)) =
        (fun i : Fin p => (i.val : ZMod p)) ∘ Prod.fst ∘ e from rfl]
      rw [← PMF.map_comp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv,
        PMF.uniformOfFintype_prod_map_fst]
    _ = PMF.uniformOfFintype (ZMod p) := by
      convert PMF.uniformOfFintype_map_equiv (ZMod.finEquiv p).toEquiv using 2
      funext i
      apply ZMod.val_injective p
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
      rfl

/-- Independent common coins supply an independent uniform array at every admissible order. -/
theorem quadScalarCoinLaw_uniform_array (b p : ℕ) [NeZero p] (hpN : p ≤ 2 ^ b)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    (PMF.pi (fun _ : ι => quadScalarCoinLaw b)).map (fun t i => quadScalarFromCoin p (t i)) =
      PMF.uniformOfFintype (ι → ZMod p) := by
  classical
  rw [← PMF.pi_map (fun _ : ι => quadScalarCoinLaw b) (fun _ => quadScalarFromCoin p)]
  simp_rw [quadScalarCoinLaw_uniform b p hpN]
  exact PMF.pi_uniformOfFintype

end Obfuscation

end
