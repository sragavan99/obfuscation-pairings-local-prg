module

public import Obfuscation.Lib.Bilinear.TileDirect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's natural logarithm and division laws (`Nat.le_log_iff_pow_le`,
`Nat.le_div_iff_mul_le`) and cslib-frontier's polynomial-time unary and binary
arithmetic (`binary_min_unary'`, `binary_two_pow`, `unary_log_two`, `unary_div'`)
and list composition (`mapWithInput`, `listGetDWithInput`).

Checks the polynomial-time input preparation and the integer widths of the
recursive tile schedule.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev TileNaturalInputEncoding := encProd encUnary (encProd encUnary (encList encUnary))

def tileNaturalInput (p : TileInput) : TileInput :=
  (p.1, min p.1 p.2.1, p.2.2.map (min p.1))

theorem tileNaturalInput_polyTime :
    ComputableInPolyTime tileNaturalInput tileInputEncoding TileNaturalInputEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := tileInputEncoding)
  let hOuter := ComputableInPolyTime.fst tileInputEncoding encNat
  let hEntry := ComputableInPolyTime.snd tileInputEncoding encNat
  have hAddrs := ComputableInPolyTime.mapWithInput
    (f := fun p a => min p.1 a) hP.snd'.snd'
    (ComputableInPolyTime.binary_min_unary' hOuter.fst' hEntry)
  exact hP.fst'.prod ((ComputableInPolyTime.binary_min_unary' hP.fst' hP.snd'.fst').prod hAddrs)

theorem tileNaturalInput_eq {k M m : ℕ} (hm : m ≤ M) (a : Addresses k M m) :
    tileNaturalInput (tileInput a) = tileInput a := by
  unfold tileNaturalInput tileInput
  rw [min_eq_right hm, List.map_flatMap]
  congr 2
  apply List.flatMap_congr
  intro q _
  rw [List.map_ofFn]
  congr 1
  funext i
  exact min_eq_right ((a q i).isLt.le.trans hm)

theorem tileSetup_addresses_le {k M m : ℕ} {α : ℝ} (H : Setup k M m α) : m ≤ M := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast H.rows_pos
  have h := H.density.trans (Real.rpow_le_rpow_of_exponent_le hM (show 1 - α ≤ 1 by
    have := H.alpha_pos
    linarith))
  rw [Real.rpow_one] at h
  exact_mod_cast h

def tileAddress (p : TileInput) (q row : ℕ) : ℕ :=
  p.2.2.getD (q * p.1 + row) 0

theorem tileAddress_polyTime :
    ComputableInPolyTime (fun p : TileInput × ℕ × ℕ => tileAddress p.1 p.2.1 p.2.2)
      (encProd TileNaturalInputEncoding (encProd encUnary encUnary)) encUnary := by
  let hP := ComputableInPolyTime.id' (encIn := encProd TileNaturalInputEncoding (encProd encUnary encUnary))
  exact ComputableInPolyTime.listGetDWithInput hP.fst'.snd'.snd'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hP.snd'.fst' hP.fst'.fst') hP.snd'.snd') 0

theorem tileAddress_eq {k M m : ℕ} (a : Addresses k M m) (q : Fin k) (row : Fin M) :
    tileAddress (tileInput a) q.val row.val = (a q row).val := by
  unfold tileAddress List.getD
  rw [show (tileInput a).1 = M from rfl, tileInput_lookup a q row]
  rfl

def tileNaturalPower (p : TileInput) (d : ℕ) : ℕ :=
  min p.1 (2 ^ (Nat.log 2 (p.1 / p.2.1) / d))

theorem tileNaturalPower_polyTime (d : ℕ) :
    ComputableInPolyTime (fun p => tileNaturalPower p d) TileNaturalInputEncoding encUnary := by
  let hP := ComputableInPolyTime.id' (encIn := TileNaturalInputEncoding)
  have hRatio := ComputableInPolyTime.unary_div' hP.fst' hP.snd'.fst'
  have hLog := ComputableInPolyTime.unary_log_two.comp hRatio
  have hExponent := ComputableInPolyTime.unary_div' hLog (ComputableInPolyTime.const d)
  exact ComputableInPolyTime.binary_min_unary' hP.fst' (ComputableInPolyTime.binary_two_pow.comp hExponent)

theorem tileNaturalPower_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α)
    (a : Addresses k M m) (d : ℕ) (hd : 0 < d) :
    tileNaturalPower (tileInput a) d = 2 ^ ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊ := by
  have hRatio : 0 < M / m := Nat.div_pos (tileSetup_addresses_le H) H.addresses_pos
  have hIff (j : ℕ) : j ≤ Nat.log 2 (M / m) / d ↔ j ≤ ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊ := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm j d,
      Nat.le_log_iff_pow_le (by decide : 1 < 2) hRatio.ne',
      Nat.le_div_iff_mul_le H.addresses_pos, Nat.mul_comm _ m, tileEndpoint_floor H hd]
  have he : Nat.log 2 (M / m) / d = ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊ :=
    le_antisymm ((hIff _).mp le_rfl) ((hIff _).mpr le_rfl)
  have hBound : 2 ^ ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊ ≤ M := by
    have hMul := (tileEndpoint_floor H hd).mp
      (show ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊ ≤ _ by exact le_rfl)
    have h1 : 1 ≤ m := H.addresses_pos
    have h2 : 2 ^ ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊ ≤
        2 ^ (d * ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊) := by
      exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hd)
    exact h2.trans ((Nat.le_mul_of_pos_left _ h1).trans hMul)
  change min M (2 ^ (Nat.log 2 (M / m) / d)) = _
  rw [he, min_eq_right hBound]

def tileGridDenominator (q : ℕ) : ℕ := 16 * 512 ^ q

def tileCapDenominator (k q : ℕ) : ℕ := 16 * 512 ^ (k - 1) * 1024 * 4 ^ (k - 1 - q)

theorem tileNaturalWidth_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α)
    (a : Addresses k M m) (q : Fin k) :
    tileNaturalPower (tileInput a) (tileGridDenominator q.val) =
      (tileSchedule H.rounds_pos (tileEndpoint_pos H)).B M q := by
  rw [tileNaturalPower_eq H a _ (by unfold tileGridDenominator; positivity)]
  unfold Schedule.B tileSchedule tileBeta tileGridDenominator
  push_cast
  congr 2
  ring

theorem tileNaturalCap_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α)
    (a : Addresses k M m) (q : Step k) :
    tileNaturalPower (tileInput a) (tileCapDenominator k q.round.val) =
      (tileSchedule H.rounds_pos (tileEndpoint_pos H)).r M q := by
  rw [tileNaturalPower_eq H a _ (by unfold tileCapDenominator; positivity)]
  unfold Schedule.r tileSchedule tileRho tileBeta tileCapDenominator lastRound
  push_cast
  congr 2
  field_simp

end Obfuscation.Bilinear

end
