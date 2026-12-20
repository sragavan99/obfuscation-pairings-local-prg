module

public import Obfuscation.Lib.Bilinear.TileProgramExpansionLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: cslib-frontier's polynomial-time list and integer arithmetic
(`mapWithInput`, `decide_eq'`, `decide_and`, `ite'`, `intBin_sum`, `intBin_sub'`,
`unary_div'`, `unary_mod'`), and Mathlib's finite product equivalence
(`finProdFinEquiv_apply_val`).

Checks the integer coefficients printed by the recursive tile compiler by
comparison with the descent coefficient recurrence.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

def tileNaturalCoeffAux (k : ℕ) : ℕ → ℕ → TileInput → TileCellCode → List ℕ → List ℕ → ℤ
  | 0, _, _, _, _, _ => 0
  | fuel + 1, q, p, c, left, right =>
    let ex := tileNaturalLocal k q p c
    (if left = ex.1 ∧ right = ex.2.1 then 1 else 0) -
      (ex.2.2.map (fun child => tileNaturalCoeffAux k fuel (q + 1) p child left right)).sum

abbrev TileCoeffAuxEncoding := encProd TileNaturalInputEncoding
  (encProd TileCellCodeEncoding (encProd TileCellCodeEncoding TileCellCodeEncoding))

theorem tileNaturalCoeffAux_polyTime (k fuel q : ℕ) :
    ComputableInPolyTime
      (fun p : TileInput × TileCellCode × List ℕ × List ℕ =>
        tileNaturalCoeffAux k fuel q p.1 p.2.1 p.2.2.1 p.2.2.2)
      TileCoeffAuxEncoding encIntBin := by
  induction fuel generalizing q with
  | zero => exact ComputableInPolyTime.const 0
  | succ fuel ih =>
    let hP := ComputableInPolyTime.id' (encIn := TileCoeffAuxEncoding)
    have hEx := (tileNaturalLocal_polyTime k q).comp (hP.fst'.prod hP.snd'.fst')
    have hCompare := ComputableInPolyTime.decide_and
      (ComputableInPolyTime.decide_eq' hP.snd'.snd'.fst' hEx.fst')
      (ComputableInPolyTime.decide_eq' hP.snd'.snd'.snd' hEx.snd'.fst')
    have hDelta := hCompare.ite' (ComputableInPolyTime.const (encOut := encIntBin) 1)
      (ComputableInPolyTime.const (encOut := encIntBin) 0)
    let hOuter := ComputableInPolyTime.fst TileCoeffAuxEncoding TileCellCodeEncoding
    let hChild := ComputableInPolyTime.snd TileCoeffAuxEncoding TileCellCodeEncoding
    have hTerms := ComputableInPolyTime.mapWithInput
      (f := fun (p : TileInput × TileCellCode × List ℕ × List ℕ) child =>
        tileNaturalCoeffAux k fuel (q + 1) p.1 child p.2.2.1 p.2.2.2)
      hEx.snd'.snd'
      ((ih (q + 1)).comp (hOuter.fst'.prod (hChild.prod hOuter.snd'.snd')))
    have hSum := ComputableInPolyTime.intBin_sum.comp hTerms
    exact (ComputableInPolyTime.intBin_sub' hDelta hSum).of_enc_eq fun _ => by
      simp only [tileNaturalCoeffAux, Function.comp_apply, decide_eq_true_eq]

theorem tileNaturalCoeffAux_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α) (a : Addresses k M m) :
    let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
    let L := tileLayout s H.rounds_pos H.rows_pos a
    let maps : Fin L.count → Addresses k M m := fun _ => a
    ∀ (fuel : ℕ) (i : Fin L.count) (c : (L.shape i).Cell (L.width i))
      (x : Fin (L.firstCount m)) (y : Fin (L.secondCount s maps)),
      tileNaturalCoeffAux k fuel i.val (tileInput a) c.code ((L.firstRecipes m).get x).1
          ((L.secondRecipes s maps).get y).1 =
        FE1.descentCellCoefficient s maps fuel ⟨i, c⟩ x y := by
  let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
  let L := tileLayout s H.rounds_pos H.rows_pos a
  let maps : Fin L.count → Addresses k M m := fun _ => a
  dsimp only
  intro fuel i c x y
  change tileNaturalCoeffAux k fuel i.val (tileInput a) c.code ((L.firstRecipes m).get x).1
    ((L.secondRecipes s maps).get y).1 = FE1.descentCellCoefficient s maps fuel ⟨i, c⟩ x y
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨e, hEx, hCode, hSucc⟩ := tileNaturalLocal_eq H a i c
    rw [tileNaturalCoeffAux, FE1.descentCellCoefficient, show maps i = a from rfl, hEx, hCode]
    dsimp only
    congr 1
    apply congrArg List.sum
    rw [List.map_map]
    apply List.map_congr_left
    intro child hChild
    rw [Function.comp_apply, ← hSucc child hChild]
    exact ih child.1 child.2

def tileNaturalCoefficient (k : ℕ) (p : TileInput) (row col : ℕ) (left right : List ℕ) : ℤ :=
  let B := tileNaturalPower p (tileGridDenominator 0)
  tileNaturalCoeffAux k k 0 p [0, col / B, row, col % B] left right

abbrev TileNaturalCoefficientEncoding := encProd TileNaturalInputEncoding
  (encProd encUnary (encProd encUnary (encProd TileCellCodeEncoding TileCellCodeEncoding)))

theorem tileNaturalCoefficient_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun p : TileInput × ℕ × ℕ × List ℕ × List ℕ =>
        tileNaturalCoefficient k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      TileNaturalCoefficientEncoding encIntBin := by
  let hP := ComputableInPolyTime.id' (encIn := TileNaturalCoefficientEncoding)
  have hB := (tileNaturalPower_polyTime (tileGridDenominator 0)).comp hP.fst'
  have hBucket := ComputableInPolyTime.unary_div' hP.snd'.snd'.fst' hB
  have hColumn := ComputableInPolyTime.unary_mod' hP.snd'.snd'.fst' hB
  have hCode := ComputableInPolyTime.cons' (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.cons' hBucket (ComputableInPolyTime.cons' hP.snd'.fst'
      (ComputableInPolyTime.cons' hColumn (ComputableInPolyTime.const []))))
  exact (tileNaturalCoeffAux_polyTime k k 0).comp (hP.fst'.prod (hCode.prod hP.snd'.snd'.snd'))

theorem tileNaturalCoefficient_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α) (a : Addresses k M m) :
    let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
    let L := tileLayout s H.rounds_pos H.rows_pos a
    let maps : Fin L.count → Addresses k M m := fun _ => a
    ∀ (i j : Fin M) (x : Fin (L.firstCount m)) (y : Fin (L.secondCount s maps)),
      tileNaturalCoefficient k (tileInput a) i.val j.val ((L.firstRecipes m).get x).1
        ((L.secondRecipes s maps).get y).1 =
        FE1.descentCellCoefficient s maps k
          (⟨firstRound H.rounds_pos, tileRootCell s H.rounds_pos H.rows_pos a i j⟩ : L.Cell) x y := by
  let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
  dsimp only
  intro i j x y
  let q := firstRound H.rounds_pos
  let c := tileRootCell s H.rounds_pos H.rows_pos a i j
  have hWidth := tileNaturalWidth_eq H a q
  change tileNaturalPower (tileInput a) (tileGridDenominator 0) = s.B M q at hWidth
  have hCode : c.code = [0, j.val / s.B M q, i.val, j.val % s.B M q] := by
    simp only [c, tileRootCell, Shape.Cell.code, finProdFinEquiv_apply_val, Fin.val_zero,
      Nat.mul_zero, Nat.add_zero]
    rfl
  dsimp only [tileNaturalCoefficient]
  rw [hWidth, ← hCode]
  exact tileNaturalCoeffAux_eq H a k q c x y

end Obfuscation.Bilinear

end
