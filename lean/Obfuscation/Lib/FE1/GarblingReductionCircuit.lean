module

public import Obfuscation.Defs.FE1.ExpGarblingHybrid
public import Obfuscation.Lib.FE1.SelectiveScalarWord
import Obfuscation.Lib.TrackC.QuadViewCircuits
import CslibFrontier.Foundations.Data.BitString.BitVec

/-!
Checks the circuit that generates the garbling disclosure from one second-source
challenge with fixed external coins. The description and challenge group words
are read from the input.
Outside Lean: cslib-frontier's `BitString.toNat_equivBitVec_eq_equivFin`,
Mathlib's `Fintype.card_fin`, finite matrix indexing and natural arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Routing ExpGarbling Sharing Cslib

variable {α : Type} {input κ q n o ellP : ℕ} {F : def_pairing} {src : α → def_bits input}

/-- Cost of one fixed word passed through bounded division by the live group order. -/
def garblingDrawCost (F : def_pairing) (κ width : ℕ) : ℕ :=
  width + F.gateBound κ + (F.scalarLength κ + width * (22 * (F.scalarLength κ + 1) + 3))

/-- A valid gate has at most six pads, each with two scalar multiplications. -/
def garblingScalarCost (F : def_pairing) (κ ellP : ℕ) : ℕ :=
  6 * (2 * garblingDrawCost F κ ellP + 6 * quadProcessorUnit F κ) + 5 * quadProcessorUnit F κ

private theorem fixedScalarWord (K : QuadProcessor F κ src) (raw : def_bits ellP) :
    K.ScalarComputes (fun a => modPDraw (p := F.order κ (K.desc a)) raw)
      (garblingDrawCost F κ ellP) := K.scalarWord (QuadComputes.const raw)

private theorem fixedBitPower (K : QuadProcessor F κ src) (bit : Bool) :
    K.GroupComputes .two (fun a => bracketElement F .two κ (K.desc a) (bit.toNat : K.Scalar a))
      (3 * quadProcessorUnit F κ) := by
  cases bit
  · simpa [Bool.toNat, Nat.cast_zero, bracketElement] using
      (K.groupZero .two).budget (by omega : quadProcessorUnit F κ ≤ 3 * quadProcessorUnit F κ)
  · have h := K.bracket .two K.scalarOne
    rw [show quadProcessorUnit F κ + 2 * quadProcessorUnit F κ = 3 * quadProcessorUnit F κ by omega] at h
    simpa [Bool.toNat] using h

private theorem fixedPad (K : QuadProcessor F κ src)
    (matrix : (a : α) → MatrixPower F κ (K.desc a) ellP)
    (readMatrix : ∀ i j, K.GroupComputes .two (fun a => matrix a i j) 0)
    (words : Label ellP) (column : Fin (wB ellP)) :
    K.GroupComputes .two (fun a => sourceTwoPad (matrix a) words column)
      (2 * garblingDrawCost F κ ellP + 5 * quadProcessorUnit F κ) := by
  have h := K.groupDot (A := fun a (i : Fin 2) => modPDraw (p := F.order κ (K.desc a)) (labelWord words i))
    (B := fun a i => matrix a i column) (fun i => fixedScalarWord K (labelWord words i))
    (fun i => readMatrix i column)
  have hWord (a : α) (i : Fin 2) : modPDraw (p := F.order κ (K.desc a)) (labelWord words i) =
      (wordValue (labelWord words i) : K.Scalar a) := by
    unfold wordValue wordVector modPDraw
    rw [BitString.toNat_equivBitVec_eq_equivFin]
  refine (h.budget (bound := 2 * garblingDrawCost F κ ellP + 5 * quadProcessorUnit F κ) ?_).eq_output ?_
  · simp only [Fintype.card_fin]
    omega
  · intro a
    simp only [hWord, sourceTwoPad]

private theorem garblingPadAt_computes (K : QuadProcessor F κ src)
    (matrix : (a : α) → MatrixPower F κ (K.desc a) ellP)
    (row : (a : α) → Fin (wB ellP) → K.Group .two a) (u : Position q)
    (readMatrix : ∀ i j, K.GroupComputes .two (fun a => matrix a i j) 0)
    (readRow : ∀ j, K.GroupComputes .two (fun a => row a j) 0)
    (coins : WireCoins q ellP) (values : Position q → Bool)
    (v : Position q) (bit : Bool) (column : Fin (wB ellP)) :
    K.GroupComputes .two
      (fun a => garblingPadAt (matrix a) coins values (some (u, row a)) v bit column)
      (2 * garblingDrawCost F κ ellP + 5 * quadProcessorUnit F κ) := by
  unfold garblingPadAt
  dsimp only
  split
  · exact (readRow column).budget (Nat.zero_le _)
  · exact fixedPad K matrix readMatrix (label coins v bit) column

/-- Generate any scalar coordinate from the current challenge and the fixed
words. A branch of the scalar's computation depends only on the public layout,
input, label tape, and processed prefix. -/
theorem garblingScalar_computes (K : QuadProcessor F κ src)
    (matrix : (a : α) → MatrixPower F κ (K.desc a) ellP)
    (row : (a : α) → Fin (wB ellP) → K.Group .two a) (u : Position q)
    (readMatrix : ∀ i j, K.GroupComputes .two (fun a => matrix a i j) 0)
    (readRow : ∀ j, K.GroupComputes .two (fun a => row a j) 0)
    (layout : Layout q n o) (x : def_bits n) (coins : WireCoins q ellP)
    (processed : List (Position q)) (fresh : OpeningIndex q ellP → def_bits ellP)
    (index : OpeningIndex q ellP) :
    K.GroupComputes .two (fun a => hybridScalar layout x coins (matrix a) processed (some (u, row a))
      (fun j => modPDraw (p := F.order κ (K.desc a)) (fresh j)) index) (garblingScalarCost F κ ellP) := by
  let U := quadProcessorUnit F κ
  let B := garblingDrawCost F κ ellP
  let v : Position q := ⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩
  have hZero := (K.groupZero .two).budget (by unfold garblingScalarCost; omega : U ≤ garblingScalarCost F κ ellP)
  have hBit (b : Bool) :=
    (fixedBitPower K b).budget (by unfold garblingScalarCost; omega : 3 * U ≤ garblingScalarCost F κ ellP)
  have hFresh := (K.bracket .two (fixedScalarWord K (fresh index))).budget
    (by unfold garblingScalarCost; omega : B + 2 * U ≤ garblingScalarCost F κ ellP)
  unfold hybridScalar
  dsimp only
  change K.GroupComputes .two (fun a => match scalarBand index.2 with
    | .source k => bracketElement F .two κ (K.desc a)
        ((((sourceValue x (layout.cell v)).map (fun b => label coins v b k)).getD false).toNat : K.Scalar a)
    | .gate r k => match layout.cell v with
      | .gate g =>
        if r.val < 2 ^ g.arity then
          let colours := colourWord g.arity r.val
          if usesProcessedInactive g (fun w => labelColour (label coins w (layout.values x w))) processed colours then
            bracketElement F .two κ (K.desc a) (modPDraw (fresh index))
          else
            let args := fun j => colours j ^^ wireMask coins (g.input j).position
            bracketElement F .two κ (K.desc a) ((label coins v (g.table args) k).toNat : K.Scalar a) +
              ∑ j, garblingPadAt (matrix a) coins (layout.values x) (some (u, row a)) (g.input j).position
                (args j) (padColumn (g.input j).useIndex (otherColourCode colours j) k)
        else 0
      | _ => 0
    | .mask => if isOutput layout v then bracketElement F .two κ (K.desc a)
        ((wireMask coins v).toNat : K.Scalar a) else 0) _
  cases hBand : scalarBand index.2 with
  | source k => exact hBit _
  | mask =>
    by_cases h : isOutput layout v
    · simpa only [h, ite_true] using hBit (wireMask coins v)
    · simpa only [ite_eq_right h] using hZero
  | gate r k =>
    cases hCell : layout.cell v with
    | zero => exact hZero
    | const b => exact hZero
    | input i => exact hZero
    | gate g =>
      by_cases hr : r.val < 2 ^ g.arity
      · let colours := colourWord g.arity r.val
        let activeColour := fun w => labelColour (label coins w (layout.values x w))
        by_cases h : usesProcessedInactive g activeColour processed colours
        · dsimp only [activeColour, colours] at h
          simpa only [ite_eq_left hr, ite_eq_left h] using hFresh
        · let args := fun j => colours j ^^ wireMask coins (g.input j).position
          let terms := fun (j : Fin g.arity) a => garblingPadAt (matrix a) coins (layout.values x)
            (some (u, row a)) (g.input j).position (args j)
            (padColumn (g.input j).useIndex (otherColourCode colours j) k)
          have hSum := K.groupSum (f := terms) (fun j => garblingPadAt_computes K matrix row u
            readMatrix readRow coins (layout.values x) (g.input j).position (args j)
            (padColumn (g.input j).useIndex (otherColourCode colours j) k))
          have hAdd := K.groupAdd (fixedBitPower K (label coins v (g.table args) k)) hSum
          apply (hAdd.eq_output ?_).budget
          · simp only [Fintype.card_fin]
            change 3 * U + (g.arity * (2 * B + 5 * U + U) + U) + U ≤ garblingScalarCost F κ ellP
            rw [show 2 * B + 5 * U + U = 2 * B + 6 * U by omega]
            have bound := Nat.mul_le_mul_right (2 * B + 6 * U) g.arity_le
            change _ ≤ 6 * (2 * B + 6 * U) + 5 * U
            omega
          · intro a
            dsimp only [activeColour, colours] at h
            simp only [ite_eq_left hr, ite_eq_right h]
            rfl
      · simpa only [hr, ite_false] using hZero

end Obfuscation.FE1

end
