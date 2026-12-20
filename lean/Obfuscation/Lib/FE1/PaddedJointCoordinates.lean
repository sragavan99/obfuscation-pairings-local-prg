module

public import Obfuscation.Lib.FE1.PaddedJointRoundTables
public import Obfuscation.Lib.FE1.PaddedRootAdviceDimensions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Checks arithmetic for a terminal root's template and pattern index, row and
column movements, and the scalar port offsets of the compiled wiring.
Outside Lean: cslib-frontier's `BitString.testBit_equivFin`, `binary_lt'`,
`binary_two_pow`, `binary_xor'` and `binary_min_unary'`, and Mathlib's
`finProdFinEquiv_apply_val`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Sharing Cslib Turing.MultiTapeTM ComputableInPolyTime

def jointRowMovement (q code : ℕ) (row : ℕ) : ℕ :=
  if q < code then row ^^^ 2 ^ (code - q - 1) else row

def jointColumnMovement (q code : ℕ) (column : ℕ) : ℕ :=
  if 0 < code ∧ code ≤ q then column ^^^ 2 ^ (code - 1) else column

def jointMovedCoordinate (moveRow : Bool) (q code side coordinate : ℕ) : ℕ :=
  min side (if moveRow then jointRowMovement q code coordinate else jointColumnMovement q code coordinate)

theorem jointMovedCoordinate_polyTime {α : Type} {enc : α ↪ List Bool}
    (moveRow : Bool) {q code side coord : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (hCode : ComputableInPolyTime code enc encUnary)
    (hSide : ComputableInPolyTime side enc encUnary) (hCoord : ComputableInPolyTime coord enc encUnary) :
    ComputableInPolyTime (fun p => jointMovedCoordinate moveRow (q p) (code p) (side p) (coord p)) enc encUnary := by
  let coordBin := unary_to_binary.comp hCoord
  let flipped := fun {n : α → ℕ} (exp : ComputableInPolyTime n enc encUnary) =>
    binary_xor' coordBin (binary_two_pow.comp exp)
  cases moveRow
  · simp only [jointMovedCoordinate, Bool.false_eq_true, ite_false, jointColumnMovement]
    exact binary_min_unary' hSide (ite_decide (decide_and (unary_lt' (const 0) hCode) (unary_le' hCode hq))
      (flipped (unary_sub' hCode (const 1))) coordBin)
  · simp only [jointMovedCoordinate, ite_true, jointRowMovement]
    exact binary_min_unary' hSide (ite_decide (unary_lt' hq hCode)
      (flipped (unary_sub' (unary_sub' hCode hq) (const 1))) coordBin)

theorem jointRowCoordinate_eq (q : ℕ) (off : Fin (1 + 2 * q)) (row : Fin (Routing.M q)) :
    jointMovedCoordinate true q off.val (Routing.M q) row.val = (OutputMatrix.rowPermutation q off row).val := by
  unfold jointMovedCoordinate jointRowMovement OutputMatrix.rowPermutation
  simp only [ite_true]
  split
  · rename_i h
    exact Nat.min_eq_right (OutputMatrix.flipCoordinate q ⟨off.val - q - 1, by have := off.isLt; omega⟩ row).isLt.le
  · exact Nat.min_eq_right row.isLt.le

theorem jointColumnCoordinate_eq (q : ℕ) (off : Fin (1 + 2 * q)) (column : Fin (Routing.M q)) :
    jointMovedCoordinate false q off.val (Routing.M q) column.val =
      (OutputMatrix.columnPermutation q off column).val := by
  unfold jointMovedCoordinate jointColumnMovement OutputMatrix.columnPermutation
  simp only [Bool.false_eq_true, ite_false]
  split
  · rename_i h
    exact Nat.min_eq_right (OutputMatrix.flipCoordinate q ⟨off.val - 1, by omega⟩ column).isLt.le
  · exact Nat.min_eq_right column.isLt.le

theorem jointOffsetCode_eq {q : ℕ} (o : Routing.Offset q) :
    (LocalVariables.offsetEquiv q o).val = (Routing.offsetCode o).val := by
  cases o <;> rfl

theorem jointRootOrdinalPair_eq {q ell W h S arity : ℕ}
    (root : Fin (rootCount q ell W h S arity)) :
    rootOrdinalPair (2 ^ (6 * arity)) root.val =
      ((templateOrdinal q ell W h S ((rootOrdinal q ell W h S arity).symm root).1).val,
        (BitString.equivFin (6 * arity) ((rootOrdinal q ell W h S arity).symm root).2).val) := by
  obtain ⟨p, rfl⟩ := (rootOrdinal q ell W h S arity).surjective root
  rw [Equiv.symm_apply_apply]
  exact rootOrdinalPair_prod _

theorem jointRootPatternBit_eq {q ell W h S arity : ℕ} (root : Fin (rootCount q ell W h S arity))
    (round : Fin (6 * arity)) :
    (rootOrdinalPair (2 ^ (6 * arity)) root.val).2.testBit round.val =
      ((rootOrdinal q ell W h S arity).symm root).2 round := by
  rw [jointRootOrdinalPair_eq]
  exact BitString.testBit_equivFin _ _

theorem jointAddressWidth_polyTime (C : Configuration) :
    ComputableInPolyTime (fun p => SPRG.addressWidth (C.nativeLength (instanceOfShape p)))
      shapeEncoding encUnary :=
  (unary_clog_const 2).comp (unary_add' (computable_nativeLength C) (const 1))

theorem jointRowWidth_polyTime (C : Configuration) :
    ComputableInPolyTime (fun p => SPRG.rowWidth (C.nativeLength (instanceOfShape p)) C.generator.arity)
      shapeEncoding encUnary :=
  unary_add' (unary_mul' (const C.generator.arity) (jointAddressWidth_polyTime C))
    (const (2 ^ C.generator.arity))

theorem jointPublicFieldWidth_polyTime (C : Configuration) :
    ComputableInPolyTime
      (fun p => SPRG.publicFieldLength (C.nativeLength (instanceOfShape p)) C.constants.tapeExponent)
      shapeEncoding encUnary := by
  have seed := computable_seedTapeWidth C
  exact unary_add' ((unary_clog_const 2).comp (unary_add' seed (const 1))) seed

theorem jointTerminalRowWire_eq (C : Configuration) (I : Instance)
    (share : Fin (C.shares I)) (row : Fin (C.matrixSide I))
    (bit : Fin (SPRG.rowWidth (C.nativeLength I) C.generator.arity)) :
    (terminalRowWire C I share row bit).val = share.val * C.wiringWidth I +
      (SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent +
        (row.val * SPRG.rowWidth (C.nativeLength I) C.generator.arity + bit.val)) := by
  simp only [terminalRowWire, Fin.val_castAdd, finProdFinEquiv_apply_val]
  let block := finProdFinEquiv (row, bit)
  change (Fin.natAdd (SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent) block).val +
    C.wiringWidth I * share.val = _
  rw [Fin.val_natAdd]
  dsimp only [block]
  rw [finProdFinEquiv_apply_val]
  ac_rfl

theorem jointTerminalRootAddressWire_eq (C : Configuration) (I : Instance)
    (root : TerminalRoot C I) (round : Fin C.levels) (row : Fin (C.matrixSide I))
    (bit : Fin (SPRG.addressWidth (C.nativeLength I))) :
    let coord := terminalRootCoordinate C I root round row
    (terminalRootAddressWire C I root round row bit).val =
      coord.1.val * C.wiringWidth I +
        (SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent +
          (coord.2.1.val * SPRG.rowWidth (C.nativeLength I) C.generator.arity +
            (coord.2.2.val * SPRG.addressWidth (C.nativeLength I) + bit.val))) := by
  intro coord
  let port : Fin (SPRG.rowWidth (C.nativeLength I) C.generator.arity) :=
    Fin.castAdd (2 ^ C.generator.arity) (finProdFinEquiv (coord.2.2, bit))
  calc
    _ = coord.1.val * C.wiringWidth I +
        (SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent +
          (coord.2.1.val * SPRG.rowWidth (C.nativeLength I) C.generator.arity + port.val)) :=
      jointTerminalRowWire_eq C I coord.1 coord.2.1 port
    _ = _ := by
      have hPort : port.val = bit.val + SPRG.addressWidth (C.nativeLength I) * coord.2.2.val :=
        finProdFinEquiv_apply_val (coord.2.2, bit)
      rw [hPort]
      ac_rfl

end Obfuscation.FE1

end
