module

public import Obfuscation.Statements.lem_short_side
import Obfuscation.Lib.FE1.ShortSideBounds
import Obfuscation.Proofs.lem_dims
import Mathlib.Tactic.Ring

/-!
Checks the simultaneous degree bounds of `lem:short-side`, with the coefficient
chosen after the root degree and the encoding exponent chosen before it.
Outside Lean: `Mathlib.Data.Nat.Log` (`Nat.clog_le_of_le_pow` and `Nat.lt_two_pow_self`)
and `Mathlib.Algebra.Order.Group.Nat` (monotonicity of natural-number powers).
-/

@[expose] public section

namespace Obfuscation

open FE1 ExpGarbling LocalVariables OpenPower Sharing

theorem lem_short_side : Statements.lem_short_side := by
  intro B c capacityFloor tapeExponent F P jP hB _hP hc hFloor hjP
  let E := 2 ^ 9 * jP
  refine ⟨E, rfl, fun H hH => ?_⟩
  let C : Constants := ⟨capacityFloor, H, tapeExponent⟩
  let Shape := { I : Instance // I.Valid B c C }
  let Y (s : Shape) := s.val.innerY B c C
  let q (s : Shape) := s.val.gridLog B c C
  let W (s : Shape) := s.val.groupW B c C
  let kap (s : Shape) := s.val.groupParameter B c C P jP
  let Pp (s : Shape) := s.val.orderBits B c C P jP
  let ellP (s : Shape) := s.val.drawBits B c C P jP
  let hS (s : Shape) := s.val.shareCount B c C
  let h (s : Shape) := s.val.sharingIndex B c C
  let aux (s : Shape) := formulaAuxLength (ellP s) (W s) (hS s)
  let S₀ (s : Shape) := formulaCap (ellP s) (W s) (hS s)
  let l (s : Shape) := 2 * S₀ s
  let bound (s : Shape) := 2 ^ 514 * aux s ^ 128
  let tracks (s : Shape) := Routing.D (q s)
  let scalarPositions (s : Shape) := AM (q s) (ellP s)
  let formulas (s : Shape) := encodedBitCount (q s) (ellP s) (W s) (hS s)
  let locals (s : Shape) := JLoc (q s) (ellP s) (W s)
  let mask (s : Shape) := maskWidth (ellP s) (W s)
  let openWidth (s : Shape) := openedWidth (ellP s) (W s) (hS s)
  let labelWidth (s : Shape) := ellM (ellP s)
  let matrixCols (s : Shape) := wB (ellP s)
  let message (s : Shape) := s.val.messageWidth
  let extended (s : Shape) := message s + NB (ellP s)
  let P₀ (s : Shape) := s.val.outputTypes B c C P jP
  let te (s : Shape) := emittedTemplates (q s) (ellP s) (W s) (h s) (S₀ s)
  let tΩ (s : Shape) := rawTemplates (q s) (ellP s) (W s) (h s)
  let t₀ (s : Shape) := templateCount (q s) (ellP s) (W s) (h s) (S₀ s)
  let d := 4 * jP
  let t := 2 * d + 1
  let L := 4 * E + 2 * t + 15
  have hY (s : Shape) : 0 < Y s := s.val.innerY_pos B c C
  have hSharesEq (s : Shape) : h s + 1 = hS s := s.val.sharingIndex_succ B c C
  have hq : ShortSideBound Y 1 q := by
    refine ⟨H, fun s => ?_⟩
    have hMatrix : s.val.matrixWidth B c C ≤ Y s ^ H := (lem_dims B c C s.val s.property).2.2.1
    have hBase : Y s ≤ (2 : ℕ) ^ Y s := Nat.lt_two_pow_self.le
    have hWidth : 2 ^ q s ≤ (2 ^ Y s) ^ H :=
      (s.val.routingWidth_eq B c C).le.trans (hMatrix.trans (Nat.pow_le_pow_left hBase H))
    rw [← pow_mul] at hWidth
    simpa only [pow_one, Nat.mul_comm H] using (Nat.pow_le_pow_iff_right (by decide)).mp hWidth
  have hYSize : ShortSideBound Y 1 Y := ⟨1, fun _ => by simp⟩
  have hW : ShortSideBound Y 1 W := by
    refine (hYSize.add (hq.add_const hY 2)).value_mono ?_
    intro s
    change Y s + Nat.clog 2 (2 * s.val.matrixWidth B c C + 2) ≤ Y s + (q s + 2)
    apply Nat.add_le_add_left
    apply Nat.clog_le_of_le_pow
    rw [← s.val.routingWidth_eq B c C]
    change 2 * 2 ^ q s + 2 ≤ 2 ^ (q s + 2)
    rw [pow_add]
    have hPow := Nat.two_pow_pos (q s)
    omega
  have hTracks : ShortSideBound Y 1 tracks := by
    refine ((hq.scale_mul 8).add_const hY 1).value_mono ?_
    intro s
    unfold tracks Routing.D Routing.bM
    omega
  have hShares : ShortSideBound Y 5 hS := by
    simpa only [Nat.one_mul, hS, Instance.shareCount, Y] using hYSize.pow 5
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hW4 : ShortSideBound Y d (fun s => (W s) ^ 4) :=
    ((hW.pow 4).degree_mono hY (by omega))
  have hKap : ShortSideBound Y d kap := by
    simpa only [Nat.one_mul, kap, Instance.groupParameter, d, W] using (hW.pow d).scale_mul (Instance.groupInitial P jP)
  have hPp : ShortSideBound Y d Pp := (hKap.scale_mul P.upperOrderCoefficient).add_const hY 1
  have hEllP : ShortSideBound Y d ellP := (hKap.scale_mul P.upperOrderCoefficient).add (hW4.scale_mul 2)
  have hLabel : ShortSideBound Y d labelWidth := (hEllP.scale_mul 2).add_const hY 1
  have hCols : ShortSideBound Y d matrixCols := hLabel.scale_mul (6 * 32)
  have hMask : ShortSideBound Y d mask := ((hEllP.scale_mul 2).add (hW4.scale_mul 2)).add_const hY 8
  have hOpen : ShortSideBound Y d openWidth := by
    refine hMask.add (((hShares.add_const hY 1).degree_mono hY hd).value_mono ?_)
    intro s
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hAux : ShortSideBound Y d aux := by
    simpa only [formulaAuxLength, aux, openWidth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (((hOpen.add (hShares.degree_mono hY hd)).add hEllP).add_const hY 1).scale_mul (2 ^ 16)
  have hMessage : ShortSideBound Y 1 message := hYSize.value_mono (fun s => by
    unfold message Y Instance.innerY Instance.innerYAtDepth Theorem.nextPowerOfTwo
    exact le_trans (by omega) (Nat.le_pow_clog (by decide) _))
  have hExtended : ShortSideBound Y (2 * d) extended := by
    simpa only [extended, NB, matrixCols, Nat.mul_assoc, two_mul] using
      (hMessage.degree_mono hY (by omega : 1 ≤ d + d)).add ((hCols.scale_mul 2).mul hEllP)
  have hScalar : ShortSideBound Y (d + 1) scalarPositions := by
    simpa only [scalarPositions, AM, wireScalars, labelWidth, Nat.add_comm, Nat.mul_comm] using
      hTracks.mul ((hLabel.scale_mul 65).add_const hY 1)
  have hFormulas : ShortSideBound Y t formulas := by
    simpa only [formulas, encodedBitCount, scalarPositions, openWidth, t, two_mul,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hScalar.mul hOpen
  let maskTypes (s : Shape) := maskTypeCount (q s) (ellP s) (W s)
  have hMaskTypes : ShortSideBound Y t maskTypes := by
    simpa only [maskTypes, maskTypeCount, scalarPositions, mask, t, two_mul,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hScalar.mul hMask
  let wireCoins (s : Shape) := wireCoinCount (q s) (ellP s)
  have hWireCoins : ShortSideBound Y (1 + d) wireCoins :=
    hTracks.mul ((hEllP.scale_mul 4).add_const hY 1)
  have hOffsets : ShortSideBound Y 1 (fun s => 1 + Routing.bM (q s)) := by
    simpa only [Routing.bM, add_comm 1] using (hq.scale_mul 2).add_const hY 1
  have hLocals : ShortSideBound Y t locals :=
    ((hOffsets.mul hWireCoins).degree_mono hY (by dsimp [t]; omega)).add hMaskTypes
  have hEncoding : ShortSideBound Y E bound := by
    have hDegree : d * 128 = E := by unfold d E; omega
    rw [← hDegree]
    exact (hAux.pow 128).scale_mul (2 ^ 514)
  have hGraph : ShortSideBound Y E l := hEncoding.value_mono
    (fun s => formulaGraphOrder_le (ellP s) (W s) (hS s))
  let pad (s : Shape) := formulaPaddingIndex (S₀ s)
  let scalars (s : Shape) := scalarCount (pad s)
  let inner (s : Shape) := innerCount (pad s) (locals s)
  let mentioning (s : Shape) := mentioningCount (h s)
  let leaves (s : Shape) := connectorLeafCount (pad s) (h s) (locals s)
  let vertices (s : Shape) := scalarVertexCount (pad s) (h s) (locals s)
  let slots (s : Shape) := formulaSlotCount (pad s) (h s) (locals s)
  have hPad (s : Shape) : pad s + 2 = l s := by
    have pos : 0 < S₀ s := Nat.two_pow_pos _
    unfold pad formulaPaddingIndex l
    omega
  have hScalars : ShortSideBound Y (2 * E) scalars := by
    rw [mul_comm]
    refine (hGraph.pow 2).value_mono ?_
    intro s
    unfold scalars scalarCount
    rw [hPad s, pow_two]
    exact Nat.mul_le_mul_right _ (by have := hPad s; omega)
  have hInner : ShortSideBound Y (2 * E + t) inner := hScalars.mul (hLocals.add_const hY 1)
  have hMentioning : ShortSideBound Y 10 mentioning := by
    refine ((hShares.pow 2).scale_mul 3).value_mono ?_
    intro s
    have hCube : (h s + 1) ^ 3 ≤ (h s) ^ 3 + 3 * (h s + 1) ^ 2 := by
      calc
        _ = (h s) ^ 3 + (3 * (h s) ^ 2 + 3 * h s + 1) := by ring
        _ ≤ _ := by
          rw [show 3 * (h s + 1) ^ 2 = 3 * h s ^ 2 + 6 * h s + 3 by ring]
          omega
    unfold mentioning mentioningCount
    rw [← hSharesEq s]
    omega
  have hLeaves : ShortSideBound Y (2 * E + t + 10) leaves := hInner.mul hMentioning
  have hVertices : ShortSideBound Y (2 * E + t + 15) vertices := by
    have hFirst := hInner.mul (hShares.pow 3)
    have hSecond := hShares.mul hLeaves
    change ShortSideBound Y (2 * E + t + 15) (fun s =>
      inner s * (h s + 1) ^ 3 + (h s + 1) * leaves s)
    simp only [hSharesEq]
    exact hFirst.add (by simpa only [show 5 + (2 * E + t + 10) = 2 * E + t + 15 by omega] using hSecond)
  have hSlots : ShortSideBound Y (4 * E + t + 10) slots := by
    have hEdges : ShortSideBound Y (2 * E + t + 10) (fun s => treeEdgeCount (leaves s)) := by
      refine (hLeaves.scale_mul 2).value_mono ?_
      intro s
      unfold treeEdgeCount
      omega
    have hBlock : ShortSideBound Y (4 * E + t + 10) (fun s => sharingMaskBlock (pad s)) := by
      refine ((hGraph.pow 2).degree_mono hY (by omega)).value_mono ?_
      intro s
      simp only [sharingMaskBlock, hPad]
      exact le_rfl
    exact hBlock.add (by simpa only [show 2 * E + (2 * E + t + 10) = 4 * E + t + 10 by omega] using (hScalars.mul hEdges))
  have hEmit : ShortSideBound Y L te := by
    change ShortSideBound Y L (fun s =>
      encodedBitCount (q s) (ellP s) (W s) (h s + 1) * (scalars s * vertices s))
    simp only [hSharesEq]
    simpa only [L, show t + (2 * E + (2 * E + t + 15)) = 4 * E + 2 * t + 15 by omega] using (hFormulas.mul (hScalars.mul hVertices))
  have hRaw : ShortSideBound Y L tΩ := by
    change ShortSideBound Y L (fun s => (h s + 1) * maskTypes s)
    simp only [hSharesEq]
    exact (hShares.mul hMaskTypes).degree_mono hY (by unfold L; omega)
  have hTemplates : ShortSideBound Y L t₀ := hEmit.add hRaw
  have hTypes : ShortSideBound Y L P₀ := by
    change ShortSideBound Y L (fun s => wireCoins s + maskTypes s +
      encodedBitCount (q s) (ellP s) (W s) (h s + 1) * slots s)
    simp only [hSharesEq]
    exact ((hWireCoins.degree_mono hY (by unfold L t; omega)).add
      (hMaskTypes.degree_mono hY (by unfold L; omega))).add
      ((hFormulas.mul hSlots).degree_mono hY (by unfold L; omega))
  let rows : List (ℕ × (Shape → ℕ)) := [
    (1, W), (1, tracks),
    (d, kap), (d, Pp), (d, ellP), (d, labelWidth), (d, matrixCols), (d, mask), (d, openWidth), (d, aux),
    ((2 * d), extended),
    ((d + 1), scalarPositions),
    (t, formulas), (t, locals),
    (E, bound),
    (L, P₀), (L, te), (L, tΩ), (L, t₀)]
  have rowBounds : ∀ row ∈ rows, ShortSideBound Y row.1 row.2 := by
    intro row member
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hW
    · exact hTracks
    · exact hKap
    · exact hPp
    · exact hEllP
    · exact hLabel
    · exact hCols
    · exact hMask
    · exact hOpen
    · exact hAux
    · exact hExtended
    · exact hScalar
    · exact hFormulas
    · exact hLocals
    · exact hEncoding
    · exact hTypes
    · exact hEmit
    · exact hRaw
    · exact hTemplates
  obtain ⟨coefficient, positive, common⟩ := ShortSideBound.commonCoefficient rows rowBounds
  refine ⟨coefficient, positive, ?_⟩
  intro I hSec hMsg hCap
  let s : Shape := ⟨I, hSec, hMsg, hCap, hB.1, hB.2.1, hc, hFloor, hH⟩
  have hExtDegree : 8 * jP = 2 * d := by unfold d; omega
  have hTemplateDegree : 4 * E + 16 * jP + 17 = L := by unfold L t d; omega
  dsimp only
  rw [hExtDegree, hTemplateDegree]
  refine ⟨?_, ?_, ?_, ?_, ?_, formulaGraphOrder_le (ellP s) (W s) (hS s), ?_, ?_⟩
  · intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact common (1, W) (by simp [rows]) s
    · exact common (1, tracks) (by simp [rows]) s
  · intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact common (d, kap) (by simp [rows]) s
    · exact common (d, Pp) (by simp [rows]) s
    · exact common (d, ellP) (by simp [rows]) s
    · exact common (d, labelWidth) (by simp [rows]) s
    · exact common (d, matrixCols) (by simp [rows]) s
    · exact common (d, mask) (by simp [rows]) s
    · exact common (d, openWidth) (by simp [rows]) s
    · exact common (d, aux) (by simp [rows]) s
  · intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst value
    exact common ((2 * d), extended) (by simp [rows]) s
  · intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst value
    exact common ((d + 1), scalarPositions) (by simp [rows]) s
  · intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact common (t, formulas) (by simp [rows]) s
    · exact common (t, locals) (by simp [rows]) s
  · intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst value
    exact common (E, bound) (by simp [rows]) s
  · intro value member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact common (L, P₀) (by simp [rows]) s
    · exact common (L, te) (by simp [rows]) s
    · exact common (L, tΩ) (by simp [rows]) s
    · exact common (L, t₀) (by simp [rows]) s

end Obfuscation

end
