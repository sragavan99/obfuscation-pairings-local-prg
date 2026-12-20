module

public import Obfuscation.Lib.FE1.TerminalCoefficientReadout
public import Obfuscation.Defs.FE1.SelectorForest
public import Obfuscation.Defs.FE1.Descents
import Obfuscation.Lib.FE1.OrderSelectorSums
import Obfuscation.Lib.FE1.DescentLayoutLaw
import Obfuscation.Lib.Bilinear.ForestStateLaw
import Obfuscation.Lib.Bilinear.ForestStructure
import Obfuscation.Lib.Bilinear.RoundPublicTerms
import Obfuscation.Lib.Bilinear.RoundPublicTargets
import Obfuscation.Lib.Bilinear.WeightedCellFacts
import Obfuscation.Lib.Bilinear.LayerPositions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's polynomial-time signed integer powers,
products and sums, and list composition; Mathlib's finite sum and sorted
finite-set identities.
Checks the bounded weighted sum of live descent coefficients in the native
selector's bit-place, invocation and cell order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

/-- Live coefficient readout uses the same public closure at every descent level. -/
theorem terminalLayoutFacts (hd : D.direct = false) (t : ℕ) :
    (D.levelLayout t).WellShaped D.schedule ∧
      (D.levelLayout t).PublicClosed D.schedule (D.levelAddresses t) := by
  let arrays : Fin roots → Arrays k M m := fun _ _ _ _ => 0
  let weights : D.Weights := fun _ _ _ _ =>
    ⟨fun _ => ⟨0, by positivity⟩, fun _ => ⟨0, by positivity⟩⟩
  let forest := D.numericalForest weights arrays
  have hBits : ∀ i, BitArrays (arrays i) := by
    intro i
    simp [BitArrays, arrays, IsBit]
  have same : forestPublicShape forest = D.forestShapes := D.numericalForest_shape_eq hd
  have reduced := descentForest_state_invariants D.addresses D.rule weights D.roundsPos D.rowsPos
    D.admissible arrays hBits
  have unique := descentForest_address_nodup D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays
  have children := descentForest_levelClosed D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays t
  exact ⟨descentLevel_wellShaped same t (fun node hn => (reduced node hn).1),
    descentLevel_publicClosed same t D.addresses (descentLevel_closed same t D.addresses children unique)⟩

end DescentPlan

abbrev TerminalWeightedTerm := ℤ × TerminalCoeffInput
abbrev TerminalWeightedTermEncoding := encProd encIntBin TerminalCoeffInputEncoding

/-- Sum signed multiples of queried entries of the live descent matrices. -/
def terminalWeightedSum (k : ℕ) (terms : List TerminalWeightedTerm) : ℤ :=
  (terms.map fun (weight, query) => weight * terminalLevelCoefficient k query).sum

theorem terminalWeightedSum_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalWeightedSum k) (encList TerminalWeightedTermEncoding) encIntBin := by
  let hTerm := ComputableInPolyTime.id' (encIn := TerminalWeightedTermEncoding)
  have hCoeff := (terminalLevelCoefficient_polyTime k).comp hTerm.snd'
  have hProduct := ComputableInPolyTime.intBin_mul' hTerm.fst' hCoeff
  exact ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.map hProduct)

/-- The address and coefficient multiplier associated to each weighted invocation. -/
abbrev TerminalWeightedInput :=
  (TerminalLevelInput × TerminalRawAddress) × (ℕ × ℕ) × List TileCellCode × ℕ × ℕ

abbrev TerminalWeightedInputEncoding := encProd (encProd TerminalLevelInputEncoding TerminalRawAddressEncoding)
  (encProd (encProd encUnary encUnary) (encProd (encList TileCellCodeEncoding) (encProd encUnary encUnary)))

def terminalWeightedTerms (p : TerminalWeightedInput) : List TerminalWeightedTerm :=
  (List.range p.2.1.2).flatMap fun a =>
    (List.range p.2.1.2).flatMap fun b =>
      p.2.2.1.map fun cell =>
        ((2 : ℤ) ^ (a + b), p.1.1, terminalRawChildAddress p.1.2 [1, p.2.1.1, a, b], cell, p.2.2.2)

set_option maxHeartbeats 900000 in
theorem terminalWeightedTerms_polyTime :
    ComputableInPolyTime terminalWeightedTerms TerminalWeightedInputEncoding
      (encList TerminalWeightedTermEncoding) := by
  let input := TerminalWeightedInputEncoding
  let withA := encProd input encUnary
  let withB := encProd withA encUnary
  let hIn := ComputableInPolyTime.id' (encIn := input)
  let p := ComputableInPolyTime.fst input encUnary
  let first := ComputableInPolyTime.snd input encUnary
  let pa := ComputableInPolyTime.fst withA encUnary
  let second := ComputableInPolyTime.snd withA encUnary
  let pb := ComputableInPolyTime.fst withB TileCellCodeEncoding
  let cell := ComputableInPolyTime.snd withB TileCellCodeEncoding
  let fields := pb.fst'.fst'
  have exponent := ComputableInPolyTime.unary_add' pb.fst'.snd' pb.snd'
  have weight := ComputableInPolyTime.intBin_pow'
    (ComputableInPolyTime.const (encOut := encIntBin) (2 : ℤ)) exponent
  have edge := ComputableInPolyTime.cons' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.cons' fields.snd'.fst'.fst'
      (ComputableInPolyTime.cons' pb.fst'.snd' (ComputableInPolyTime.cons' pb.snd' (ComputableInPolyTime.const []))))
  have path := terminalRawChildAddress_polyTime.comp (fields.fst'.snd'.prod edge)
  have term := weight.prod (fields.fst'.fst'.prod (path.prod (cell.prod fields.snd'.snd'.snd')))
  have cells := ComputableInPolyTime.mapWithInput
    (f := fun (p : (TerminalWeightedInput × ℕ) × ℕ) cell =>
      ((2 : ℤ) ^ (p.1.2 + p.2), p.1.1.1.1,
        terminalRawChildAddress p.1.1.1.2 [1, p.1.1.2.1.1, p.1.2, p.2], cell, p.1.1.2.2.2))
    pa.fst'.snd'.snd'.fst' term
  have secondBits := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TerminalWeightedInput × ℕ) b =>
      p.1.2.2.1.map fun cell =>
        ((2 : ℤ) ^ (p.2 + b), p.1.1.1, terminalRawChildAddress p.1.1.2 [1, p.1.2.1.1, p.2, b], cell, p.1.2.2.2))
    (ComputableInPolyTime.range.comp p.snd'.fst'.snd') cells
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hIn.snd'.fst'.snd') secondBits

theorem terminalWeightedCoefficient_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalWeightedSum k ∘ terminalWeightedTerms)
      TerminalWeightedInputEncoding encIntBin :=
  (terminalWeightedSum_polyTime k).comp terminalWeightedTerms_polyTime

abbrev TerminalWeightedTargetsInput :=
  (ℕ × ℕ) × List PublicHistory × PublicGrid × List PartitionCell
abbrev TerminalWeightedTargetsInputEncoding := encProd (encProd encUnary encUnary)
  (encProd (encList PublicHistoryEncoding) (encProd PublicGridEncoding PartitionGridEncoding))

/-- Compute the raw target address within the weighted child for each matching cell. -/
def terminalWeightedTargets (p : TerminalWeightedTargetsInput) : List TileCellCode :=
  let children := rawReducedHistories p.1.1 (rawWeightedBucketCounts p.1.1 p.1.2) p.2.1
  p.2.2.2.map fun cell => rawWeightedTarget p.1.1 p.1.2 children p.2.2.1 (boundedGridCell p.1.1 cell)

theorem terminalWeightedTargets_polyTime :
    ComputableInPolyTime terminalWeightedTargets TerminalWeightedTargetsInputEncoding (encList TileCellCodeEncoding) := by
  let input := TerminalWeightedTargetsInputEncoding
  let h := ComputableInPolyTime.id' (encIn := input)
  let p := ComputableInPolyTime.fst input PartitionCellEncoding
  let cell := ComputableInPolyTime.snd input PartitionCellEncoding
  have buckets := rawWeightedBucketCounts_polyTime.comp p.fst'
  have children := rawReducedHistories_polyTime.comp (p.fst'.fst'.prod (buckets.prod p.snd'.fst'))
  have place := boundedGridCell_polyTime.comp (p.fst'.fst'.prod cell)
  have visit := rawWeightedTarget_polyTime.comp
    (p.fst'.fst'.prod (p.fst'.snd'.prod (children.prod (p.snd'.snd'.fst'.prod place))))
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalWeightedTargetsInput) cell => rawWeightedTarget p.1.1 p.1.2
      (rawReducedHistories p.1.1 (rawWeightedBucketCounts p.1.1 p.1.2) p.2.1) p.2.2.1 (boundedGridCell p.1.1 cell))
    h.snd'.snd'.snd' visit

private theorem terminalSumFlatMap {A B : Type} (l : List A) (f : A → List B) (value : B → ℤ) :
    ((l.flatMap f).map value).sum = (l.map fun a => ((f a).map value).sum).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

set_option maxHeartbeats 1100000 in
/-- The live weighted sum is the native inherited selector coefficient. -/
theorem terminalWeightedCoefficient_eq {k M m roots n u v : ℕ} {F : def_pairing} {κ : ℕ}
    (s : Schedule k) (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n))
    (ν : Step k) (parent : ForestAddress roots n) (sh : Shape M) (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (well : (descentLevelLayout s shapes (parent.level + 1)).WellShaped s)
    (closed : (descentLevelLayout s shapes (parent.level + 1)).PublicClosed s
      (descentLevelAddresses s a shapes (parent.level + 1)))
    (slot : SelectorOutputSlot F κ (s.r M ν) (SelectorNodeGrid s ν (a parent.root) sh) (SelectorNodeMatching M s ν))
    (inner : Fin 2) (i : Fin u) (j : Fin v) :
    let level := parent.level + 1
    let B := s.B M ν.round
    let B' := s.B M ν.next
    let invocation := selectorInvocationEquiv F κ (s.r M ν) (slot.2.1, slot.2.2.1, slot.2.2.2, inner)
    let targets := terminalWeightedTargets ((B, B'), publicHistories sh (a parent.root ν.round),
      publicGrid slot.1.1, describeGridCells slot.1.2.val)
    terminalWeightedSum k (terminalWeightedTerms ((terminalLevelInput s a shapes level, terminalRawAddress parent),
      (invocation.val, n), targets, i.val, j.val)) =
      selectorWeightedCoefficient F κ s ν (a parent.root) sh parent hdiv
        (fun addr code => selectorExtendCoefficient (descentLevelCoefficient s a shapes level addr code))
        slot inner i j := by
  let level := parent.level + 1
  let B := s.B M ν.round
  let B' := s.B M ν.next
  let invocation := selectorInvocationEquiv F κ (s.r M ν) (slot.2.1, slot.2.2.1, slot.2.2.2, inner)
  let hist := publicHistories sh (a parent.root ν.round)
  let grid := slot.1.1
  let matching := slot.1.2.val
  let points := (gridCellOrder B).filter fun c => decide (c ∈ matching)
  let levelData := terminalLevelInput s a shapes level
  let addr (b₁ b₂ : Fin n) := parent.child (.weighted invocation.val b₁ b₂)
  let raw (c : GridCell B) := rawWeightedTarget B B' (rawReducedHistories B (rawWeightedBucketCounts B B') hist)
    (publicGrid grid) (c.1.val, c.2.val)
  have hTargets :
      terminalWeightedTargets ((B, B'), hist, publicGrid grid, describeGridCells matching) = points.map raw := by
    unfold terminalWeightedTargets describeGridCells
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, boundedGridCell_eq]
    rfl
  have hSum (b₁ b₂ : Fin n) :
      (points.map fun c => terminalLevelCoefficient k (levelData, terminalRawAddress (addr b₁ b₂), raw c, i.val, j.val)).sum =
      ∑ c ∈ matching, (weightedCell s ν (a parent.root) sh hdiv grid c).elim 0 (fun target =>
        selectorExtendCoefficient (descentLevelCoefficient s a shapes level (addr b₁ b₂) target.code) i j) := by
    let term (c : GridCell B) :=
      (weightedCell s ν (a parent.root) sh hdiv grid c).elim 0 fun target =>
        selectorExtendCoefficient (descentLevelCoefficient s a shapes level (addr b₁ b₂) target.code) i j
    have hMatch : points.toFinset = matching := by
      ext c
      simp [points, gridCell_mem_order]
    have hNodup := (gridCellOrder_nodup B).filter fun c => decide (c ∈ matching)
    change _ = matching.sum term
    rw [← hMatch, List.sum_toFinset term hNodup]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    obtain ⟨target, hCell⟩ := weightedCell_total hdiv grid c
    have hRaw := rawWeightedTarget_eq sh (a parent.root ν.round) hdiv grid c
    rw [hCell, Option.elim_some] at hRaw
    change raw c = target.code at hRaw
    change terminalLevelCoefficient k (levelData, terminalRawAddress (addr b₁ b₂), raw c, i.val, j.val) = term c
    unfold term
    rw [show weightedCell s ν (a parent.root) sh hdiv grid c = some target from hCell, hRaw]
    exact terminalLevelCoefficient_eq s a shapes level well closed (addr b₁ b₂) target.code i j
  dsimp only
  change terminalWeightedSum k (terminalWeightedTerms ((levelData, terminalRawAddress parent),
      (invocation.val, n), terminalWeightedTargets ((B, B'), hist, publicGrid grid, describeGridCells matching), i.val, j.val)) = _
  rw [hTargets]
  conv_rhs =>
    change ∑ b₁ : Fin n, ∑ b₂ : Fin n, (2 : ℤ) ^ (b₁.val + b₂.val) *
      ∑ c ∈ matching, (weightedCell s ν (a parent.root) sh hdiv grid c).elim 0 (fun target =>
        selectorExtendCoefficient (descentLevelCoefficient s a shapes level (addr b₁ b₂) target.code) i j)
  simp only [terminalWeightedSum, terminalWeightedTerms, terminalSumFlatMap, range_eq_finRange, List.map_map]
  simp only [← List.ofFn_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro b₁ _
  apply Finset.sum_congr rfl
  intro b₂ _
  change (points.map (fun c => (2 : ℤ) ^ (b₁.val + b₂.val) *
    terminalLevelCoefficient k (levelData,
      terminalRawChildAddress (terminalRawAddress parent) [1, invocation.val, b₁.val, b₂.val], raw c, i.val, j.val))).sum = _
  rw [List.sum_map_mul_left]
  rw [show [1, invocation.val, b₁.val, b₂.val] =
    terminalEdgeCode (.weighted invocation.val b₁ b₂) from rfl, terminalRawChildAddress_eq]
  exact congrArg ((2 : ℤ) ^ (b₁.val + b₂.val) * ·) (hSum b₁ b₂)

end Obfuscation.FE1

end
