module

public import Obfuscation.Lib.Bilinear.PartitionCap
public import Obfuscation.Lib.Bilinear.PartitionWordProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's polynomial-time composition rules (`flatMapWithInput`,
`filterWithInput`, `mapWithInput`, `listGetD_binary`, `listGetDWithInput`,
`idxOfWithInput`, `zipIdx`, `contains`, `binary_two_pow`, `binary_min_unary'`,
`unary_log_two`, `unary_div'`, `listTakeWithInput`, `listDropWithInput`),
CslibFrontier.Foundations.Data.List.EraseDups (`List.eraseDups_eq_map_fst_filter_zipIdx`),
and Mathlib.Algebra.Order.Floor.Div (`Nat.ceilDiv_eq_add_pred_div`).

Checks the explicit grid partition machine and the theorem (P4) of lem:matching-partition.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev PartitionCell := ℕ × ℕ
abbrev PartitionKey := (ℕ × ℕ) × ℕ

abbrev PartitionKeyEncoding := encProd PartitionCellEncoding encUnary
abbrev ColoursEncoding := encList (encList encUnary)
abbrev PartitionGridEncoding := encList PartitionCellEncoding
abbrev PartitionPairEncoding := encProd encUnary encUnary

def rawGridOrder (B : ℕ) : List PartitionCell :=
  (List.range B).flatMap fun x => (List.range B).map (x, ·)

theorem rawGridOrder_polyTime :
    ComputableInPolyTime rawGridOrder encUnary (encList PartitionCellEncoding) := by
  unfold rawGridOrder
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range_binary
    (ComputableInPolyTime.mapWithInput (f := fun p y => (p.2, y))
      (ComputableInPolyTime.range_binary.comp (ComputableInPolyTime.fst encUnary encNat))
      ((ComputableInPolyTime.fst (encProd encUnary encNat) encNat).snd'.prod
        (ComputableInPolyTime.snd (encProd encUnary encNat) encNat)))

theorem rawGridOrder_eq (B : ℕ) :
    rawGridOrder B = (gridCellOrder B).map fun c => (c.1.val, c.2.val) := by
  have hRange : List.range B = (List.finRange B).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  simp only [rawGridOrder, gridCellOrder, hRange, List.flatMap_map, List.map_map, List.map_flatMap,
    Function.comp_def]

def rawOutsideBand (s : ℕ) (c : PartitionCell) : Bool :=
  decide (16 * wordDistance s c.1 c.2 < 7 * s ∨ 9 * s < 16 * wordDistance s c.1 c.2)

theorem rawOutsideBand_polyTime :
    ComputableInPolyTime (fun p : ℕ × PartitionCell => rawOutsideBand p.1 p.2)
      PartitionWordEncoding encBool := by
  let hS := ComputableInPolyTime.fst encUnary PartitionCellEncoding
  have hDist := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 16) wordDistance_polyTime
  have hLow := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hS
  have hHigh := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 9) hS
  exact ComputableInPolyTime.decide_or (ComputableInPolyTime.unary_lt' hDist hLow)
    (ComputableInPolyTime.unary_lt' hHigh hDist)

def rawPartitionColours (B : ℕ) : List (List ℕ) :=
  (List.range (Nat.log 2 B + 1)).map (fun q => boundedGreedyColours q (min B (2 ^ q)))

theorem rawPartitionColours_eq {B : ℕ} (hB : 0 < B) :
    rawPartitionColours B = (List.range (Nat.log 2 B + 1)).map greedyColours := by
  unfold rawPartitionColours
  apply List.map_congr_left
  intro q hq
  have hq' : q ≤ Nat.log 2 B := Nat.lt_succ_iff.mp (List.mem_range.mp hq)
  rw [Nat.min_eq_right ((Nat.pow_le_pow_right (by decide : 0 < 2) hq').trans
    (Nat.pow_log_le_self 2 hB.ne')), boundedGreedyColours_eq]

theorem rawPartitionColours_polyTime :
    ComputableInPolyTime rawPartitionColours encUnary (encList (encList encUnary)) := by
  let hB := ComputableInPolyTime.fst encUnary encUnary
  let hQ := ComputableInPolyTime.snd encUnary encUnary
  have hTop : ComputableInPolyTime (fun B => Nat.log 2 B + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_succ.comp ComputableInPolyTime.unary_log_two
  have hTableBound : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 (2 ^ p.2))
      PartitionPairEncoding encUnary :=
    ComputableInPolyTime.binary_min_unary'
      hB (ComputableInPolyTime.binary_two_pow.comp hQ)
  have hWords : ComputableInPolyTime (fun B => List.range (Nat.log 2 B + 1))
      encUnary (encList encUnary) := ComputableInPolyTime.range.comp hTop
  have hStepRaw := boundedGreedyColours_polyTime.comp (hQ.prod hTableBound)
  have hStep : ComputableInPolyTime (fun p : ℕ × ℕ => boundedGreedyColours p.2 (min p.1 (2 ^ p.2)))
      PartitionPairEncoding (encList encUnary) :=
    hStepRaw
  exact ComputableInPolyTime.mapWithInput
    (f := fun B q => boundedGreedyColours q (min B (2 ^ q))) hWords hStep

def rawPartitionKey (s : ℕ) (colours : List (List ℕ)) (c : PartitionCell) : PartitionKey :=
  ((c.1 ^^^ c.2, c.1 &&& c.2),
    (colours.getD (wordDistance s c.1 c.2) []).getD (rawOrientation s c) 0)

abbrev PartitionKeyInputEncoding :=
  encProd (encProd encUnary ColoursEncoding) PartitionCellEncoding

theorem rawPartitionKey_eq {B : ℕ} (s : ℕ) (colours : List (List ℕ)) (c : GridCell B) :
    rawPartitionKey s colours (c.1.val, c.2.val) = colouredClass s colours c := by
  unfold rawPartitionKey colouredClass partitionClass gridDistance
  rw [rawOrientation_eq]

theorem rawPartitionKey_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × PartitionCell =>
      rawPartitionKey p.1.1 p.1.2 p.2) PartitionKeyInputEncoding (encProd PartitionCellEncoding encUnary) := by
  let hMeta := ComputableInPolyTime.fst (encProd encUnary ColoursEncoding) PartitionCellEncoding
  let hCell := ComputableInPolyTime.snd (encProd encUnary ColoursEncoding) PartitionCellEncoding
  have hPack := hMeta.fst'.prod hCell
  have hTable := ComputableInPolyTime.listGetDWithInput hMeta.snd'
    (wordDistance_polyTime.comp hPack) []
  have hColour := ComputableInPolyTime.listGetD_binary (encA := encUnary) 0 hTable (rawOrientation_polyTime.comp hPack)
  exact ((ComputableInPolyTime.binary_xor' hCell.fst' hCell.snd').prod
    (ComputableInPolyTime.binary_and' hCell.fst' hCell.snd')).prod hColour

private theorem eraseDups_polyTime (A : Type) [DecidableEq A] (enc : A ↪ List Bool) :
    ComputableInPolyTime (fun l : List A => l.eraseDups) (encList enc) (encList enc) := by
  let hList := ComputableInPolyTime.fst (encList enc) (encProd enc encUnary)
  let hItem := ComputableInPolyTime.snd (encList enc) (encProd enc encUnary)
  have hIdx := ComputableInPolyTime.idxOfWithInput hList hItem.fst'
  have hTest : ComputableInPolyTime (fun p : List A × (A × ℕ) => p.1.idxOf p.2.1 == p.2.2)
      (encProd (encList enc) (encProd enc encUnary)) encBool :=
    (ComputableInPolyTime.decide_eq' hIdx hItem.snd').of_enc_eq fun p => congrArg encBool (Bool.beq_eq_decide_eq (p.1.idxOf p.2.1) p.2.2)
  exact ((ComputableInPolyTime.map (ComputableInPolyTime.fst enc encUnary)).comp
    (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.zipIdx enc) hTest)).of_enc_eq fun l =>
      congrArg (encList enc) (List.eraseDups_eq_map_fst_filter_zipIdx l)

def partitionPieces (cap : ℕ) (cells members : List PartitionCell) : List (List PartitionCell) :=
  (List.range (members.length ⌈/⌉ cap)).map fun j =>
    let part := (members.drop (j * cap)).take cap
    cells.filter fun c => part.contains c

abbrev PartitionPiecesInputEncoding :=
  encProd encUnary (encProd PartitionGridEncoding PartitionGridEncoding)

theorem partitionPieces_polyTime :
    ComputableInPolyTime (fun p : ℕ × List PartitionCell × List PartitionCell =>
      partitionPieces p.1 p.2.1 p.2.2) PartitionPiecesInputEncoding (encList PartitionGridEncoding) := by
  let hCap := ComputableInPolyTime.fst encUnary (encProd PartitionGridEncoding PartitionGridEncoding)
  let hMembers := (ComputableInPolyTime.snd encUnary
    (encProd PartitionGridEncoding PartitionGridEncoding)).snd'
  have hLength := (ComputableInPolyTime.length_list PartitionCellEncoding).comp hMembers
  have hCount : ComputableInPolyTime (fun p : ℕ × List PartitionCell × List PartitionCell =>
      p.2.2.length ⌈/⌉ p.1) PartitionPiecesInputEncoding encUnary := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    exact ComputableInPolyTime.unary_div'
      ((ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.unary_add' hLength hCap).prod (ComputableInPolyTime.const 1)))) hCap
  let hInput := ComputableInPolyTime.fst PartitionPiecesInputEncoding encUnary
  let hIndex := ComputableInPolyTime.snd PartitionPiecesInputEncoding encUnary
  have hPart := ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.listDropWithInput hInput.snd'.snd'
      (ComputableInPolyTime.unary_mul' hIndex hInput.fst')) hInput.fst'
  let hAll := ComputableInPolyTime.fst (encProd PartitionPiecesInputEncoding encUnary) PartitionCellEncoding
  let hItem := ComputableInPolyTime.snd (encProd PartitionPiecesInputEncoding encUnary) PartitionCellEncoding
  have hFilter := ComputableInPolyTime.filterWithInput
    (test := fun p c => ((p.1.2.2.drop (p.2 * p.1.1)).take p.1.1).contains c)
    hInput.snd'.fst' (ComputableInPolyTime.contains (hPart.comp hAll) hItem)
  exact ComputableInPolyTime.mapWithInput
    (f := fun p j => p.2.1.filter fun c => ((p.2.2.drop (j * p.1)).take p.1).contains c)
    (ComputableInPolyTime.range.comp hCount) hFilter

def partitionProgram (p : ℕ × ℕ) : PartitionDescription :=
  let B := p.1
  let s := Nat.log 2 B
  let cells := rawGridOrder B
  let ordinary := cells.filter fun c => !rawOutsideBand s c
  let key := rawPartitionKey s (rawPartitionColours B)
  let keys := (ordinary.map key).eraseDups
  let cap := max 1 (min p.2 (B ^ 2))
  (cells.filter (rawOutsideBand s), keys.flatMap fun keyClass =>
    partitionPieces cap cells (ordinary.filter fun c => decide (key c = keyClass)))

theorem partitionProgram_polyTime :
    ComputableInPolyTime partitionProgram (encProd encUnary encUnary) partitionOutputEncoding := by
  let hB := ComputableInPolyTime.fst encUnary encUnary
  let hR := ComputableInPolyTime.snd encUnary encUnary
  have hSide := ComputableInPolyTime.unary_log_two.comp hB
  have hCells := rawGridOrder_polyTime.comp hB
  let hInput := ComputableInPolyTime.fst PartitionPairEncoding PartitionCellEncoding
  let hCell := ComputableInPolyTime.snd PartitionPairEncoding PartitionCellEncoding
  have hOutside : ComputableInPolyTime (fun p : (ℕ × ℕ) × PartitionCell =>
      rawOutsideBand (Nat.log 2 p.1.1) p.2) (encProd PartitionPairEncoding PartitionCellEncoding) encBool :=
    rawOutsideBand_polyTime.comp ((hSide.comp hInput).prod hCell)
  have hExceptional := ComputableInPolyTime.filterWithInput
    (test := fun (p : ℕ × ℕ) c => rawOutsideBand (Nat.log 2 p.1) c) hCells hOutside
  have hOrdinary := ComputableInPolyTime.filterWithInput
    (test := fun (p : ℕ × ℕ) c => !rawOutsideBand (Nat.log 2 p.1) c) hCells (ComputableInPolyTime.bool_not.comp hOutside)
  have hColours := rawPartitionColours_polyTime.comp hB
  have hKey : ComputableInPolyTime (fun p : (ℕ × ℕ) × PartitionCell =>
      rawPartitionKey (Nat.log 2 p.1.1) (rawPartitionColours p.1.1) p.2)
      (encProd PartitionPairEncoding PartitionCellEncoding) PartitionKeyEncoding :=
    rawPartitionKey_polyTime.comp (((hSide.prod hColours).comp hInput).prod hCell)
  have hKeys := (eraseDups_polyTime PartitionKey PartitionKeyEncoding).comp
    (ComputableInPolyTime.mapWithInput (f := fun (p : ℕ × ℕ) c => rawPartitionKey (Nat.log 2 p.1)
      (rawPartitionColours p.1) c) hOrdinary hKey)
  have hSq : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 ^ 2) PartitionPairEncoding encUnary := by
    simpa only [Function.comp_def, pow_two] using ComputableInPolyTime.unary_mul.comp (hB.prod hB)
  have hCap := ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 1).prod
    (ComputableInPolyTime.unary_min.comp (hR.prod hSq)))
  let hPar := ComputableInPolyTime.fst PartitionPairEncoding PartitionKeyEncoding
  let hClass := ComputableInPolyTime.snd PartitionPairEncoding PartitionKeyEncoding
  let hArg := ComputableInPolyTime.fst (encProd PartitionPairEncoding PartitionKeyEncoding)
    PartitionCellEncoding
  let hIndex := ComputableInPolyTime.snd (encProd PartitionPairEncoding PartitionKeyEncoding)
    PartitionCellEncoding
  have hTest : ComputableInPolyTime (fun p : ((ℕ × ℕ) × PartitionKey) × PartitionCell =>
      decide (rawPartitionKey (Nat.log 2 p.1.1.1) (rawPartitionColours p.1.1.1) p.2 = p.1.2))
      (encProd (encProd PartitionPairEncoding PartitionKeyEncoding) PartitionCellEncoding) encBool :=
    ComputableInPolyTime.decide_eq' (hKey.comp (hArg.fst'.prod hIndex)) hArg.snd'
  have hMembers := ComputableInPolyTime.filterWithInput
    (test := fun (p : (ℕ × ℕ) × PartitionKey) c => decide (rawPartitionKey (Nat.log 2 p.1.1)
      (rawPartitionColours p.1.1) c = p.2))
    (hOrdinary.comp hPar) hTest
  have hPieces := partitionPieces_polyTime.comp
    ((hCap.comp hPar).prod ((hCells.comp hPar).prod hMembers))
  exact hExceptional.prod (ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ℕ × ℕ) keyClass =>
      partitionPieces (max 1 (min p.2 (p.1 ^ 2))) (rawGridOrder p.1)
        ((rawGridOrder p.1).filter (fun c => !rawOutsideBand (Nat.log 2 p.1) c) |>.filter
          fun c => decide (rawPartitionKey (Nat.log 2 p.1) (rawPartitionColours p.1) c = keyClass)))
    hKeys hPieces)

private theorem flatMap_congr_at {A U : Type} {l : List A} {f g : A → List U}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  have hm := congrArg List.flatten (List.map_congr_left h)
  simpa only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] using hm

private theorem cellCode_injective (B : ℕ) :
    Function.Injective (fun c : GridCell B => (c.1.val, c.2.val)) := by
  intro c d h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem partitionProgram_eq (B r : ℕ) :
    partitionProgram (B, r) = partitionDescription (partition B r) := by
  have hCode := cellCode_injective B
  let code : GridCell B → PartitionCell := fun c => (c.1.val, c.2.val)
  by_cases hB : B = 0
  · subst B
    simp [partitionProgram, partitionDescription, partition, rawGridOrder, gridCellOrder]
  have hB' : 0 < B := Nat.pos_of_ne_zero hB
  let s := Nat.log 2 B
  let cells := gridCellOrder B
  let ordinary := cells.filter fun c => !outsideBand s c
  let key := colouredClass (B := B) s ((List.range (s + 1)).map greedyColours)
  let cap := max 1 (min r (B ^ 2))
  let keys := (ordinary.map key).eraseDups
  have hCells : rawGridOrder B = cells.map code := rawGridOrder_eq B
  have hOrd : (rawGridOrder B).filter (fun c => !rawOutsideBand s c) = ordinary.map code := by
    rw [hCells, List.filter_map]
    rfl
  have hKey (c : GridCell B) :
      rawPartitionKey s (rawPartitionColours B) (code c) = key c := by
    rw [rawPartitionColours_eq hB']
    exact rawPartitionKey_eq s _ c
  have hKeys :
      (((rawGridOrder B).filter fun c => !rawOutsideBand s c).map
        (rawPartitionKey s (rawPartitionColours B))).eraseDups = keys := by
    rw [hOrd, List.map_map]
    exact congrArg List.eraseDups (List.map_congr_left fun c _ => hKey c)
  have hDescribe (l : List (GridCell B)) :
      (cells.map code).filter (fun c => (l.map code).contains c) =
        (cells.filter fun c => decide (c ∈ l.toFinset)).map code := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c _
    simp only [Function.comp_apply, List.contains_eq_mem, List.mem_toFinset]
    congr 1
    exact propext ⟨fun h => by
      obtain ⟨x, hx, he⟩ := List.mem_map.mp h
      exact hCode he ▸ hx, fun h => List.mem_map_of_mem h⟩
  change (rawGridOrder B |>.filter (rawOutsideBand s),
    (((rawGridOrder B).filter fun c => !rawOutsideBand s c).map
        (rawPartitionKey s (rawPartitionColours B))).eraseDups.flatMap fun keyClass =>
      partitionPieces cap (rawGridOrder B)
        (((rawGridOrder B).filter fun c => !rawOutsideBand s c).filter
          fun c => decide (rawPartitionKey s (rawPartitionColours B) c = keyClass))) = _
  rw [hKeys, hOrd, hCells]
  simp only [partitionDescription, partition]
  change _ = ((cells.filter (fun c => decide (c ∈ (cells.filter (outsideBand s)).toFinset))).map code,
    (keys.flatMap fun keyClass =>
      let members := ordinary.filter fun c => decide (key c = keyClass)
      (List.range (members.length ⌈/⌉ cap)).map fun j =>
        ((members.drop (j * cap)).take cap).toFinset).map fun l =>
          (cells.filter fun c => decide (c ∈ l)).map code)
  congr 1
  · rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c hc
    simp only [List.mem_toFinset, List.mem_filter, hc, true_and]
    rfl
  · rw [List.map_flatMap]
    apply flatMap_congr_at
    intro keyClass _
    have hPredicate :
        (fun c : PartitionCell => decide (rawPartitionKey s (rawPartitionColours B) c = keyClass)) ∘ code =
          (fun c => decide (key c = keyClass)) := by
      funext c
      simp only [Function.comp_apply, hKey]
    simp only [List.filter_map, hPredicate]
    unfold partitionPieces
    rw [List.map_map, List.length_map]
    apply List.map_congr_left
    intro j _
    simp only [← List.map_drop, ← List.map_take, Function.comp_apply, hDescribe]

theorem partition_polynomialTime : PartitionPolynomialTime :=
  partitionPolynomialTime_of_raw partitionProgram_polyTime partitionProgram_eq

end Obfuscation.Bilinear

end
