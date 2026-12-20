module

public import Obfuscation.Lib.Bilinear.RoundPublicSegments
public import Obfuscation.Lib.Bilinear.RoundPublicPositions
public import Obfuscation.Lib.Bilinear.StateReduction
public import Obfuscation.Lib.FE1.SelectorOrderLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time `mapWithInput`, list lookup,
list head and tail operations; Mathlib's finite set and sum laws.
Checks the raw address-labelled histories and their use in the
cross and weighted child shapes of the terminal forest.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalRawShape := List (List ℕ)
abbrev TerminalRawShapeEncoding := encList (encList encUnary)
abbrev TerminalRawHistoryInput := List ℕ × TerminalRawShape
abbrev TerminalRawHistoryInputEncoding := encProd (encList encUnary) TerminalRawShapeEncoding

def terminalAddressList {M m : ℕ} (addr : Fin M → Fin m) : List ℕ :=
  List.ofFn fun row => (addr row).val

/-- Keep each history's bucket count and add the current addresses to its sorted rows. -/
def terminalRawHistories (addresses : List ℕ) (shape : TerminalRawShape) : List PublicHistory :=
  shape.map fun h => (h.headD 0, h.tail.map fun r => (r, addresses.getD r 0))

theorem terminalRawHistories_eq {M m : ℕ} (shape : Shape M) (addr : Fin M → Fin m) :
    terminalRawHistories (terminalAddressList addr) shape.code = publicHistories shape addr := by
  unfold terminalRawHistories Shape.code publicHistories
  rw [List.map_map]
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_apply, List.headD_cons, List.tail_cons, List.map_map, publicHistory]
  congr 1
  apply List.map_congr_left
  intro r _
  have hr : r.val < (terminalAddressList addr).length := by simp [terminalAddressList]
  change (r.val, (terminalAddressList addr).getD r.val 0) = (r.val, (addr r).val)
  rw [List.getD_eq_getElem _ _ hr]
  simp only [terminalAddressList, List.getElem_ofFn]

theorem terminalRawHistories_polyTime :
    ComputableInPolyTime (fun p : TerminalRawHistoryInput => terminalRawHistories p.1 p.2)
      TerminalRawHistoryInputEncoding (encList PublicHistoryEncoding) := by
  let hShape := ComputableInPolyTime.snd (encList encUnary) TerminalRawShapeEncoding
  let hHistory := ComputableInPolyTime.snd TerminalRawHistoryInputEncoding (encList encUnary)
  let hEnv := ComputableInPolyTime.fst (encProd TerminalRawHistoryInputEncoding (encList encUnary)) encUnary
  let hRow := ComputableInPolyTime.snd (encProd TerminalRawHistoryInputEncoding (encList encUnary)) encUnary
  have hAddress := ComputableInPolyTime.listGetDWithInput hEnv.fst'.fst' hRow 0
  have hRows := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalRawHistoryInput × List ℕ) row => (row, p.1.1.getD row 0))
    ((ComputableInPolyTime.listTail encUnary).comp hHistory) (hRow.prod hAddress)
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalRawHistoryInput) h => (h.headD 0, h.tail.map fun r => (r, p.1.getD r 0)))
    hShape ((ComputableInPolyTime.listHeadDWithInput hHistory (ComputableInPolyTime.const 0)).prod hRows)

def terminalRawChildShape (B : ℕ) (counts : List ℕ) (histories : List PublicHistory) : TerminalRawShape :=
  rawShapeCode (rawReducedHistories B counts histories)

theorem terminalRawChildShape_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List PublicHistory => terminalRawChildShape p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encUnary) (encList PublicHistoryEncoding)))
      TerminalRawShapeEncoding :=
  rawShapeCode_polyTime.comp rawReducedHistories_polyTime

theorem terminalRawChildShape_cross {M m B B' : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) :
    terminalRawChildShape B (rawCrossBucketCounts B B' (partitionDescription P))
      (publicHistories sh addr) = (crossRawShape sh addr P B').reduce.code :=
  rawShapeCode_eq sh addr _ _ (rawCrossBucketCounts_eq B' P)

theorem terminalRawChildShape_weighted {M m B B' : ℕ} (sh : Shape M) (addr : Fin M → Fin m) :
    terminalRawChildShape B (List.replicate B (B / B')) (publicHistories sh addr) =
      (weightedRawShape sh addr B B').reduce.code := by
  apply rawShapeCode_eq sh addr _ (fun _ => B / B')
  intro x
  have hx : x.val < (List.replicate B (B / B')).length := by simp
  simp only [List.getD_eq_getElem _ _ hx, List.getElem_replicate]

theorem terminalRawGridCount_eq {k M m : ℕ} (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (sh : Shape M) :
    (rawPublicGrids (rawGroupedHistories m (s.B M ν.round) (publicHistories sh (a ν.round)))).length =
      gridCount s ν a sh := by
  rw [rawPublicGrids_eq, List.length_map]
  exact selectorNodeGridOrder_length s ν a sh

theorem terminalShapeCode_ne_nil_iff_cells {M B : ℕ} (sh : Shape M)
    (reduced : sh.Reduced) (positive : 0 < B) : sh.code ≠ [] ↔ 0 < sh.cellCount B := by
  have hlen : sh.code.length = sh.historyCount := by simp [Shape.code]
  rw [← List.length_pos_iff, hlen, Shape.cellCount, Shape.rowBucketCount, Nat.mul_pos_iff_of_pos_left positive]
  constructor
  · intro h
    let i : sh.History := ⟨0, h⟩
    apply (Nat.mul_pos (reduced i).1 (reduced i).2).trans_le
    exact Finset.single_le_sum (f := fun j : sh.History => (sh.rows j).card * sh.buckets j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro h
    by_contra! hz
    have hSub : IsEmpty sh.History := ⟨fun i => (Nat.not_lt_of_ge hz (Nat.zero_le _ |>.trans_lt i.isLt)).elim⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.lt_irrefl] at h

end Obfuscation.FE1

end
