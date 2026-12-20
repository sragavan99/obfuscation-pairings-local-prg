module

public import Obfuscation.Defs.Bilinear.Layer
public import Obfuscation.Lib.Bilinear.RowGroupFacts
public import Obfuscation.Lib.Bilinear.PartitionProgram
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time composition rules (`mapWithInput`,
`filterWithInput`, `idxOfWithInput`, `length_list`, `unary_div'`, `unary_mod'`,
`listGetDWithInput`, `flatMapWithInput`, `range`, `ite`), and
Mathlib.Data.Finset.Sort (`Finset.pairwise_sort`, `Finset.mem_sort`, `Finset.length_sort`,
`Finset.sort_nodup`, `Finset.orderIsoOfFin_symm_apply`).

Checks public row grouping, group lookup and grid ordering for lem:layer (vi).
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev PublicRow := ℕ × ℕ
abbrev PublicHistory := ℕ × List PublicRow
abbrev PublicGroup := ℕ × ℕ × List ℕ
abbrev PublicGrid := (ℕ × ℕ) × PublicGroup

abbrev PublicRowEncoding := encProd encUnary encUnary
abbrev PublicHistoryEncoding := encProd encUnary (encList PublicRowEncoding)
abbrev PublicGroupEncoding := encProd encUnary (encProd encUnary (encList encUnary))
abbrev PublicGridEncoding := encProd PublicRowEncoding PublicGroupEncoding

def publicHistory {M m : ℕ} (sh : Shape M) (addr : Fin M → Fin m) (h : sh.History) : PublicHistory :=
  (sh.buckets h, (sh.rows h).sort.map fun i => (i.val, (addr i).val))

def rawRowClass (rows : List PublicRow) (address : ℕ) : List ℕ :=
  (rows.filter fun row => row.2 == address).map Prod.fst

theorem rawRowClass_polyTime :
    ComputableInPolyTime (fun p : List PublicRow × ℕ => rawRowClass p.1 p.2)
      (encProd (encList PublicRowEncoding) encUnary) (encList encUnary) := by
  let hIn := ComputableInPolyTime.fst (encProd (encList PublicRowEncoding) encUnary) PublicRowEncoding
  let hRow := ComputableInPolyTime.snd (encProd (encList PublicRowEncoding) encUnary) PublicRowEncoding
  have hTest : ComputableInPolyTime (fun p : (List PublicRow × ℕ) × PublicRow => p.2.2 == p.1.2)
      (encProd (encProd (encList PublicRowEncoding) encUnary) PublicRowEncoding) encBool :=
    (ComputableInPolyTime.decide_eq' hRow.snd' hIn.snd').of_enc_eq fun _ => by simp only [Bool.beq_eq_decide_eq]
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encUnary encUnary)).comp
    (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst _ _) hTest)

theorem sort_filter_eq {A : Type} [LinearOrder A] (s : Finset A) (p : A → Prop)
    [DecidablePred p] : (s.filter p).sort = s.sort.filter fun a => decide (p a) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort _ _).filter _)
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).mpr
  simp

theorem rawRowClass_eq {M m : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (h : sh.History) (a : Fin m) :
    rawRowClass (publicHistory sh addr h).2 a.val = (rowClass sh addr h a).sort.map Fin.val := by
  rw [rawRowClass, publicHistory, List.filter_map, List.map_map, rowClass, sort_filter_eq]
  have hP : (fun row : PublicRow => row.2 == a.val) ∘ (fun i : Fin M => (i.val, (addr i).val)) =
      (fun i => decide (addr i = a)) := by
    funext i
    simp only [Function.comp_apply, Bool.beq_eq_decide_eq, Fin.val_inj]
  rw [hP]
  rfl

theorem idxOf_map_injective {A U : Type} [BEq A] [LawfulBEq A] [BEq U] [LawfulBEq U]
    {f : A → U} (hf : Function.Injective f) (l : List A) (a : A) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hEq : (f b == f a) = (b == a) := Bool.eq_iff_iff.mpr
      (beq_iff_eq.trans (hf.eq_iff.trans beq_iff_eq.symm))
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih, hEq]

private theorem rawRowRank_eq {M m : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (h : sh.History) (i : sh.Row h) :
    (rawRowClass (publicHistory sh addr h).2 (addr i.val).val).idxOf i.val.val =
      (rowRank sh addr h i).val := by
  rw [rawRowClass_eq, rowRank, Finset.orderIsoOfFin_symm_apply]
  rw [idxOf_map_injective Fin.val_injective]

def rawRowGroupAt (B : ℕ) (rows : List PublicRow) (row : PublicRow) : Option (ℕ × ℕ) :=
  let cls := rawRowClass rows row.2
  let rank := cls.idxOf row.1
  if rank / B < cls.length / B then some (rank / B, rank % B) else none

theorem rawRowGroupAt_eq {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (h : sh.History) (i : sh.Row h) :
    rawRowGroupAt B (publicHistory sh addr h).2 (i.val.val, (addr i.val).val) =
      (rowGroupAt sh addr B h i).map fun g => (g.1.2.val, g.2.val) := by
  unfold rawRowGroupAt rowGroupAt
  dsimp only
  rw [rawRowRank_eq, rawRowClass_eq, List.length_map, Finset.length_sort]
  by_cases hB : 0 < B
  · rw [dite_eq_left hB]
    split <;> simp_all
  · have hZero : B = 0 := by omega
    subst B
    simp

theorem rawRowGroupAt_polyTime :
    ComputableInPolyTime (fun p : ℕ × List PublicRow × PublicRow => rawRowGroupAt p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList PublicRowEncoding) PublicRowEncoding))
      (Turing.MultiTapeTM.encOption (encProd encUnary encUnary)) := by
  let input := encProd encUnary (encProd (encList PublicRowEncoding) PublicRowEncoding)
  let hB := ComputableInPolyTime.fst encUnary (encProd (encList PublicRowEncoding) PublicRowEncoding)
  let hMeta := ComputableInPolyTime.snd encUnary (encProd (encList PublicRowEncoding) PublicRowEncoding)
  have hClass := rawRowClass_polyTime.comp (hMeta.fst'.prod hMeta.snd'.snd')
  have hRank := ComputableInPolyTime.idxOfWithInput hClass hMeta.snd'.fst'
  have hLength := (ComputableInPolyTime.length_list encUnary).comp hClass
  have hDiv := ComputableInPolyTime.unary_div' hRank hB
  have hCount := ComputableInPolyTime.unary_div' hLength hB
  have hOffset := ComputableInPolyTime.unary_mod' hRank hB
  have hOK := ComputableInPolyTime.unary_lt' hDiv hCount
  have hPair : ComputableInPolyTime (fun p : ℕ × List PublicRow × PublicRow =>
      some ((rawRowClass p.2.1 p.2.2.2).idxOf p.2.2.1 / p.1,
        (rawRowClass p.2.1 p.2.2.2).idxOf p.2.2.1 % p.1)) input
      (Turing.MultiTapeTM.encOption (encProd encUnary encUnary)) :=
    (ComputableInPolyTime.optionSome (encProd encUnary encUnary)).comp (hDiv.prod hOffset)
  exact (hOK.ite hPair (ComputableInPolyTime.const none)).of_enc_eq fun p => by
    simp only [rawRowGroupAt, Function.comp_apply, decide_eq_true_eq]

def rawGroupOrder (m B : ℕ) (rows : List PublicRow) : List PublicGroup :=
  (List.range m).flatMap fun addr =>
    let cls := rawRowClass rows addr
    (List.range (cls.length / B)).map fun n =>
      (addr, n, (List.range B).map fun x => cls.getD (n * B + x) 0)

def publicGroup {M m B : ℕ} {sh : Shape M} {addr : Fin M → Fin m} {h : sh.History}
    (g : RowGroup sh addr B h) : PublicGroup :=
  (g.address.val, g.2.val, (List.finRange B).map fun x => (g.row x).val.val)

theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem rawGroupOrder_eq {M m : ℕ} (B : ℕ) (sh : Shape M) (addr : Fin M → Fin m)
    (h : sh.History) :
    rawGroupOrder m B (publicHistory sh addr h).2 = (rowGroupOrder sh addr B h).map publicGroup := by
  unfold rawGroupOrder rowGroupOrder
  rw [range_eq_finRange m, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [rawRowClass_eq]
  dsimp only
  rw [List.length_map, Finset.length_sort, range_eq_finRange ((rowClass sh addr h a).card / B),
    List.map_map, List.map_map]
  apply List.map_congr_left
  intro n _
  change (_, _, (List.range B).map _) = (_, _, (List.finRange B).map _)
  rw [range_eq_finRange B, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  let g : RowGroup sh addr B h := ⟨a, n⟩
  have hx := (g.rank x).isLt
  have hl : n.val * B + x.val < ((rowClass sh addr h a).sort.map Fin.val).length := by
    rw [List.length_map, Finset.length_sort]
    exact hx
  rw [Function.comp_apply, List.getD_eq_getElem _ _ hl, List.getElem_map]
  rfl

private abbrev GroupOrderEncoding := encProd encUnary (encProd encUnary (encList PublicRowEncoding))

theorem rawGroupOrder_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × List PublicRow => rawGroupOrder p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary (encList PublicRowEncoding))) (encList PublicGroupEncoding) := by
  let hM := ComputableInPolyTime.fst encUnary (encProd encUnary (encList PublicRowEncoding))
  let hPar := ComputableInPolyTime.fst GroupOrderEncoding encUnary
  let hAddr := ComputableInPolyTime.snd GroupOrderEncoding encUnary
  have hClass := rawRowClass_polyTime.comp (hPar.snd'.snd'.prod hAddr)
  have hClassLen := (ComputableInPolyTime.length_list encUnary).comp hClass
  have hCount := ComputableInPolyTime.unary_div' hClassLen hPar.snd'.fst'
  have hGroups := ComputableInPolyTime.range.comp hCount
  let hGroup := ComputableInPolyTime.fst (encProd GroupOrderEncoding encUnary) encUnary
  let hNum := ComputableInPolyTime.snd (encProd GroupOrderEncoding encUnary) encUnary
  let hInput := ComputableInPolyTime.fst (encProd (encProd GroupOrderEncoding encUnary) encUnary) encUnary
  let hX := ComputableInPolyTime.snd (encProd (encProd GroupOrderEncoding encUnary) encUnary) encUnary
  have hIndex := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hInput.snd' hInput.fst'.fst'.snd'.fst') hX
  have hValue := ComputableInPolyTime.listGetDWithInput (hClass.comp hInput.fst') hIndex 0
  have hGroupRows := ComputableInPolyTime.mapWithInput
    (f := fun (p : ((ℕ × ℕ × List PublicRow) × ℕ) × ℕ) x =>
      (rawRowClass p.1.1.2.2 p.1.2).getD (p.2 * p.1.1.2.1 + x) 0)
    (ComputableInPolyTime.range.comp hGroup.fst'.snd'.fst') hValue
  have hRecord := hGroup.snd'.prod (hNum.prod hGroupRows)
  have hOrder := ComputableInPolyTime.mapWithInput
    (f := fun (p : (ℕ × ℕ × List PublicRow) × ℕ) n =>
      (p.2, n, (List.range p.1.2.1).map fun x =>
        (rawRowClass p.1.2.2 p.2).getD (n * p.1.2.1 + x) 0))
    hGroups hRecord
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : ℕ × ℕ × List PublicRow) a => (List.range ((rawRowClass p.2.2 a).length / p.2.1)).map
      fun n => (a, n, (List.range p.2.1).map fun x => (rawRowClass p.2.2 a).getD (n * p.2.1 + x) 0))
    (ComputableInPolyTime.range.comp hM) hOrder

end Obfuscation.Bilinear

end
