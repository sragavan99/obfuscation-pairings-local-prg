module

public import Obfuscation.Statements.lem_cross_descent
public import Obfuscation.Lib.Bilinear.CrossCellFacts
public import Obfuscation.Lib.Bilinear.CrossListFacts

/-!
Outside Lean: Mathlib.Logic.Equiv.Defs (`Equiv.injective`).

Checks that the named cross map is a bijection onto the nonpadding cells.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

variable {k M m B B' r d : ℕ}

private theorem cross_position {sh : Shape M} {addr : Fin M → Fin m} {P : Partition B}
    {g : Grid sh addr B} {c c' : GridCell B} {i : ℕ}
    {t : ((crossRawShape sh addr P B').reduce).Cell B'}
    (hi : (P.crossList (c'.1, c.2)).idxOf? c'.2 = some i)
    (ht : crossCellUsing sh addr P B' g c c' = some t) :
    let b := crossRawBucket ((crossRawShape sh addr P B').liftBucket t.bucket)
    b.2.2.2.val * B' + t.column.val = i := by
  obtain ⟨_, _, _, hz, hy, _⟩ := crossCellUsing_coords hi ht
  dsimp only
  rw [hz, hy, Nat.mul_comm, Nat.div_add_mod]

private theorem cross_map_injective {sh : Shape M} {addr : Fin M → Fin m}
    (hB : B = 2 ^ d) {t : ((crossRawShape sh addr (partition B r) B').reduce).Cell B'}
    {g g' : Grid sh addr B} {c e c' e' : GridCell B}
    (hc : (c, e) ∈ (partition B r).crossTerms) (hc' : (c', e') ∈ (partition B r).crossTerms)
    (ht : crossCellUsing sh addr (partition B r) B' g c e = some t)
    (ht' : crossCellUsing sh addr (partition B r) B' g' c' e' = some t) :
    (g, c, e) = (g', c', e') := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
    (List.isSome_idxOf?.mpr (column_mem_crossList_of_crossTerm hB hc))
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp
    (List.isSome_idxOf?.mpr (column_mem_crossList_of_crossTerm hB hc'))
  obtain ⟨hh, hb, hy, _, _, hr⟩ := crossCellUsing_coords hi ht
  obtain ⟨hh', hb', hy', _, _, hr'⟩ := crossCellUsing_coords hi' ht'
  have hhist : g.bucket.1 = g'.bucket.1 := congrArg Prod.fst (hh.symm.trans hh')
  have hx : e.1 = e'.1 := congrArg Prod.snd (hh.symm.trans hh')
  have hcol := hy.symm.trans hy'
  have hbucket : g.bucket = g'.bucket :=
    Sigma.ext hhist ((Fin.heq_ext_iff (congrArg sh.buckets hhist)).mpr (hb.symm.trans hb'))
  have hgroups : g = g' := by
    rcases g with ⟨b, gr⟩
    rcases g' with ⟨b', gr'⟩
    change b = b' at hbucket
    change t.row.val = (gr.row e.1).val at hr
    change t.row.val = (gr'.row e'.1).val at hr'
    subst b'
    rw [← hx] at hr'
    exact Sigma.ext rfl (heq_of_eq (rowGroup_row_injective e.1 (hr.symm.trans hr')))
  have hpos := (cross_position hi ht).symm.trans (cross_position hi' ht')
  subst i'
  have hie : e.2 = e'.2 := by
    rw [← hx, ← hcol] at hi'
    exact ((List.idxOf?_eq_some_iff.mp hi).2.1).symm.trans (List.idxOf?_eq_some_iff.mp hi').2.1
  exact Prod.ext hgroups (partition_crossTerms_inj hc hc' (Prod.ext hx hie) hcol)

private theorem cross_map_surjective {sh : Shape M} {addr : Fin M → Fin m}
    (hB : B = 2 ^ d) (hB' : 0 < B')
    (t : ((crossRawShape sh addr (partition B r) B').reduce).Cell B')
    (ht : ¬isCrossPadding sh addr (partition B r) B' t) :
    ∃ g c e, (c, e) ∈ (partition B r).crossTerms ∧
      crossCellUsing sh addr (partition B r) B' g c e = some t := by
  let P := partition B r
  let raw := crossRawShape sh addr P B'
  let b := crossRawBucket (raw.liftBucket t.bucket)
  let pos := b.2.2.2.val * B' + t.column.val
  let L := P.crossList (b.1.2, b.2.2.1)
  have hpos : pos < L.length := Nat.lt_of_not_ge ht
  let y := L[pos]
  obtain ⟨c, hc, hterm⟩ := exists_crossTerm_of_mem_crossList (r := r)
    (c := (b.1.2, b.2.2.1)) (y := y) (List.getElem_mem (l := L) hpos)
  have hc' : c.2 = b.2.2.1 := hc
  have hL : P.crossList (b.1.2, c.2) = L := by rw [hc']
  have hi : (P.crossList (b.1.2, c.2)).idxOf? y = some pos := by
    rw [hL]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr
      (show y ∈ L from List.getElem_mem hpos))
    obtain ⟨hiLen, hiGet, _⟩ := List.idxOf?_eq_some_iff.mp hi
    have he := (P.crossList_nodup (b.1.2, b.2.2.1)).getElem_inj.mp (show L[i] = L[pos] from hiGet)
    exact he ▸ hi
  have hrow : t.row.val ∈ splitRows sh addr B b.1 := t.row.property
  rw [splitRows_eq_image] at hrow
  obtain ⟨gr, _, hr⟩ := Finset.mem_image.mp hrow
  let g : Grid sh addr B := ⟨⟨b.1.1, b.2.1⟩, gr⟩
  obtain ⟨t', ht'⟩ := crossCellUsing_total hB' g c (b.1.2, y)
    (column_mem_crossList_of_crossTerm hB hterm)
  let b' := crossRawBucket (raw.liftBucket t'.bucket)
  obtain ⟨eh, eb, ec, ez, ey, er⟩ := crossCellUsing_coords hi ht'
  have eh' : b'.1 = b.1 := eh
  have hez : pos / B' = b.2.2.2.val := by
    unfold pos
    rw [Nat.mul_comm, Nat.mul_add_div hB', Nat.div_eq_of_lt t.column.isLt, Nat.add_zero]
  have hey : pos % B' = t.column.val := Nat.mul_add_mod_of_lt t.column.isLt
  have descriptor_eq
      (p p' : sh.History × Fin B)
      (j : Fin (sh.buckets p.1) × (Σ z : Fin B, Fin (P.segmentCount (p.2, z) B')))
      (j' : Fin (sh.buckets p'.1) × (Σ z : Fin B, Fin (P.segmentCount (p'.2, z) B')))
      (hp : p' = p) (hj : j'.1.val = j.1.val)
      (hc : j'.2.1 = j.2.1) (hz : j'.2.2.val = j.2.2.val) :
      (⟨p', j'⟩ : Σ p : sh.History × Fin B,
        Fin (sh.buckets p.1) × (Σ z : Fin B, Fin (P.segmentCount (p.2, z) B'))) = ⟨p, j⟩ := by
    subst p'
    apply congrArg (Sigma.mk p)
    apply Prod.ext (Fin.ext hj)
    exact Sigma.ext hc
      ((Fin.heq_ext_iff (congrArg (fun z => P.segmentCount (p.2, z) B') hc)).mpr hz)
  have ebb : b' = b := descriptor_eq b.1 b'.1 b.2 b'.2 eh' eb (ec.trans hc')
    (ez.trans hez)
  have heq := crossRawBucket_injective sh addr P B' ebb
  have ehist : raw.liveHistory t'.bucket.1 = raw.liveHistory t.bucket.1 := congrArg Sigma.fst heq
  have et : t' = t := Shape.cell_eq_of_coordinates
    (congrArg Fin.val (raw.liveHistory.injective ehist))
    (congrArg (fun b : raw.Bucket => b.2.val) heq) (er.trans hr) (ey.trans hey)
  exact ⟨g, c, (b.1.2, y), hterm, et ▸ ht'⟩

theorem crossMap_actual (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (S : State M m ν.round (s.B M ν.round)) : CrossMap s ν a S := by
  have hB : s.B M ν.round = 2 ^ ⌊s.beta ν.round * Real.logb 2 M⌋₊ := rfl
  constructor
  · intro g c c' hc
    exact crossCellUsing_of_mem_list ν a S (roundPartition s ν) (s.B_pos M ν.next) g c c'
      (column_mem_crossList_of_crossTerm hB hc)
  · intro t ht
    obtain ⟨g, c, c', hc, himage⟩ := cross_map_surjective hB (s.B_pos M ν.next) t ht
    refine ⟨(g, c, c'), ⟨hc, himage⟩, ?_⟩
    rintro ⟨g', e, e'⟩ ⟨he, h'e⟩
    exact cross_map_injective hB he hc h'e himage

end Obfuscation.Bilinear

end
