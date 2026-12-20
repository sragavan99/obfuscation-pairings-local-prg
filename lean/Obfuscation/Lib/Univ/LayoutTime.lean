module

public import Obfuscation.Lib.Univ.ProgramCode
public import Obfuscation.Lib.Univ.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def codeUses (code : CircuitCode) : List ℕ := code.1.flatMap Prod.snd ++ code.2

theorem codeUses_polyTime :
    ComputableInPolyTime codeUses encUnaryProgramCode (encList encUnary) :=
  listAppend' (flatMapWith ((snd circuitGateEncoding (encList encUnary)).comp
    (snd encBool encAssemblyGate)) (const false)
    (fst (encList encAssemblyGate) (encList encUnary)))
    (snd (encList encAssemblyGate) (encList encUnary))

def countUses (uses : List ℕ) (source : ℕ) : ℕ := uses.count source

theorem countUses_polyTime : ComputableInPolyTime (fun p : List ℕ × ℕ => countUses p.1 p.2)
    (encProd (encList encUnary) encUnary) encUnary := by
  let hFilter := filterWith (unary_beq (snd encUnary encUnary) (fst encUnary encUnary))
    (snd (encList encUnary) encUnary) (fst (encList encUnary) encUnary)
  simpa only [countUses, List.count, List.countP_eq_length_filter, Function.comp_def] using
    (length_list encUnary).comp hFilter

def sourceFanoutList (sourceCount : ℕ) (code : CircuitCode) : List ℕ :=
  (List.range sourceCount).map (countUses (codeUses code))

theorem sourceFanoutList_polyTime : ComputableInPolyTime (fun p : ℕ × CircuitCode =>
    sourceFanoutList p.1 p.2) (encProd encUnary encUnaryProgramCode) (encList encUnary) :=
  mapWith countUses_polyTime (codeUses_polyTime.comp (snd encUnary encUnaryProgramCode))
    (range.comp (fst encUnary encUnaryProgramCode))

private theorem countFold_size (uses : List ℕ) (counts : Array ℕ) :
    (uses.foldl (fun counts source => counts.modify source (· + 1)) counts).size = counts.size := by
  induction uses generalizing counts with
  | nil => rfl
  | cons src rest ih => rw [List.foldl_cons, ih, Array.size_modify]

private theorem countFold_get (uses : List ℕ) (counts : Array ℕ) (i : ℕ) (hi : i < counts.size) :
    (uses.foldl (fun counts source => counts.modify source (· + 1)) counts)[i]'(by
      rw [countFold_size]; exact hi) = counts[i] + uses.count i := by
  induction uses generalizing counts with
  | nil => simp
  | cons src rest ih =>
    simp only [List.foldl_cons]
    rw [ih (counts.modify src (· + 1)) (by simpa)]
    rw [Array.getElem_modify]
    by_cases he : src = i
    · subst src
      rw [List.count_cons_self]
      simp
      omega
    · simp [List.count_cons_of_ne he, he]

theorem sourceFanoutList_eq (sourceCount : ℕ) (code : CircuitCode) :
    sourceFanoutList sourceCount code = (sourceFanout sourceCount code.1 code.2).toList := by
  have hFold : sourceFanout sourceCount code.1 code.2 =
      (codeUses code).foldl (fun counts source => counts.modify source (· + 1))
        (Array.replicate sourceCount 0) := by
    simp [sourceFanout, codeUses, List.foldl_append, List.foldl_flatMap]
  apply List.ext_getElem
  · simp [sourceFanoutList, hFold, countFold_size]
  · intro i hi _
    have hSrc : i < sourceCount := by simpa [sourceFanoutList] using hi
    have hGet := countFold_get (codeUses code) (Array.replicate sourceCount 0) i
      (by simpa using hSrc)
    simpa only [sourceFanoutList, List.getElem_map, List.getElem_range, Array.getElem_toList,
      hFold, Array.getElem_replicate, zero_add, countUses] using hGet.symm

abbrev SourceSiteData := ℕ × ℕ × ℕ

abbrev encSourceSiteData : SourceSiteData ↪ List Bool := encProd encUnary (encProd encUnary encUnary)

def SourceSites.asData (sites : SourceSites) : SourceSiteData :=
  (sites.root, sites.firstCopy, sites.copyCount)

abbrev LayoutData := ℕ × List SourceSiteData

abbrev encLayoutData : LayoutData ↪ List Bool := encProd encUnary (encList encSourceSiteData)

def layoutStep (n : ℕ) (state : LayoutData) (item : ℕ × ℕ) : LayoutData :=
  let (count, source) := item
  let next := state.1
  let copies := count - 2
  let site : SourceSiteData := if source < n then (source, next, copies)
    else (next, next + 1, copies)
  (site.2.1 + copies, state.2 ++ [site])

def allocateSitesList (n : ℕ) (fanout : List ℕ) : LayoutData :=
  fanout.zipIdx.foldl (layoutStep n) (n, [])

private theorem layoutStep_polyTime :
    ComputableInPolyTime (fun p : (ℕ × LayoutData) × (ℕ × ℕ) => layoutStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encLayoutData) (encProd encUnary encUnary)) encLayoutData := by
  let hHead := fst (encProd encUnary encLayoutData) (encProd encUnary encUnary)
  let hItem := snd (encProd encUnary encLayoutData) (encProd encUnary encUnary)
  let hn := hHead.fst'
  let hNext := hHead.snd'.fst'
  let hCopies := unary_sub' hItem.fst' (const 2)
  let hSource := hItem.snd'
  let hSite := ite_decide (unary_lt' hSource hn) (hSource.prod (hNext.prod hCopies))
    (hNext.prod ((unary_add' hNext (const 1)).prod hCopies))
  exact (unary_add' hSite.snd'.fst' hCopies).prod
    (listAppend' hHead.snd'.snd' (cons' hSite (const [])))

private theorem unary_mem_length_le {list : List ℕ} {x : ℕ} (h : x ∈ list) :
    x ≤ (encList encUnary list).length := by
  induction list with
  | nil => contradiction
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit, encUnary_apply,
      List.length_replicate]
    rcases List.mem_cons.mp h with rfl | hy
    · omega
    · have ha := ih hy
      omega

theorem allocateSitesList_polyTime : ComputableInPolyTime (fun p : ℕ × List ℕ =>
    allocateSitesList p.1 p.2) (encProd encUnary (encList encUnary)) encLayoutData := by
  let hn := fst encUnary (encList encUnary)
  let hfan := snd encUnary (encList encUnary)
  let hin := (zipIdx encUnary).comp hfan
  let hinit := hn.prod (const (encOut := encList encSourceSiteData) [])
  let hLen := (length_list encUnary).comp hfan
  let hMax := (encoding_length (encList encUnary)).comp hfan
  let maxNext := fun p : ℕ × List ℕ => p.1 + ((encList encUnary p.2).length + 1) * p.2.length
  have hNext : ComputableInPolyTime maxNext (encProd encUnary (encList encUnary)) encUnary :=
    unary_add' hn (unary_mul' (unary_add' hMax (const 1)) hLen)
  let hSize := unary_add' (unary_add' (unary_mul' (const 2) hNext) (const 1))
    (unary_mul' hLen (unary_add' (unary_mul' (const 10) hNext) (const 5)))
  refine (foldlWith_spec hn hin hinit layoutStep_polyTime
    (fun p consumed state => p.1 ≤ state.1 ∧
      state.1 ≤ p.1 + ((encList encUnary p.2).length + 1) * consumed.length ∧
      state.2.length = consumed.length ∧
      ∀ s ∈ state.2, s.1 ≤ state.1 ∧ s.2.1 ≤ state.1 ∧ s.2.2 ≤ state.1)
    (fun _ => by simp) ?_ hSize.polyBounded ?_).1
  · intro p consumed a v hPre h
    have hv : v ∈ p.2.zipIdx := hPre.subset (by simp)
    have hvSize := unary_mem_length_le (List.fst_mem_of_mem_zipIdx hv)
    have hLen := h.2.2.1
    have h0 := h.1
    have h1 := h.2.1
    unfold layoutStep
    dsimp only
    split
    · rename_i hSource
      dsimp only
      refine ⟨by omega, ?_, by simp [hLen], ?_⟩
      · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
        omega
      · intro s hs
        simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · obtain ⟨hr, hf, hc⟩ := h.2.2.2 s hs
          exact ⟨by omega, by omega, by omega⟩
        · exact ⟨by change v.2 ≤ _; omega, by change a.1 ≤ _; omega, by change v.1 - 2 ≤ _; omega⟩
    · dsimp only
      refine ⟨by omega, ?_, by simp [hLen], ?_⟩
      · simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
        omega
      · intro s hs
        simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · obtain ⟨hr, hf, hc⟩ := h.2.2.2 s hs
          exact ⟨by omega, by omega, by omega⟩
        · exact ⟨by change a.1 ≤ _; omega, by change a.1 + 1 ≤ _; omega,
            by change v.1 - 2 ≤ _; omega⟩
  · intro p consumed a hPre h
    have hPreLen : consumed.length ≤ p.2.length := by simpa using hPre.length_le
    have hBound : a.1 ≤ maxNext p :=
      h.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hPreLen) _)
    have hLst : a.2.length ≤ p.2.length := h.2.2.1 ▸ hPreLen
    have hElem (s : SourceSiteData) (hs : s ∈ a.2) :
        (encSourceSiteData s).length ≤ 5 * maxNext p + 2 := by
      have ⟨hr, hc, hf⟩ := h.2.2.2 s hs
      simp only [encSourceSiteData, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
      omega
    have hTail := length_encList_le_mul encSourceSiteData hLst hElem
    have hTailBound : (encList encSourceSiteData a.2).length ≤
        p.2.length * (10 * maxNext p + 5) := by
      simpa only [show 2 * (5 * maxNext p + 2) + 1 = 10 * maxNext p + 5 by omega] using hTail
    change (encLayoutData a).length ≤ 2 * maxNext p + 1 + p.2.length * (10 * maxNext p + 5)
    simp only [encLayoutData, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
    omega

theorem allocateSitesList_eq (n : ℕ) (fanout : Array ℕ) :
    allocateSitesList n fanout.toList =
      ((allocateSites n fanout).1, (allocateSites n fanout).2.toList.map SourceSites.asData) := by
  let arrStep : ℕ × Array SourceSites → Fin fanout.size → ℕ × Array SourceSites :=
    fun (next, positions) source =>
      let copies := fanout[source] - 2
      let site : SourceSites := if source.val < n then ⟨source.val, next, copies⟩
        else ⟨next, next + 1, copies⟩
      (site.firstCopy + copies, positions.push site)
  let key := fun i : Fin fanout.size => (fanout[i], i.val)
  have hKeys : fanout.toList.zipIdx = (List.finRange fanout.size).map key := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_zipIdx, key]
  have hFold (indices : List (Fin fanout.size)) (start : ℕ × Array SourceSites) :
      (indices.map key).foldl (layoutStep n) (start.1, start.2.toList.map SourceSites.asData) =
      ((indices.foldl arrStep start).1, (indices.foldl arrStep start).2.toList.map SourceSites.asData) := by
    induction indices generalizing start with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hs : layoutStep n (start.1, start.2.toList.map SourceSites.asData) (key i) =
          ((arrStep start i).1, (arrStep start i).2.toList.map SourceSites.asData) := by
        rcases start with ⟨next, positions⟩
        by_cases hi : i.val < n <;>
          simp [layoutStep, key, arrStep, hi, Array.toList_push, SourceSites.asData]
      rw [hs, ih]
  unfold allocateSitesList
  rw [hKeys]
  exact hFold (List.finRange fanout.size) (n, #[])

end Obfuscation.Universal

end
