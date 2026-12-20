module

public import Obfuscation.Lib.Univ.NormalizationAgreement
import Mathlib.Data.List.Induction
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

def allocationPrefix (n : ℕ) (fanout : List ℕ) (i : ℕ) : LayoutData :=
  (fanout.zipIdx.take i).foldl (layoutStep n) (n, [])

private theorem layoutStep_le (n : ℕ) (state : LayoutData) (item : ℕ × ℕ) :
    state.1 ≤ (layoutStep n state item).1 := by
  unfold layoutStep
  dsimp only
  split <;> dsimp only <;> omega

private theorem layoutStep_length (n : ℕ) (state : LayoutData) (item : ℕ × ℕ) :
    (layoutStep n state item).2.length = state.2.length + 1 := by
  simp [layoutStep]

private theorem layoutStep_prefix (n : ℕ) (state : LayoutData) (item : ℕ × ℕ) :
    state.2 <+: (layoutStep n state item).2 := by
  simp only [layoutStep]
  exact ⟨[_], rfl⟩

private theorem layoutFold_prefix (n : ℕ) (items : List (ℕ × ℕ)) (state : LayoutData) :
    state.2 <+: (items.foldl (layoutStep n) state).2 := by
  induction items generalizing state with
  | nil => exact ⟨[], by simp⟩
  | cons item rest ih => exact (layoutStep_prefix n state item).trans (ih (layoutStep n state item))

private theorem allocationPrefix_succ {n : ℕ} {fanout : List ℕ} {i : ℕ} (hi : i < fanout.length) :
    allocationPrefix n fanout (i + 1) = layoutStep n (allocationPrefix n fanout i) (fanout[i], i) := by
  have hi' : i < fanout.zipIdx.length := by simpa
  rw [allocationPrefix, List.take_succ_eq_append_getElem hi', List.foldl_append]
  simp [List.getElem_zipIdx, allocationPrefix]

theorem allocationPrefix_length {n i : ℕ} {fanout : List ℕ} (hi : i ≤ fanout.length) :
    (allocationPrefix n fanout i).2.length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < fanout.length := by omega
    rw [allocationPrefix_succ hi', layoutStep_length, ih hi'.le]

theorem allocationPrefix_mono {n i j : ℕ} {fanout : List ℕ}
    (hij : i ≤ j) (hj : j ≤ fanout.length) :
    (allocationPrefix n fanout i).1 ≤ (allocationPrefix n fanout j).1 := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    rw [h]
  | succ j ih =>
    by_cases h : i ≤ j
    · have hj' : j < fanout.length := by omega
      exact (ih h hj'.le).trans (by rw [allocationPrefix_succ hj']; exact layoutStep_le _ _ _)
    · have : i = j + 1 := by omega
      subst i
      exact le_rfl

theorem allocationPrefix_ge {n i : ℕ} {fanout : List ℕ} (hi : i ≤ fanout.length) :
    n ≤ (allocationPrefix n fanout i).1 :=
  allocationPrefix_mono (Nat.zero_le i) hi

theorem allocationPrefix_full (n : ℕ) (fanout : List ℕ) :
    allocationPrefix n fanout fanout.length = allocateSitesList n fanout := by
  have hLen : fanout.zipIdx.length = fanout.length := List.length_zipIdx
  rw [allocationPrefix, ← hLen, List.take_length]
  rfl

/-- Root and copy interval for the numbered source. -/
def siteLayout {n : ℕ} (fanout : List ℕ) (i : ℕ) : SourceSiteData :=
  let next := (allocationPrefix n fanout i).1
  let copies := fanout.getD i 0 - 2
  if i < n then (i, next, copies) else (next, next + 1, copies)

theorem allocationPrefix_next {n : ℕ} {fanout : List ℕ} {i : ℕ} (hi : i < fanout.length) :
    (allocationPrefix n fanout (i + 1)).1 =
      (siteLayout (n := n) fanout i).2.1 + (siteLayout (n := n) fanout i).2.2 := by
  rw [allocationPrefix_succ hi]
  simp only [layoutStep, siteLayout, List.getD_eq_getElem _ _ hi]
  split <;> rfl

theorem allocateSitesList_read {n : ℕ} {fanout : List ℕ} {i : ℕ} (hi : i < fanout.length) :
    (allocateSitesList n fanout).2.getD i (0, 0, 0) = siteLayout (n := n) fanout i := by
  have hStep : (allocationPrefix n fanout (i + 1)).2 =
      (allocationPrefix n fanout i).2 ++ [siteLayout (n := n) fanout i] := by
    rw [allocationPrefix_succ hi]
    simp [layoutStep, siteLayout, List.getElem?_eq_getElem hi]
  have hPre : (allocationPrefix n fanout (i + 1)).2 <+: (allocateSitesList n fanout).2 := by
    have h := layoutFold_prefix n (fanout.zipIdx.drop (i + 1)) (allocationPrefix n fanout (i + 1))
    unfold allocationPrefix at h
    rw [← List.foldl_append, List.take_append_drop] at h
    exact h
  obtain ⟨tail, hTail⟩ := hPre
  rw [← hTail, hStep, List.append_assoc]
  have hLen := allocationPrefix_length (n := n) hi.le
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hLen, Nat.sub_self]
  rfl

theorem siteLayout_copyCount {n : ℕ} (fanout : List ℕ) (i : ℕ) :
    (siteLayout (n := n) fanout i).2.2 = fanout.getD i 0 - 2 := by
  unfold siteLayout
  split <;> rfl

theorem siteLayout_root_lt_copy {n : ℕ} {fanout : List ℕ} {i : ℕ} (hi : i < fanout.length) :
    (siteLayout (n := n) fanout i).1 < (siteLayout (n := n) fanout i).2.1 := by
  have hn := allocationPrefix_ge (n := n) hi.le
  unfold siteLayout
  split <;> dsimp only <;> omega

theorem siteLayout_copy_ge_input {n : ℕ} {fanout : List ℕ} {i : ℕ} (hi : i < fanout.length) :
    n ≤ (siteLayout (n := n) fanout i).2.1 := by
  have hn := allocationPrefix_ge (n := n) hi.le
  unfold siteLayout
  split <;> dsimp only <;> omega

/-- A site belongs to its source's root or to its consecutive interval of copies. -/
def SourceSiteData.Owns (s : SourceSiteData) (site : ℕ) : Prop :=
  site = s.1 ∨ s.2.1 ≤ site ∧ site < s.2.1 + s.2.2

theorem siteLayout_owned_lt {n : ℕ} {fanout : List ℕ} {i site : ℕ} (hi : i < fanout.length)
    (hSite : SourceSiteData.Owns (siteLayout (n := n) fanout i) site) :
    site < (allocationPrefix n fanout (i + 1)).1 := by
  rw [allocationPrefix_next hi]
  rcases hSite with h | h
  · rw [h]
    exact (siteLayout_root_lt_copy hi).trans_le (Nat.le_add_right _ _)
  · exact h.2

private theorem siteLayout_ownership {n : ℕ} {fanout : List ℕ} {i site : ℕ} (hi : i < fanout.length)
    (hSite : SourceSiteData.Owns (siteLayout (n := n) fanout i) site) :
    (site = i ∧ site < n) ∨
      (n ≤ site ∧ (allocationPrefix n fanout i).1 ≤ site ∧
        site < (allocationPrefix n fanout (i + 1)).1) := by
  have hEnd := siteLayout_owned_lt hi hSite
  have hn := allocationPrefix_ge (n := n) hi.le
  unfold SourceSiteData.Owns siteLayout at hSite
  split at hSite
  · dsimp only at hSite
    rcases hSite with h | ⟨h, _⟩
    · exact .inl ⟨h, h ▸ by assumption⟩
    · exact .inr ⟨by omega, h, hEnd⟩
  · dsimp only at hSite
    rcases hSite with h | ⟨h, _⟩
    · exact .inr ⟨by omega, by omega, hEnd⟩
    · exact .inr ⟨by change (allocationPrefix n fanout i).1 + 1 ≤ site at h; omega,
        by change (allocationPrefix n fanout i).1 + 1 ≤ site at h; omega, hEnd⟩

theorem siteLayout_owner_inj {n : ℕ} {fanout : List ℕ} {i j p : ℕ}
    (hi : i < fanout.length) (hj : j < fanout.length)
    (hI : SourceSiteData.Owns (siteLayout (n := n) fanout i) p)
    (hJ : SourceSiteData.Owns (siteLayout (n := n) fanout j) p) : i = j := by
  rcases siteLayout_ownership hi hI with hi' | hi' <;>
    rcases siteLayout_ownership hj hJ with hj' | hj'
  · omega
  · omega
  · omega
  · rcases lt_trichotomy i j with h | h | h
    · have hm := allocationPrefix_mono (n := n) (fanout := fanout) (show i + 1 ≤ j by omega) hj.le
      omega
    · exact h
    · have hm := allocationPrefix_mono (n := n) (fanout := fanout) (show j + 1 ≤ i by omega) hi.le
      omega

theorem siteLayout_owned_lt_gate {n : ℕ} {fanout : List ℕ} {i j site : ℕ}
    (hij : i < j) (hGate : n ≤ j) (hj : j < fanout.length)
    (hSite : SourceSiteData.Owns (siteLayout (n := n) fanout i) site) :
    site < (siteLayout (n := n) fanout j).1 := by
  have hLt := siteLayout_owned_lt (hij.trans hj) hSite
  have hMono := allocationPrefix_mono (n := n) (fanout := fanout) (Nat.succ_le_of_lt hij) hj.le
  unfold siteLayout
  rw [ite_eq_right (Nat.not_lt.mpr hGate)]
  exact hLt.trans_le hMono

end Obfuscation.Universal

end
