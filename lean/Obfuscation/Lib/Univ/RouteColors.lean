module

public import Obfuscation.Lib.Univ.RouteRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev PermTable := List ℕ × List ℕ

abbrev encPermTable : PermTable ↪ List Bool := encProd (encList encUnary) (encList encUnary)

/-- Numbered permutation tables, in the same half-based port numbering as the pin. -/
def permTable {n : ℕ} (π : Equiv.Perm (Fin n)) : PermTable :=
  (List.ofFn fun i => (π i).val, List.ofFn fun i => (π.symm i).val)

def flipHalf (half port : ℕ) : ℕ :=
  if port < half then port + half else port - half

private theorem flipHalf_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => flipHalf p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  let hH := fst encUnary encUnary
  let hP := snd encUnary encUnary
  exact ite_decide (unary_lt' hP hH) (unary_add' hP hH) (unary_sub' hP hH)

theorem flipHalf_lt {half port : ℕ} (h : port < 2 * half) :
    flipHalf half port < 2 * half := by
  unfold flipHalf
  split <;> omega

/-- Walk two edges in the alternating pairing graph for the current node. -/
def pairWalk (half : ℕ) (tab : PermTable) (port : ℕ) : ℕ :=
  min (2 * half - 1)
    (tab.2.getD (flipHalf half (tab.1.getD (flipHalf half port) 0)) 0)

private theorem pairWalk_polyTime : ComputableInPolyTime
    (fun p : (ℕ × PermTable) × ℕ => pairWalk p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary encPermTable) encUnary) encUnary := by
  let hA := fst (encProd encUnary encPermTable) encUnary
  let hHalf := hA.fst'
  let hTab := hA.snd'
  let hP := snd (encProd encUnary encPermTable) encUnary
  let hFlip := flipHalf_polyTime.comp (hHalf.prod hP)
  let hImage := listGetDWithInput hTab.fst' hFlip 0
  let hFlip' := flipHalf_polyTime.comp (hHalf.prod hImage)
  let hInv := listGetDWithInput hTab.snd' hFlip' 0
  have hMax := unary_sub' (unary_mul' (const 2) hHalf) (const 1)
  have h := ite_decide (unary_lt' hMax hInv) hMax hInv
  exact h.of_enc_eq fun a => by
    simp only [pairWalk, Function.comp_def]
    split
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]

theorem pairWalk_permTable {half : ℕ} (π : Equiv.Perm (Fin (2 * half))) (port : Fin (2 * half)) :
    pairWalk half (permTable π) port.val =
      (π.symm ⟨flipHalf half (π ⟨flipHalf half port.val, flipHalf_lt port.isLt⟩).val,
        flipHalf_lt (π _).isLt⟩).val := by
  unfold pairWalk permTable
  dsimp only
  have hKey (p : Fin (2 * half)) : flipHalf half p.val < 2 * half := flipHalf_lt p.isLt
  have hGet (per : Equiv.Perm (Fin (2 * half))) (i : ℕ) (hi : i < 2 * half) :
      (List.ofFn fun j => (per j).val).getD i 0 = (per ⟨i, hi⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  rw [hGet π _ (hKey port), hGet π.symm _ (hKey (π _))]
  apply min_eq_right
  have h := (π.symm ⟨_, hKey (π ⟨_, hKey port⟩)⟩).isLt
  omega

def orbitStep (half : ℕ) (tab : PermTable) (state : ℕ × ℕ) : ℕ × ℕ :=
  let current := pairWalk half tab state.1
  (current, min current state.2)

/-- Track the smallest visited port, including the start, over one width's worth of walks. -/
def orbitMinimum (half : ℕ) (tab : PermTable) (port : ℕ) : ℕ :=
  let within := min port (2 * half - 1)
  ((List.range (2 * half - 1)).foldl (fun acc _ => orbitStep half tab acc)
    (within, within)).2

private theorem orbitStep_polyTime : ComputableInPolyTime
    (fun p : ((ℕ × PermTable) × (ℕ × ℕ)) × ℕ => orbitStep p.1.1.1 p.1.1.2 p.1.2)
    (encProd (encProd (encProd encUnary encPermTable) (encProd encUnary encUnary)) encUnary)
    (encProd encUnary encUnary) := by
  let hSt := (fst (encProd (encProd encUnary encPermTable) (encProd encUnary encUnary)) encUnary)
  let hNew := pairWalk_polyTime.comp (hSt.fst'.prod hSt.snd'.fst')
  let hOld := hSt.snd'.snd'
  have h := hNew.prod (ite_decide (unary_lt' hNew hOld) hNew hOld)
  exact h.of_enc_eq fun p => by
    simp only [orbitStep, Function.comp_def]
    split
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]

theorem orbitMinimum_polyTime : ComputableInPolyTime
    (fun p : (ℕ × PermTable) × ℕ => orbitMinimum p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary encPermTable) encUnary) encUnary := by
  let ePar := encProd encUnary encPermTable
  let hPar := fst ePar encUnary
  let hN := unary_sub' (unary_mul' (const 2) hPar.fst') (const 1)
  let hP := snd ePar encUnary
  have hInit := ite_decide (unary_lt' hP hN) hP hN
  have hInitEq : ComputableInPolyTime (fun p : (ℕ × PermTable) × ℕ =>
      min p.2 (2 * p.1.1 - 1)) (encProd ePar encUnary) encUnary :=
    hInit.of_enc_eq fun p => by
      split
      · rw [min_eq_left (by omega)]
      · rw [min_eq_right (by omega)]
  have hFold := foldlWith_inv (step := fun par s _ => orbitStep par.1 par.2 s) hPar (range.comp hN)
    (hInitEq.prod hInitEq) orbitStep_polyTime
    (fun p (s : ℕ × ℕ) => s.1 ≤ 2 * p.1.1 - 1 ∧ s.2 ≤ 2 * p.1.1 - 1)
    (by intro; exact ⟨min_le_right _ _, min_le_right _ _⟩)
    (by intro p s a _ hs; exact ⟨min_le_left _ _, (min_le_right _ _).trans hs.2⟩)
    (size := fun p => 6 * p.1.1 + 1)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (unary_add' (unary_mul' (const 6) hPar.fst') (const 1)).polyBounded_length)
    (by
      intro p s hs
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega)
  exact (snd encUnary encUnary).comp hFold

/-- Pinned orientation compares the minima of the two alternating walks. -/
def routeColor (half : ℕ) (tab : PermTable) (port : ℕ) : Bool :=
  orbitMinimum half tab port < orbitMinimum half tab (flipHalf half port)

theorem routeColor_polyTime : ComputableInPolyTime
    (fun p : (ℕ × PermTable) × ℕ => routeColor p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary encPermTable) encUnary) encBool := by
  let ePar := encProd encUnary encPermTable
  let hA := fst ePar encUnary
  let hP := snd ePar encUnary
  let hSecond := orbitMinimum_polyTime.comp (hA.prod (flipHalf_polyTime.comp (hA.fst'.prod hP)))
  exact unary_lt' orbitMinimum_polyTime hSecond

def pairedPort {half : ℕ} (port : Fin (2 * half)) : Fin (2 * half) :=
  ⟨flipHalf half port.val, flipHalf_lt port.isLt⟩

def pairedWalk {half : ℕ} (π : Equiv.Perm (Fin (2 * half))) (port : Fin (2 * half)) :
    Fin (2 * half) := π.symm (pairedPort (π (pairedPort port)))

private theorem orbitFold_spec {half : ℕ} (π : Equiv.Perm (Fin (2 * half)))
    (port : Fin (2 * half)) (steps : ℕ) :
    let acc := (List.range steps).foldl (fun a _ => orbitStep half (permTable π) a)
      (port.val, port.val)
    acc.1 = ((pairedWalk π)^[steps] port).val ∧
      (∀ j ≤ steps, acc.2 ≤ ((pairedWalk π)^[j] port).val) ∧
      (∃ j ≤ steps, acc.2 = ((pairedWalk π)^[j] port).val) := by
  induction steps with
  | zero =>
    refine ⟨rfl, ?_, ⟨0, le_rfl, rfl⟩⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    exact le_rfl
  | succ steps ih =>
    let a := (List.range steps).foldl (fun a _ => orbitStep half (permTable π) a)
      (port.val, port.val)
    let v := (pairedWalk π)^[steps + 1] port
    change a.1 = ((pairedWalk π)^[steps] port).val ∧
      (∀ j ≤ steps, a.2 ≤ ((pairedWalk π)^[j] port).val) ∧
      (∃ j ≤ steps, a.2 = ((pairedWalk π)^[j] port).val) at ih
    have hNew : pairWalk half (permTable π) a.1 = v.val := by
      rw [ih.1, pairWalk_permTable, show v = pairedWalk π ((pairedWalk π)^[steps] port) from
        Function.iterate_succ_apply' _ _ _]
      rfl
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (orbitStep half (permTable π) a).1 = v.val ∧ _ ∧ _
    rw [show orbitStep half (permTable π) a = (v.val, min v.val a.2) from by
      simp only [orbitStep, hNew]]
    refine ⟨rfl, ?_, ?_⟩
    · intro j hj
      by_cases h : j ≤ steps
      · exact (min_le_right _ _).trans (ih.2.1 j h)
      · have : j = steps + 1 := by omega
        subst j
        exact min_le_left _ _
    · by_cases h : v.val ≤ a.2
      · exact ⟨steps + 1, le_rfl, min_eq_left h⟩
      · obtain ⟨j, hj, he⟩ := ih.2.2
        exact ⟨j, by omega, (min_eq_right (by omega)).trans he⟩

def finiteOrbit {half : ℕ} (π : Equiv.Perm (Fin (2 * half))) (port : Fin (2 * half)) :
    Finset (Fin (2 * half)) :=
  Finset.univ.image fun steps : Fin (2 * half) => (pairedWalk π)^[steps.val] port

theorem finiteOrbit_nonempty {half : ℕ} (π : Equiv.Perm (Fin (2 * half))) (port : Fin (2 * half)) :
    (finiteOrbit π port).Nonempty :=
  ⟨port, Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_of_lt port.isLt⟩, Finset.mem_univ _, rfl⟩⟩

/-- The running minimum is exactly the finite-set minimum of the pinned orbit recipe. -/
theorem orbitMinimum_eq_finiteOrbit {half : ℕ} (π : Equiv.Perm (Fin (2 * half)))
    (port : Fin (2 * half)) :
    orbitMinimum half (permTable π) port.val =
      ((finiteOrbit π port).min' (finiteOrbit_nonempty π port)).val := by
  have hPort := port.isLt
  unfold orbitMinimum
  rw [min_eq_left (show port.val ≤ 2 * half - 1 by omega)]
  let acc := (List.range (2 * half - 1)).foldl (fun a _ => orbitStep half (permTable π) a)
    (port.val, port.val)
  obtain ⟨_, hMin, hMem⟩ := orbitFold_spec π port (2 * half - 1)
  change acc.2 = _
  apply Nat.le_antisymm
  · obtain ⟨step, _, hStep⟩ := Finset.mem_image.mp
      (Finset.min'_mem (finiteOrbit π port) (finiteOrbit_nonempty π port))
    rw [← hStep]
    exact hMin step.val (by have := step.isLt; omega)
  · obtain ⟨steps, hs, he⟩ := hMem
    rw [he]
    have hL : steps < 2 * half := by omega
    change (finiteOrbit π port).min' _ ≤ (pairedWalk π)^[steps] port
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(⟨steps, hL⟩ : Fin (2 * half)), Finset.mem_univ _, rfl⟩)

theorem routeColor_eq_finiteOrbit {half : ℕ} (π : Equiv.Perm (Fin (2 * half)))
    (port : Fin (2 * half)) :
    routeColor half (permTable π) port.val = decide
      ((finiteOrbit π port).min' (finiteOrbit_nonempty π port) <
        (finiteOrbit π (pairedPort port)).min' (finiteOrbit_nonempty π (pairedPort port))) := by
  have hSwap := orbitMinimum_eq_finiteOrbit π (pairedPort port)
  change orbitMinimum half (permTable π) (flipHalf half port.val) = _ at hSwap
  simp only [routeColor, orbitMinimum_eq_finiteOrbit π port, hSwap]
  rfl

end Obfuscation.Universal

end
