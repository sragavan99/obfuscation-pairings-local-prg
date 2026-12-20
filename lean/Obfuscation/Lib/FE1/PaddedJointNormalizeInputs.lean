module

public import Obfuscation.Defs.Routing.Normalize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Checks the polynomial-time input compaction pass of `Routing.normalize` by
following the frozen input-incidence and input-map folds on lists.
Outside Lean: cslib-frontier's `foldl_inv`, `foldlWith_spec`,
`length_encList_unary_le`, `listSetWithInput`, `listGetDWithInput`, and
Lean's `Array.toList_setIfInBounds`, `Array.toList_push`, and `List.mem_or_eq_of_mem_set`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev jointNormalizeFlagsEncoding : List Bool ↪ List Bool := encList encBool

def jointNormalizeFlags (n : ℕ) (reads : List ℕ) : List Bool :=
  reads.foldl (fun flags w => flags.set w true) (List.replicate n false)

theorem jointNormalizeFlags_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => jointNormalizeFlags p.1 p.2)
      (encProd encUnary (encList encUnary)) jointNormalizeFlagsEncoding := by
  let n := fst encUnary (encList encUnary)
  let reads := snd encUnary (encList encUnary)
  let init := replicate n (const (encOut := encBool) false)
  let step := listSetWithInput encBool (fst jointNormalizeFlagsEncoding encUnary) (snd jointNormalizeFlagsEncoding encUnary)
    (const true)
  let size := unary_mul' (const 3) n
  refine foldl_inv reads init step (fun p flags => flags.length = p.1)
    (fun p => List.length_replicate) (fun p flags w _ h => by rw [List.length_set, h]) size.polyBounded ?_
  intro p flags h
  have len := length_encList_le_mul (b := 1) encBool h.le (fun b (_ : b ∈ flags) => by simp [encBool_apply])
  simpa only [Nat.mul_comm 3] using len

theorem jointNormalizeFlags_eq (n : ℕ) (reads : List ℕ) :
    jointNormalizeFlags n reads =
      (reads.foldl (fun (flags : Array Bool) w => flags.setIfInBounds w true) (Array.replicate n false)).toList := by
  have fold (flags : Array Bool) : reads.foldl (fun acc w => acc.set w true) flags.toList =
      (reads.foldl (fun (acc : Array Bool) w => acc.setIfInBounds w true) flags).toList := by
    induction reads generalizing flags with
    | nil => rfl
    | cons w rest ih => simp only [List.foldl_cons, ← Array.toList_setIfInBounds, ih]
  exact fold (Array.replicate n false)

abbrev JointNormalizeInputState := List ℕ × List ℕ

abbrev jointNormalizeInputStateEncoding : JointNormalizeInputState ↪ List Bool :=
  encProd (encList encUnary) (encList encUnary)

def jointNormalizeInputStep (flags : List Bool) (p : JointNormalizeInputState) (i : ℕ) : JointNormalizeInputState :=
  if flags.getD i false then (p.1 ++ [i], p.2.set i p.1.length) else p

private theorem jointNormalizeInputStep_polyTime :
    ComputableInPolyTime (fun p : (List Bool × JointNormalizeInputState) × ℕ => jointNormalizeInputStep p.1.1 p.1.2 p.2)
      (encProd (encProd jointNormalizeFlagsEncoding jointNormalizeInputStateEncoding) encUnary)
      jointNormalizeInputStateEncoding := by
  let pair := fst (encProd jointNormalizeFlagsEncoding jointNormalizeInputStateEncoding) encUnary
  let i := snd (encProd jointNormalizeFlagsEncoding jointNormalizeInputStateEncoding) encUnary
  let p := pair.snd'
  let inputs := p.fst'
  let wires := p.snd'
  let test := listGetDWithInput pair.fst' i false
  exact test.ite' ((listAppend' inputs (cons' i (const []))).prod
    (listSetWithInput encUnary wires i ((length_list encUnary).comp inputs))) p

abbrev JointNormalizeInputs := ℕ × ℕ × List ℕ

abbrev jointNormalizeInputsEncoding : JointNormalizeInputs ↪ List Bool :=
  encProd encUnary (encProd encUnary (encList encUnary))

def jointNormalizeInputs (p : JointNormalizeInputs) : JointNormalizeInputState :=
  (List.range p.1).foldl (jointNormalizeInputStep (jointNormalizeFlags p.1 p.2.2))
    ([], List.replicate (p.1 + p.2.1) 0)

theorem jointNormalizeInputs_polyTime :
    ComputableInPolyTime jointNormalizeInputs jointNormalizeInputsEncoding jointNormalizeInputStateEncoding := by
  let p := id' (encIn := jointNormalizeInputsEncoding)
  let n := p.fst'
  let total := unary_add' n p.snd'.fst'
  let flags := jointNormalizeFlags_polyTime.comp (n.prod p.snd'.snd')
  let init := (const (encOut := encList encUnary) []).prod (replicate total (const (encOut := encUnary) 0))
  let size := unary_add' (unary_mul' (unary_add' n total) (unary_add' (unary_mul' (const 4) n) (const 2))) (const 1)
  refine (foldlWith_spec flags (range.comp n) init jointNormalizeInputStep_polyTime
    (fun p pref acc => acc.1.length ≤ pref.length ∧ (∀ x ∈ acc.1, x ≤ p.1) ∧
      acc.2.length = p.1 + p.2.1 ∧ ∀ x ∈ acc.2, x ≤ p.1)
    (fun p => by simp) ?_ size.polyBounded ?_).1
  · intro p pref acc i hPref h
    have hi : i < p.1 := List.mem_range.mp (hPref.subset (by simp))
    have hPrefLen : pref.length + 1 ≤ p.1 := by
      simpa only [Function.comp_apply, List.length_append, List.length_singleton, List.length_range] using hPref.length_le
    unfold jointNormalizeInputStep
    split
    · simp only [List.length_append, List.length_singleton, List.mem_append, List.mem_singleton, List.length_set]
      refine ⟨by omega, ?_, h.2.2.1, ?_⟩
      · intro x hx
        rcases hx with hx | rfl
        · exact h.2.1 _ hx
        · exact hi.le
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact h.2.2.2 _ hx
        · omega
    · exact ⟨by simp only [List.length_append, List.length_singleton]; omega, h.2⟩
  · intro p pref acc hPref h
    have hPrefLen : pref.length ≤ p.1 := by simpa only [Function.comp_apply, List.length_range] using hPref.length_le
    have hInputs := length_encList_unary_le (h.1.trans hPrefLen) h.2.1
    have hWires := length_encList_unary_le h.2.2.1.le h.2.2.2
    simp only [Cslib.Encoding.length_encProd]
    calc
      _ ≤ 2 * (p.1 * (2 * p.1 + 1)) + 1 + (p.1 + p.2.1) * (2 * p.1 + 1) := by gcongr
      _ ≤ _ := by
        rw [show (p.1 + (p.1 + p.2.1)) * (4 * p.1 + 2) =
          p.1 * (4 * p.1 + 2) + (p.1 + p.2.1) * (4 * p.1 + 2) from Nat.add_mul ..]
        have ha : 2 * (p.1 * (2 * p.1 + 1)) = p.1 * (4 * p.1 + 2) := by ring
        have hb := Nat.mul_le_mul_left (p.1 + p.2.1) (show 2 * p.1 + 1 ≤ 4 * p.1 + 2 by omega)
        rw [ha, Nat.add_right_comm]
        exact Nat.add_le_add_right (Nat.add_le_add_left hb _) _

theorem jointNormalizeInputs_eq (n gates : ℕ) (reads : List ℕ) :
    let flags := reads.foldl (fun (flags : Array Bool) w => flags.setIfInBounds w true) (Array.replicate n false)
    let scan := (List.finRange n).foldl (Routing.recordInput flags) (#[], Array.replicate (n + gates) 0)
    jointNormalizeInputs (n, gates, reads) = (scan.1.toList.map Fin.val, scan.2.toList) := by
  intro flags scan
  let data (state : Array (Fin n) × Array ℕ) := (state.1.toList.map Fin.val, state.2.toList)
  have step (acc : Array (Fin n) × Array ℕ) (i : Fin n) :
      jointNormalizeInputStep flags.toList (data acc) i.val = data (Routing.recordInput flags acc i) := by
    have hTest : flags.toList.getD i.val false = flags.getD i.val false := by
      simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    unfold jointNormalizeInputStep Routing.recordInput
    rw [hTest]
    by_cases h : flags.getD i.val false
    · simp only [h, ite_true, data, Array.toList_setIfInBounds, Array.toList_push, List.map_append,
        List.map_cons, List.map_nil, List.length_map, Array.length_toList]
    · simp [h]
  have fold (xs : List (Fin n)) (acc : Array (Fin n) × Array ℕ) :
      (xs.map Fin.val).foldl (jointNormalizeInputStep flags.toList) (data acc) =
        data (xs.foldl (Routing.recordInput flags) acc) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.foldl_cons, step, ih]
  unfold jointNormalizeInputs
  dsimp only
  rw [jointNormalizeFlags_eq, show List.range n = (List.finRange n).map Fin.val by simp]
  exact fold (List.finRange n) (#[], Array.replicate (n + gates) 0)

end Obfuscation.FE1

end
