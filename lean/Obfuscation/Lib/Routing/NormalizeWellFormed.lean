module

public import Obfuscation.Defs.Routing.Normalize
import CslibFrontier.Computability.Circuit.Encoding.Basic
import Mathlib.Data.List.Nodup

/-!
Outside Lean: CslibFrontier.Computability.Circuit.Encoding.Basic
(`Circuit.isSome_ofCode_iff`, `Program.isCodeFrom_cons`),
and Mathlib.Data.List.Nodup (`List.Nodup.append`).

Checks that the routing normalizer keeps exactly the required compact input
addresses, emits backward gate references, and gives bounded output wires.
-/

@[expose] public noncomputable section

namespace Obfuscation.Routing

open Cslib.Circuits

private theorem array_set_read_eq {A : Type} (xs : Array A) (i : ℕ) (x d : A)
    (hi : i < xs.size) : (xs.setIfInBounds i x).getD i d = x := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  simp [hi]

private theorem array_set_read_ne {A : Type} (xs : Array A) {i j : ℕ}
    (x d : A) (h : i ≠ j) : (xs.setIfInBounds i x).getD j d = xs.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right h]

private theorem array_replicate_read {A : Type} (n i : ℕ) (x : A) :
    (Array.replicate n x).getD i x = x := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

private theorem readFlags_fold (reads : List ℕ) (flags : Array Bool) (i : ℕ) (hi : i < flags.size) :
    (reads.foldl (fun flags w => flags.setIfInBounds w true) flags).getD i false = true ↔
      i ∈ reads ∨ flags.getD i false = true := by
  induction reads generalizing flags with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih _ (by simpa)]
    by_cases hw : w = i
    · subst w
      rw [array_set_read_eq _ _ _ _ hi]
      simp
    · rw [array_set_read_ne _ _ _ hw]
      simp [Ne.symm hw]

private abbrev InputScan (N : ℕ) := Array (Fin N) × Array ℕ

private def InputScan.Good {N : ℕ} (flags : Array Bool) (dest : ℕ)
    (state : InputScan N) : Prop :=
  state.2.size = dest ∧ state.1.toList.Nodup ∧
    (∀ i ∈ state.1.toList, flags.getD i.val false = true) ∧
    (∀ j : Fin state.1.size, state.2.getD state.1[j].val 0 = j.val) ∧
    ∀ w : ℕ, state.2.getD w 0 ≤ state.1.size

private theorem recordInput_good {N : ℕ} {flags : Array Bool} {dest : ℕ}
    (hN : N ≤ dest) {state : InputScan N} (hs : state.Good flags dest)
    (i : Fin N) (hi : i ∉ state.1.toList) :
    InputScan.Good flags dest (recordInput flags state i) := by
  rcases state with ⟨inputs, wires⟩
  obtain ⟨hsize, hnd, hflag, hlink, hbound⟩ := hs
  change wires.size = dest at hsize
  unfold recordInput
  dsimp only
  split
  · rename_i hread
    refine ⟨by simp [hsize], ?_, ?_, ?_, ?_⟩
    · rw [Array.toList_push]
      exact hnd.append (by simp) (fun q hq hqi => hi (List.mem_singleton.mp hqi ▸ hq))
    · intro q hq
      rw [Array.toList_push, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hflag q hq
      · rw [List.mem_singleton.mp hq]
        exact hread
    · intro j
      by_cases hj : j.val < inputs.size
      · have hne : i.val ≠ inputs[j.val].val := by
          intro he
          exact hi ((Fin.ext he : i = inputs[j.val]).symm ▸ (Array.mem_toList_iff.mpr (Array.getElem_mem hj)))
        change (wires.setIfInBounds i.val inputs.size).getD (inputs.push i)[j.val].val 0 = j.val
        rw [Array.getElem_push_lt hj, array_set_read_ne _ _ _ hne]
        exact hlink ⟨j.val, hj⟩
      · have he : j.val = inputs.size := by have := j.isLt; simp at this; omega
        change (wires.setIfInBounds i.val inputs.size).getD (inputs.push i)[j.val].val 0 = j.val
        simp only [he, Array.getElem_push_eq]
        exact array_set_read_eq _ _ _ _ (by simpa [hsize] using i.isLt.trans_le hN)
    · intro w
      by_cases hw : i.val = w
      · subst w
        rw [array_set_read_eq _ _ _ _ (by simpa [hsize] using i.isLt.trans_le hN)]
        simp
      · rw [array_set_read_ne _ _ _ hw]
        exact (hbound w).trans (by simp)
  · exact ⟨hsize, hnd, hflag, hlink, hbound⟩

private theorem recordInput_mem {N : ℕ} (flags : Array Bool) (state : InputScan N) (i x : Fin N) :
    x ∈ (recordInput flags state i).1.toList ↔
      x ∈ state.1.toList ∨ x = i ∧ flags.getD i.val false = true := by
  rcases state with ⟨inputs, wires⟩
  unfold recordInput
  dsimp only
  split <;> simp_all [and_comm]

private theorem recordInputs_good {N dest : ℕ} (hN : N ≤ dest) (flags : Array Bool)
    (items : List (Fin N)) (hitems : items.Nodup) (state : InputScan N)
    (hs : state.Good flags dest) (hd : items.Disjoint state.1.toList) :
    InputScan.Good flags dest (items.foldl (recordInput flags) state) := by
  induction items generalizing state with
  | nil => exact hs
  | cons i is ih =>
    have hnd := List.nodup_cons.mp hitems
    have hi : i ∉ state.1.toList := fun h => hd List.mem_cons_self h
    apply ih hnd.2 _ (recordInput_good hN hs i hi)
    intro x hx hx'
    rcases (recordInput_mem flags state i x).mp hx' with he | ⟨rfl, _⟩
    · exact hd (List.mem_cons_of_mem i hx) he
    · exact hnd.1 hx

private abbrev GateScan := Array ℕ × Array NormalGate × ℕ

private def GateScan.Backward (I : ℕ) (gates : Array NormalGate) : Prop :=
  ∀ j : Fin gates.size, ∀ w ∈ gates[j].arguments, w < I + 2 + j.val

private def GateScan.Bounded (I : ℕ) (state : GateScan) : Prop :=
  ∀ w < state.2.2, state.1.getD w 0 < I + 2 + state.2.1.size

private theorem push_backward {I : ℕ} {gates : Array NormalGate} {g : NormalGate}
    (hg : GateScan.Backward I gates) (hgate : ∀ w ∈ g.arguments, w < I + 2 + gates.size) :
    GateScan.Backward I (gates.push g) := by
  intro j w hw
  by_cases hj : j.val < gates.size
  · change w ∈ (gates.push g)[j.val].arguments at hw
    rw [Array.getElem_push_lt hj] at hw
    exact hg ⟨j.val, hj⟩ w hw
  · have he : j.val = gates.size := by have := j.isLt; simp at this; omega
    change w ∈ (gates.push g)[j.val].arguments at hw
    simp only [he, Array.getElem_push_eq] at hw
    exact he.symm ▸ hgate w hw

private theorem recordGate_wire {I : ℕ} (acc : GateScan) (line : Boolean.Op × List ℕ)
    (w : ℕ) (hw : w ≠ acc.2.2) :
    (recordGate I acc line).1.getD w 0 = acc.1.getD w 0 := by
  rcases acc with ⟨wires, gates, next⟩
  rcases line with ⟨op, args⟩
  cases op <;> exact array_set_read_ne _ _ _ (Ne.symm hw)

private theorem recordGate_pos (I : ℕ) (acc : GateScan) (line : Boolean.Op × List ℕ) :
    (recordGate I acc line).2.2 = acc.2.2 + 1 := by
  rcases acc with ⟨wires, gates, next⟩
  rcases line with ⟨op, args⟩
  cases op <;> rfl

private theorem recordGate_size (I : ℕ) (acc : GateScan) (line : Boolean.Op × List ℕ) :
    acc.2.1.size ≤ (recordGate I acc line).2.1.size := by
  rcases acc with ⟨wires, gates, next⟩
  rcases line with ⟨op, args⟩
  cases op <;> simp [recordGate]

private theorem array_set_read_lt (a : Array ℕ) (i x b : ℕ)
    (hx : x < b) : (a.setIfInBounds i x).getD i 0 < b := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_true]
  split
  · exact hx
  · exact Nat.zero_lt_of_lt hx

private theorem recordGate_bounded {I : ℕ} (acc : GateScan) (line : Boolean.Op × List ℕ)
    (hb : GateScan.Bounded I acc) : GateScan.Bounded I (recordGate I acc line) := by
  intro w hw
  rw [recordGate_pos] at hw
  by_cases he : w = acc.2.2
  · subst w
    rcases acc with ⟨wires, gates, next⟩
    rcases line with ⟨op, args⟩
    cases op with
    | const bit =>
      apply array_set_read_lt
      cases bit <;> simp [recordGate] <;> omega
    | not | and | or =>
      apply array_set_read_lt
      simp [recordGate]
  · rw [recordGate_wire _ _ _ he]
    exact (hb w (by omega)).trans_le (Nat.add_le_add_left (recordGate_size I acc line) _)

private theorem args_not {args : List ℕ} (h : args.length = Boolean.signature.Arity .not) :
    ∃ x, args = [x] := by
  cases args with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, rfl⟩
    | cons y ys => simp at h

private theorem args_binary {args : List ℕ} (h : args.length = 2) :
    ∃ x y, args = [x, y] := by
  cases args with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil => exact ⟨x, y, rfl⟩
      | cons z zs => simp at h

private theorem recordGate_backward {I : ℕ} {acc : GateScan}
    (hb : GateScan.Bounded I acc) (hg : GateScan.Backward I acc.2.1)
    (line : Boolean.Op × List ℕ) (hlen : line.2.length = Boolean.signature.Arity line.1)
    (href : ∀ w ∈ line.2, w < acc.2.2) :
    GateScan.Backward I (recordGate I acc line).2.1 := by
  rcases acc with ⟨wires, gates, next⟩
  rcases line with ⟨op, args⟩
  cases op with
  | const b => exact hg
  | not =>
    obtain ⟨w, rfl⟩ := args_not hlen
    apply push_backward hg
    intro w' hw'
    obtain rfl : w' = wires.getD w 0 := by simpa [NormalGate.arguments] using hw'
    exact hb w (href w (by simp))
  | and =>
    obtain ⟨x, y, rfl⟩ := args_binary hlen
    apply push_backward hg
    intro w hw
    simp only [NormalGate.arguments, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hb x (href x (by simp))
    · exact hb y (href y (by simp))
  | or =>
    obtain ⟨x, y, rfl⟩ := args_binary hlen
    apply push_backward hg
    intro w hw
    simp only [NormalGate.arguments, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hb x (href x (by simp))
    · exact hb y (href y (by simp))

private theorem recordGate_reads {I : ℕ} (acc : GateScan) (line : Boolean.Op × List ℕ)
    (hlen : line.2.length = Boolean.signature.Arity line.1) :
    (recordGate I acc line).2.1.toList.flatMap NormalGate.arguments =
      acc.2.1.toList.flatMap NormalGate.arguments ++ line.2.map (fun w => acc.1.getD w 0) := by
  rcases acc with ⟨wires, gates, next⟩
  rcases line with ⟨op, args⟩
  cases op with
  | const b =>
    obtain rfl : args = [] := List.length_eq_zero_iff.mp hlen
    simp [recordGate]
  | not =>
    obtain ⟨w, rfl⟩ := args_not hlen
    simp [recordGate, Array.toList_push, List.flatMap_append, NormalGate.arguments]
  | and =>
    obtain ⟨x, y, rfl⟩ := args_binary hlen
    simp [recordGate, Array.toList_push, List.flatMap_append, NormalGate.arguments]
  | or =>
    obtain ⟨x, y, rfl⟩ := args_binary hlen
    simp [recordGate, Array.toList_push, List.flatMap_append, NormalGate.arguments]


private theorem recordGateScan_good {I N start : ℕ} (lines : List (Boolean.Op × List ℕ))
    (hcode : Program.IsCodeFrom Boolean.signature N start lines) (acc : GateScan)
    (hacc : acc.2.2 = N + start) (hb : GateScan.Bounded I acc) (hg : GateScan.Backward I acc.2.1) :
    let done := lines.foldl (recordGate I) acc
    done.2.2 = N + start + lines.length ∧ GateScan.Bounded I done ∧
      GateScan.Backward I done.2.1 ∧
      (∀ w < N, done.1.getD w 0 = acc.1.getD w 0) ∧
      (∀ w ∈ acc.2.1.toList.flatMap NormalGate.arguments,
        w ∈ done.2.1.toList.flatMap NormalGate.arguments) ∧
      (∀ w ∈ lines.flatMap Prod.snd, w < N →
        acc.1.getD w 0 ∈ done.2.1.toList.flatMap NormalGate.arguments) := by
  induction lines generalizing start acc with
  | nil =>
    exact ⟨by simpa using hacc, hb, hg, fun _ _ => rfl, fun _ h => h, by simp⟩
  | cons line lines ih =>
    obtain ⟨⟨hlen, href⟩, htail⟩ := (Program.isCodeFrom_cons (σ := Boolean.signature) (n := N) start line lines).mp hcode
    let mid := recordGate I acc line
    have hmid : mid.2.2 = N + (start + 1) := by
      rw [recordGate_pos, hacc, Nat.add_assoc]
    have hlive := recordGate_reads (I := I) acc line hlen
    have hkeep (w : ℕ) (hw : w < N) : mid.1.getD w 0 = acc.1.getD w 0 :=
      recordGate_wire _ _ _ (by omega)
    have hEarlier : ∀ w ∈ line.2, w < acc.2.2 := fun w hw => hacc.symm ▸ href w hw
    have ih' := ih htail mid hmid (recordGate_bounded acc line hb)
      (recordGate_backward hb hg line hlen hEarlier)
    dsimp only at ih'
    obtain ⟨hpos, hbound, hback, hsame, hmem, hnew⟩ := ih'
    refine ⟨?_, hbound, hback, fun w hw => (hsame w hw).trans (hkeep w hw), ?_, ?_⟩
    · exact hpos.trans (by simp only [List.length_cons]; omega)
    · intro w hw
      exact hmem w (hlive.symm ▸ List.mem_append_left _ hw)
    · intro w hw hN
      rcases List.mem_append.mp hw with hf | ht
      · exact hmem _ (hlive.symm ▸ List.mem_append_right _ (List.mem_map.mpr ⟨w, hf, rfl⟩))
      · exact hkeep w hN ▸ hnew w ht hN

theorem normalize_wellFormed {N o : ℕ} (C : def_circuit N o) :
    (normalize C).WellFormed := by
  let code := C.code
  let reads := code.1.flatMap Prod.snd ++ code.2
  let flags := reads.foldl (fun flags w => flags.setIfInBounds w true) (Array.replicate N false)
  let dest := N + code.1.length
  let state : InputScan N := (List.finRange N).foldl (recordInput flags) (#[], Array.replicate dest 0)
  let init : GateScan := (state.2, #[], N)
  let done := code.1.foldl (recordGate state.1.size) init
  have hcode : Program.IsCodeFrom Boolean.signature N 0 code.1 ∧
      code.2.length = o ∧ ∀ i ∈ code.2, i < N + code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by simp [code])
  have hinit : InputScan.Good (N := N) flags dest (#[], Array.replicate dest 0) := by
    refine ⟨by simp, by simp, by simp, ?_, ?_⟩
    · intro j
      exact Fin.elim0 j
    · intro w
      rw [array_replicate_read]
      exact Nat.zero_le _
  have hstate : state.Good flags dest := recordInputs_good (by dsimp [dest]; omega) flags _
    (List.nodup_finRange N) _ hinit (by simp)
  obtain ⟨_, hnodup, hflags, hlink, hmap⟩ := hstate
  have hb : GateScan.Bounded state.1.size init := by
    intro w _
    exact (hmap w).trans_lt (by simp [init])
  have hg : GateScan.Backward state.1.size init.2.1 := by
    intro j
    exact Fin.elim0 j
  obtain ⟨hpos, hbound, hback, hsame, _, hnew⟩ :=
    recordGateScan_good code.1 hcode.1 init (by simp [init]) hb hg
  have hOut (j : Fin o) :
      code.2.toArray.getD j.val 0 = code.2[j.val]'(hcode.2.1.symm ▸ j.isLt) := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_eq_getElem (hcode.2.1.symm ▸ j.isLt)]
    rfl
  refine ⟨hnodup, ?_, hback, ?_⟩
  · intro j
    change j.val ∈ done.2.1.toList.flatMap NormalGate.arguments ++
      List.ofFn (fun i : Fin o => done.1.getD (code.2.toArray.getD i.val 0) 0)
    let i : Fin N := state.1[j]
    have hflag := hflags i (Array.mem_toList_iff.mpr (Array.getElem_mem j.isLt))
    have hmem : i.val ∈ reads := by
      have hh := (readFlags_fold reads (Array.replicate N false) i.val (by simp)).mp hflag
      simpa only [array_replicate_read, Bool.false_eq_true, or_false] using hh
    have hi : state.2.getD i.val 0 = j.val := hlink j
    rcases List.mem_append.mp hmem with hgate | hout
    · exact List.mem_append_left _ (hi ▸ hnew i.val hgate i.isLt)
    · obtain ⟨d, hd, hval⟩ := List.mem_iff_getElem.mp hout
      let j' : Fin o := ⟨d, hcode.2.1 ▸ hd⟩
      apply List.mem_append_right
      apply List.mem_ofFn.mpr
      refine ⟨j', ?_⟩
      rw [hOut j']
      have hj' : code.2[j'.val]'(hcode.2.1.symm ▸ j'.isLt) = i.val := hval
      rw [hj']
      exact (hsame i.val i.isLt).trans hi
  · intro j
    change done.1.getD (code.2.toArray.getD j.val 0) 0 < state.1.size + 2 + done.2.1.size
    rw [hOut j]
    apply hbound
    have hj : j.val < code.2.length := hcode.2.1.symm ▸ j.isLt
    have hw := hcode.2.2 _ (List.getElem_mem hj)
    omega


end Obfuscation.Routing

end
