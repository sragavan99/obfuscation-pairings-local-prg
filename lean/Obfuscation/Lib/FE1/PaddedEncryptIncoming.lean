module

public import Obfuscation.Lib.FE1.PaddedEncryptInput
public import Obfuscation.Lib.FE1.PaddedEncryptPointers
public import Obfuscation.Lib.FE1.PaddedEncryptSelectorEntries

/-!
Outside Lean: cslib-frontier's polynomial-time bounded list composition,
and Mathlib's `List.le_sum_of_mem`.
Checks the concatenated incoming selector lists for every native level
of an arbitrary successfully parsed public key.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime

def paddedIncoming (C : Configuration) (left : Bool) (p : PaddedEncryptInput) (t : ℕ) : List ℤ :=
  if t = 0 then []
  else
    let prior := paddedCipherQuad C p (t - 1)
    let current := paddedCipherQuad C p t
    ((paddedCipherLevel p (t - 1)).2.2.2).flatMap fun s => paddedSelectorEntries C left (prior, current, s)

theorem computable_paddedIncoming (C : Configuration) (valid : C.Valid) (left : Bool) (t : ℕ) :
    ComputableInPolyTime (fun p => paddedIncoming C left p t)
      paddedEncryptInputEncoding (encList encIntBin) := by
  by_cases ht : t = 0
  · simpa only [paddedIncoming, ht, ite_true] using
      (const (encIn := paddedEncryptInputEncoding) (encOut := encList encIntBin) ([] : List ℤ))
  · have selectors := (computable_paddedCipherLevel (t - 1)).snd'.snd'.snd'
    have p := fst paddedEncryptInputEncoding rawSelectorEncoding
    have s := snd paddedEncryptInputEncoding rawSelectorEncoding
    have prior := (computable_paddedCipherQuad C valid (t - 1)).comp p
    have current := (computable_paddedCipherQuad C valid t).comp p
    simpa only [paddedIncoming, ht, ite_false] using
      (flatMapWithInput (f := fun p s =>
        paddedSelectorEntries C left (paddedCipherQuad C p (t - 1), paddedCipherQuad C p t, s))
        selectors (computable_paddedSelectorEntries C valid (prior.prod (current.prod s)) left))

variable {C : Configuration} {I : Instance}

private abbrev paddedNativeQuad (pk : PublicKey C I) (tape : List Bool) (t : Fin C.levels) : PaddedQuadInput :=
  ((((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)),
    pk.instructions.firstWidth (C := C) (I := I) t, pk.instructions.secondWidth (C := C) (I := I) t),
    (pk.instructions.levels t).rowStart, tape)

set_option maxHeartbeats 1000000 in
private theorem paddedSelectorEntriesAt_eq (x : def_bits I.messageWidth) (tape : List Bool)
    {E : EncryptionState C I} (hE : encryptionState E.pk x tape = some E)
    (old next : Fin C.levels) (S : SelectionInstructions) (left : Bool)
    (bound : if left then S.leftCount C.pairing (C.groupIndex I) ≤ E.pk.instructions.firstWidth (C := C) (I := I) next
      else S.rightCount C.pairing (C.groupIndex I) ≤ E.pk.instructions.secondWidth (C := C) (I := I) next) :
    let p := paddedCipherInputOf C I E.pk x tape
    let prior := paddedCipherQuad C p old.val
    let current := paddedCipherQuad C p next.val
    (paddedSelectorEntries C left (prior, current, S.raw)).map
      (Int.cast : ℤ → (E.pk.quad next).group.Scalar) =
      if left then (E.selectorEntriesAt old next S).1 else (E.selectorEntriesAt old next S).2 := by
  let α := (E.pk.quad next).group.Scalar
  have coins := paddedEncryptionState_tape hE
  dsimp only
  rw [paddedCipherQuad_eq, paddedCipherQuad_eq]
  let prior := paddedNativeQuad E.pk tape old
  let nextWord := List.ofFn (E.pk.levels next)
  let nextU := E.pk.instructions.firstWidth (C := C) (I := I) next
  let nextV := E.pk.instructions.secondWidth (C := C) (I := I) next
  let nextStart := (E.pk.instructions.levels next).rowStart
  let current := paddedSelectorNext prior nextWord nextU nextV nextStart
  have eqOld := quadKeyFromWord_eq E.pk old
  have eqNext := quadKeyFromWord_eq E.pk next
  change (paddedSelectorEntries C left (prior, current, S.raw)).map (Int.cast : ℤ → α) = _
  have result : (paddedSelectorEntries C left (prior, current, S.raw)).map
      (Int.cast : ℤ → (paddedQuadGroup C current).Scalar) =
      if left then (paddedSelectorNativeEntries C prior nextWord nextU nextV nextStart S).1
      else (paddedSelectorNativeEntries C prior nextWord nextU nextV nextStart S).2 := by
    cases left
    · exact paddedSelectorEntries_right_eq C prior nextWord nextU nextV nextStart S bound
    · exact paddedSelectorEntries_left_eq C prior nextWord nextU nextV nextStart S bound
  have agree
      (A : QuadEncodedPublicKey C.pairing (C.groupIndex I) prior.1.2.1 prior.1.2.2)
      (B : QuadEncodedPublicKey C.pairing (C.groupIndex I) nextU nextV)
      (hA : quadKeyFromWord C prior.1 = A) (hB : quadKeyFromWord C current.1 = B) :
      let row := quadDrawRows A.group (C.scalarTapeWidth I) (E.pk.instructions.levels old).rowStart tape
      let words := S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) tape
      let base := fun pair : Fin S.grids × Fin S.matchings =>
        if h : S.position pair.1 pair.2 < prior.1.2.2 then
          quadEncodedBase A row ⟨_, h⟩
        else (A.group.zero .two, fun _ => A.group.zero .one)
      let entries := selectorEncodedEntries A.group B.group S words base row.r₁
      (paddedSelectorEntries C left (prior, current, S.raw)).map (Int.cast : ℤ → B.group.Scalar) =
        if left then entries.1 else entries.2 := by
    subst A B
    exact result
  have law := agree (E.pk.quad old) (E.pk.quad next) eqOld eqNext
  simp only [EncryptionState.selectorEntriesAt, EncryptionState.rows, coins]
  exact law

private theorem paddedIncoming_count (pk : PublicKey C I) (t old : Fin C.levels) (ht : t.val ≠ 0)
    (prev : InstructionList.previousLevel t = some old) (S : SelectionInstructions)
    (hS : S ∈ (pk.instructions.levels old).selectors) (left : Bool) :
    if left then S.leftCount C.pairing (C.groupIndex I) ≤ pk.instructions.firstWidth (C := C) (I := I) t
    else S.rightCount C.pairing (C.groupIndex I) ≤ pk.instructions.secondWidth (C := C) (I := I) t := by
  cases left
  · simp only [Bool.false_eq_true, ite_false, InstructionList.secondWidth, InstructionList.secondCount,
      InstructionList.incoming, prev, Option.elim]
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun s => s.rightCount C.pairing (C.groupIndex I)) hS)).trans
      ((Nat.le_add_left ..).trans (Nat.le_max_right ..))
  · simp only [ite_true, InstructionList.firstWidth, InstructionList.firstCount, InstructionList.incoming,
      ht, ite_false, prev, Option.elim]
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun s => s.leftCount C.pairing (C.groupIndex I)) hS)).trans
      ((Nat.le_add_left ..).trans (Nat.le_max_right ..))

theorem paddedIncoming_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) (t : Fin C.levels) (left : Bool) :
    (paddedIncoming C left (paddedCipherInputOf C I pk x tape) t.val).map
      (Int.cast : ℤ → (E.pk.quad t).group.Scalar) =
      if left then (E.incoming t).1 else (E.incoming t).2 := by
  have key := paddedEncryptionState_pk hE
  subst pk
  unfold paddedIncoming EncryptionState.incoming
  by_cases ht : t.val = 0
  · have prev : InstructionList.previousLevel t = none := by
      simp [InstructionList.previousLevel, ht]
    simp only [ht, ite_true, prev, List.map_nil, Option.elim]
    cases left <;> rfl
  · let old : Fin C.levels := ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩
    have prev : InstructionList.previousLevel t = some old := by
      rw [InstructionList.previousLevel, dite_eq_left (Nat.pos_of_ne_zero ht)]
    simp only [ht, ite_false, prev, Option.elim]
    have level := paddedCipherInput_level C I E.pk x tape old
    change paddedCipherLevel (paddedCipherInputOf C I E.pk x tape) (t.val - 1) = _ at level
    simp only [level, LevelInstructions.raw, List.map_flatMap, List.flatMap_map]
    cases left
    · simp only [Bool.false_eq_true, ite_false]
      apply List.flatMap_congr
      intro S hS
      exact paddedSelectorEntriesAt_eq x tape hE old t S false (paddedIncoming_count E.pk t old ht prev S hS false)
    · simp only [ite_true]
      apply List.flatMap_congr
      intro S hS
      exact paddedSelectorEntriesAt_eq x tape hE old t S true (paddedIncoming_count E.pk t old ht prev S hS true)

end Obfuscation.FE1.PublicWorkNetwork

end
