module

public import Obfuscation.Lib.FE1.OrderCanonicalView
public import Obfuscation.Lib.FE1.OrderRefreshTape

/-!
Checks that canonicalizing the native random tape preserves all numeric inputs
and encrypted rows used by the quadratic hybrid, including the omitted sums.
Outside Lean: Lean's `List.exists_of_findSome?_eq_some`, `List.mem_of_find?_eq_some`,
`List.mem_iff_get`, `Option.map_eq_some_iff`, and Mathlib's `finProdFinEquiv_apply_val`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

namespace EncryptionState

variable (E : EncryptionState C I) (tape : List Bool)

/-- Native observations that determine the quadratic inputs and rows. -/
structure QuadRetapeAgrees : Prop where
  pointers : E.readPointer = (E.retape tape).readPointer
  rows : E.rows = (E.retape tape).rows
  first : ∀ t, E.firstList t = (E.retape tape).firstList t
  second : ∀ t, E.secondList t = (E.retape tape).secondList t

private abbrev groupAt (t : Fin C.levels) := (E.pk.quad t).group

private abbrev selectorWords (_E : EncryptionState C I) (node : SelectionInstructions) (bits : List Bool) :=
  node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) bits

private abbrev SelectorAgreement : Prop :=
  ∀ (old next : Fin C.levels) (node : SelectionInstructions),
    old.val + 1 = next.val → node ∈ (E.pk.instructions.levels old).selectors →
    SelectorDrawAgreement (E.groupAt old) (E.groupAt next) (E.selectorWords node E.tape) (E.selectorWords node tape)

private theorem selectorAt_mem (node : ℕ) (old : Fin C.levels) (S : SelectionInstructions)
    (h : E.selectorAt node = some (old, S)) : S ∈ (E.pk.instructions.levels old).selectors := by
  unfold EncryptionState.selectorAt at h
  obtain ⟨level, _, eq⟩ := List.exists_of_findSome?_eq_some h
  change (Option.map (fun found : SelectionInstructions => (level, found))
      ((E.pk.instructions.levels level).selectors.find? (fun p => p.node == node))) = some (old, S) at eq
  obtain ⟨entry, hpick, heq⟩ := Option.map_eq_some_iff.mp eq
  cases heq
  exact List.mem_of_find?_eq_some hpick

private theorem weight_retape (agreement : E.SelectorAgreement tape) (node invocation item bit : ℕ) (grid : Bool) :
    E.weight node invocation item bit grid = (E.retape tape).weight node invocation item bit grid := by
  have selectorSame : (E.retape tape).selectorAt node = E.selectorAt node := rfl
  cases pick : E.selectorAt node with
  | none => simp only [EncryptionState.weight, selectorSame, pick, bind, Option.bind_none]
  | some pair =>
    obtain ⟨old, S⟩ := pair
    simp only [EncryptionState.weight, selectorSame, pick, bind, Option.bind_some]
    split
    next goes =>
      let next := (⟨old.val + 1, goes⟩ : Fin C.levels)
      have agrees := agreement old next S rfl (E.selectorAt_mem node old S pick)
      have hw₁ : (E.selectorWords S E.tape).encodedGridWeight (E.groupAt next) =
          (E.selectorWords S tape).encodedGridWeight (E.groupAt next) := by
        funext i g
        unfold SelectorDrawWords.encodedGridWeight
        rw [agrees.matrices]
      have hw₂ : (E.selectorWords S E.tape).encodedMatchingWeight (E.groupAt next) =
          (E.selectorWords S tape).encodedMatchingWeight (E.groupAt next) := by
        funext i m
        unfold SelectorDrawWords.encodedMatchingWeight
        rw [agrees.columns]
      have gridEq (i : SelectorInvocation C.pairing (C.groupIndex I) S.matchingCap) (g : Fin S.grids) :
          (S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) E.tape).encodedGridWeight
            (E.pk.quad ⟨old.val + 1, goes⟩).group i g =
          (S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) tape).encodedGridWeight
            (E.pk.quad ⟨old.val + 1, goes⟩).group i g := congrFun (congrFun hw₁ i) g
      have matchingEq (i : SelectorInvocation C.pairing (C.groupIndex I) S.matchingCap) (m : Fin S.matchings) :
          (S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) E.tape).encodedMatchingWeight
            (E.pk.quad ⟨old.val + 1, goes⟩).group i m =
          (S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) tape).encodedMatchingWeight
            (E.pk.quad ⟨old.val + 1, goes⟩).group i m := congrFun (congrFun hw₂ i) m
      simp only [gridEq, matchingEq]
    next => rfl

private theorem pointer_retape (agreement : E.SelectorAgreement tape) :
    E.readPointer = (E.retape tape).readPointer := by
  funext p
  cases p with
  | seed share kind column addr positive => rfl
  | gridWeight node invocation item bit => exact E.weight_retape tape agreement node invocation item bit true
  | matchingWeight node invocation item bit => exact E.weight_retape tape agreement node invocation item bit false

private theorem entries_retape (agreement : E.SelectorAgreement tape) (rows : E.rows = (E.retape tape).rows)
    (old next : Fin C.levels) (node : SelectionInstructions) (advance : old.val + 1 = next.val)
    (hnode : node ∈ (E.pk.instructions.levels old).selectors) :
    E.selectorEntriesAt old next node = (E.retape tape).selectorEntriesAt old next node := by
  have agrees := agreement old next node advance hnode
  unfold selectorEntriesAt
  have hrow := congrFun rows old
  simp only [← hrow]
  unfold selectorEncodedEntries
  simp only [SelectorDrawAgreement.shifts agrees, SelectorDrawAgreement.matrices agrees,
    SelectorDrawAgreement.columns agrees, SelectorDrawAgreement.masks agrees]

private theorem incoming_retape (agreement : E.SelectorAgreement tape) (rows : E.rows = (E.retape tape).rows)
    (t : Fin C.levels) : E.incoming t = (E.retape tape).incoming t := by
  unfold incoming
  cases prev : InstructionList.previousLevel t with
  | none => simp only [Option.elim_none]
  | some old =>
    let nodes := (E.pk.instructions.levels old).selectors
    have h : nodes.map (E.selectorEntriesAt old t) = nodes.map ((E.retape tape).selectorEntriesAt old t) := by
      apply List.map_congr_left
      intro node hnode
      exact E.entries_retape tape agreement rows old t node (InstructionList.previousLevel_succ prev) hnode
    exact congrArg (fun entries => (entries.flatMap Prod.fst, entries.flatMap Prod.snd)) h

private theorem quadRetapeAgrees_of_selector (agreement : E.SelectorAgreement tape) (rows : E.rows = (E.retape tape).rows) :
    E.QuadRetapeAgrees tape := by
  have pointers := E.pointer_retape tape agreement
  have incoming := E.incoming_retape tape agreement rows
  refine ⟨pointers, rows, ?_, ?_⟩
  · intro t
    unfold firstList
    simp only [pointers, incoming]
  · intro t
    unfold secondList
    simp only [pointers, incoming]

end EncryptionState

namespace SetupPlan

variable (S : SetupPlan C I o)

theorem quadRetapeAgrees_canonical (E : EncryptionState C I) (tail : List Bool)
    (hkey : E.pk = (S.issue tail).publicKey) (words : FairEncryptionDraws S)
    (hTape : E.tape = packFairEncryption S words)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (fit : ∀ t, C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    E.QuadRetapeAgrees (packEncryptionTape S (reduceEncryptionDraws S words)) := by
  let canon := encodeEncryptionDraws S (reduceEncryptionDraws S words)
  let tape := packFairEncryption S canon
  change E.QuadRetapeAgrees tape
  have instr : E.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions hkey
  have group (t : Fin C.levels) : E.groupAt t = EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t) :=
    by
    refine (congrArg (fun pk : PublicKey C I => (pk.quad t).group) hkey).trans ?_
    change (quadSplitPublicKey (quadEncodePublicKey (S.quadMaster t tail).publicKey)).group = _
    rw [quadSplitPublicKey_encode]
    rfl
  apply E.quadRetapeAgrees_of_selector tape
  · intro old next node advance mem
    rw [instr] at mem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    have nextDesc : S.nextDescription old = S.groups next := by
      unfold SetupPlan.nextDescription
      rw [dite_eq_left (by rw [advance]; exact next.isLt)]
      congr 1
      exact Fin.ext advance
    dsimp only [EncryptionState.selectorWords]
    rw [hTape, fairSelectorWords_eq_local S words rowOffsets selectorOffsets old i,
      fairSelectorWords_eq_local S canon rowOffsets selectorOffsets old i, group old, group next, ← nextDesc]
    exact SelectionInstructions.selectorDrawWords_canonical _ ((words.2 old).2 i) (fit old) (by rw [nextDesc]; exact fit next)
  · funext t
    have address : (E.pk.instructions.levels t).rowStart = (S.plan.instructions.levels t).rowStart :=
      congrArg (fun ins : InstructionList C.levels => (ins.levels t).rowStart) instr
    have read (r : Fin 3) (i : Fin 2) :
        (E.groupAt t).draw (tapeWord (C.scalarTapeWidth I)
          ((E.pk.instructions.levels t).rowStart + (2 * r.val + i.val) * C.scalarTapeWidth I) E.tape) =
        (E.groupAt t).draw (tapeWord (C.scalarTapeWidth I)
          ((E.pk.instructions.levels t).rowStart + (2 * r.val + i.val) * C.scalarTapeWidth I) tape) := by
      have index : 2 * r.val + i.val = (finProdFinEquiv (r, i)).val := by
        rw [finProdFinEquiv_apply_val, Nat.add_comm]
      rw [address, hTape, index, show tape = packFairEncryption S canon from rfl,
        readFairRow S words rowOffsets t, readFairRow S canon rowOffsets t, group t]
      exact draw_canonical_residue (S.groups t) (fit t) _
    exact (QuadEncTape.mk.injEq ..).mpr ⟨funext (read 0), funext (read 1), funext (read 2)⟩


end SetupPlan

end Obfuscation.FE1
