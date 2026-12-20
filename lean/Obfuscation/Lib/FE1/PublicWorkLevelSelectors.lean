module

public import Obfuscation.Lib.FE1.PublicWorkLevelEvaluation
import Obfuscation.Statements.def_instruction_list
import Mathlib.Data.List.Basic

/-!
Checks that selectors consume the quadratic bases at precisely their
omitted positions, and that their two outgoing lists evaluate to the next
level's incoming entries in the prescribed order.
Outside Lean: Lean's `Array.getElem_mem`, `List.idxOf_get`, and
`List.any_eq_true`, and Mathlib's finite-product index equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.LevelInput

open Cslib SelectorNetwork Network

variable {C : Configuration} {I : Instance}

/-- Every position listed by a selector denotes an omitted coordinate in this level. -/
theorem selector_position_omitted {plan : PublicPlan C I} (correct : plan.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = plan.instructions)
    (t : Fin C.levels) (S : SelectionInstructions) (hS : S ∈ (pk.instructions.levels t).selectors)
    (pair : Pair S) :
    pk.instructions.isOmitted t (S.position pair.1 pair.2) = true ∧
      S.position pair.1 pair.2 < pk.instructions.secondWidth (C := C) (I := I) t := by
  have hPlan : S ∈ (plan.instructions.levels t).selectors := by simpa only [hIns] using hS
  have hSize := ((correct.2.1 t).2.2.2.2.2.2.1 S hPlan).1
  have hIndex : pair.1.val * S.matchings + pair.2.val < S.omissions.size := by
    rw [hSize, SelectionInstructions.triples]
    simpa only [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using (finProdFinEquiv pair).isLt
  have hMem : S.position pair.1 pair.2 ∈ S.omissions := by
    rw [SelectionInstructions.position, Array.getElem?_eq_getElem hIndex, Option.getD_some]
    exact Array.getElem_mem hIndex
  have isOmitted := (correct.2.1 t).2.2.2.2.2.1 (S.position pair.1 pair.2)
  have omitted : pk.instructions.isOmitted t (S.position pair.1 pair.2) = true := by
    rw [hIns, isOmitted]
    exact List.any_eq_true.mpr ⟨S, hPlan, Array.contains_eq_true_of_mem hMem⟩
  have hBase : S.position pair.1 pair.2 < (pk.instructions.levels t).second.size := by
    by_contra! tooLarge
    simp only [InstructionList.isOmitted, Array.getElem?_eq_none tooLarge, Bool.false_eq_true] at omitted
  refine ⟨omitted, hBase.trans_le ?_⟩
  exact (Nat.le_add_right _ _).trans (Nat.le_max_right _ _)

theorem omittedRank?_some {n u v : ℕ} (Q : Quadratic.Input C.pairing (C.groupIndex I) u v n)
    (j : Fin v) (hj : j ∈ Q.omissions) :
    ∃ rank : Fin Q.omitted.length, omittedRank? Q j.val = some rank ∧ Q.omitted.get rank = j := by
  have hOmitted : j ∈ Q.omitted := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩
  have hMap : j.val ∈ Q.omitted.map Fin.val := List.mem_map.mpr ⟨j, hOmitted, rfl⟩
  have fit : (Q.omitted.map Fin.val).idxOf j.val < Q.omitted.length := by
    simpa only [List.length_map] using List.idxOf_lt_length_of_mem hMap
  let rank : Fin Q.omitted.length := ⟨(Q.omitted.map Fin.val).idxOf j.val, fit⟩
  refine ⟨rank, ?_, ?_⟩
  · simp only [omittedRank?, dite_eq_left fit, rank]
  · apply Fin.ext
    have hGet := List.idxOf_get (l := Q.omitted.map Fin.val) (a := j.val)
      (by simpa only [List.length_map] using fit)
    simpa only [List.get_eq_getElem, List.getElem_map, rank] using hGet

variable {n input : ℕ} (A : LevelInput C I n) (P : LevelPrograms) (N : Network input n)
  (E : EncryptionState C I) (t : Fin C.levels) (x : def_bits input)

/-- The native quadratic base read by one selector position. -/
def selectorBaseAt (E : EncryptionState C I) (t : Fin C.levels) (S : SelectionInstructions)
    (pair : Pair S) : SelectorEncodedTriple C.pairing (C.groupIndex I) :=
  let position := S.position pair.1 pair.2
  if h : position < E.pk.instructions.secondWidth (C := C) (I := I) t then
    quadEncodedBase (E.pk.quad t) (E.rows t) ⟨position, h⟩
  else ((E.pk.quad t).group.zero .two, fun _ => (E.pk.quad t).group.zero .one)

theorem selectorBases_eval (hP : P.Evaluates) (h : A.Reads (N.registers x) E t)
    {plan : PublicPlan C I} (correct : plan.InstructionsCorrect) (hIns : E.pk.instructions = plan.instructions)
    (S : SelectionInstructions) (hS : S ∈ (E.pk.instructions.levels t).selectors) (pair : Pair S) :
    let W := A.selectorInputs P E.pk t S
    let regs := (A.quadNetwork P E.pk t N).registers x
    (regs ∘ W.baseTwo pair = (selectorBaseAt E t S pair).1) ∧
      ∀ i, regs ∘ W.baseOne pair i = (selectorBaseAt E t S pair).2 i := by
  let Q := A.quadInput P E.pk t
  obtain ⟨omitted, fit⟩ := selector_position_omitted correct E.pk hIns t S hS pair
  let j : Fin (E.pk.instructions.secondWidth (C := C) (I := I) t) := ⟨S.position pair.1 pair.2, fit⟩
  have jOmitted : j ∈ Q.omissions := by
    change j ∈ E.pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, omitted⟩
  obtain ⟨rank, hRank, readRank⟩ := omittedRank?_some Q j jOmitted
  have hRead := quadInput_reads A P N E t x hP h
  have posEq : Q.omitted.get rank = ⟨S.position pair.1 pair.2, fit⟩ := readRank
  constructor
  · unfold selectorInputs
    simp only [selectorBaseAt, dite_eq_left fit]
    rw [show omittedRank? (A.quadInput P E.pk t) (S.position pair.1 pair.2) = some rank from hRank]
    simp only [Option.map_some, Option.getD_some]
    have heval := Q.eval_baseTwoOut (A.productNetwork P E.pk t N) x hRead rank
    rw [posEq] at heval
    exact heval
  · intro i
    unfold selectorInputs
    simp only [selectorBaseAt, dite_eq_left fit]
    rw [show omittedRank? (A.quadInput P E.pk t) (S.position pair.1 pair.2) = some rank from hRank]
    simp only [Option.map_some, Option.getD_some]
    have heval := Q.eval_baseOneOut (A.productNetwork P E.pk t N) x hRead i rank
    rw [posEq] at heval
    exact heval

/-- A valid successor takes exactly the selector entries of this level. -/
theorem outgoingEntries_eval (hP : P.Evaluates) (h : A.Reads (N.registers x) E t)
    (hOrder : ∀ s : Fin C.levels, 0 < (E.pk.quad s).group.order)
    {plan : PublicPlan C I} (correct : plan.InstructionsCorrect) (hIns : E.pk.instructions = plan.instructions)
    (next : Fin C.levels) (hNext : next.val = t.val + 1) :
    let regs := (A.network P E.pk t N).registers x
    ((A.outgoingFirst P E.pk t).map (fun w => regs ∘ w), (A.outgoingSecond P E.pk t).map (fun w => regs ∘ w)) =
      ((E.incoming next).1.map scalarWord, (E.incoming next).2.map scalarWord) := by
  let Q := A.quadInput P E.pk t
  have fits : t.val + 1 < C.levels := hNext ▸ next.isLt
  have nextEq : nextLevel (C := C) t = next := by
    rw [nextLevel, dite_eq_left fits]
    exact Fin.ext hNext.symm
  have previous : InstructionList.previousLevel next = some t := by
    rw [InstructionList.previousLevel, dite_eq_left (by omega : 0 < next.val)]
    apply congrArg some
    apply Fin.ext
    change next.val - 1 = t.val
    omega
  have member (S : SelectionInstructions) (hS : S ∈ outgoing E.pk t) : S ∈ (E.pk.instructions.levels t).selectors := by
    simpa only [outgoing, ite_eq_left fits] using hS
  have hRead := quadInput_reads A P N E t x hP h
  have hTape (S : SelectionInstructions) (_ : S ∈ outgoing E.pk t) (i : ℕ) :
      (A.quadNetwork P E.pk t N).registers x ((A.selectorInputs P E.pk t S).tape i) = E.tape[i]?.getD false := by
    exact (registers_quadOriginalWire A P N t x E.pk (A.tape i)).trans (h.tapes i)
  have hRow (S : SelectionInstructions) (_ : S ∈ outgoing E.pk t) (i : Fin 2)
      (b : Fin (C.pairing.scalarLength (C.groupIndex I))) :
      (A.quadNetwork P E.pk t N).registers x ((A.selectorInputs P E.pk t S).row i b) = scalarWord ((E.rows t).r₁ i) b := by
    exact (Q.registers_fromInput (A.productNetwork P E.pk t N) x (Q.rows 1 i b)).trans (congrFun (hRead.readRow 1 i) b)
  have bases (S : SelectionInstructions) (hS : S ∈ outgoing E.pk t) (pair : Pair S) :=
    selectorBases_eval A P N E t x hP h correct hIns S (member S hS) pair
  have fold := selectorFold_registers_entries (C.scalarTapeWidth I) P.selectors hP.selectors
    (E.pk.quad t).group (E.pk.quad (nextLevel (C := C) t)).group (hOrder t) (hOrder (nextLevel (C := C) t))
    (outgoing E.pk t) (A.quadNetwork P E.pk t N) (A.selectorInputs P E.pk t) x E.tape (E.rows t).r₁
    (selectorBaseAt E t) hTape hRow
    (fun S hS pair b => congrFun (bases S hS pair).1 b)
    (fun S hS pair i b => congrFun ((bases S hS pair).2 i) b)
  refine fold.trans ?_
  dsimp only
  rw [nextEq]
  simp only [outgoing, ite_eq_left fits, EncryptionState.incoming, previous, Option.elim_some,
    EncryptionState.selectorEntriesAt, List.flatMap_map]
  rfl

private theorem scalarRefs_getD_eval {k : ℕ} (G : EncodedGroup C.pairing (C.groupIndex I))
    (regs : def_bits k) (refs : List (ScalarRefs C I k)) (values : List G.Scalar) (off : Fin k)
    (hOff : regs off = false) (hMap : refs.map (fun w => regs ∘ w) = values.map scalarWord)
    (i : ℕ) (b : Fin (C.pairing.scalarLength (C.groupIndex I))) :
    regs ((refs.getD i (fun _ => off)) b) = scalarWord (values[i]?.getD 0) b := by
  have zero (b : Fin (C.pairing.scalarLength (C.groupIndex I))) : scalarWord (0 : G.Scalar) b = false := by
    simp [scalarWord, pairingNatWord]
  calc
    _ = ((refs.map (fun w => regs ∘ w)).getD i (scalarWord (0 : G.Scalar))) b := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases refs[i]? <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
        hOff, zero, Function.comp_apply]
    _ = _ := by
      rw [hMap]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases values[i]? <;> rfl

/-- The next level reads the selector entries with the native zero default. -/
theorem outgoingRefs_eval (hP : P.Evaluates) (h : A.Reads (N.registers x) E t)
    (hOrder : ∀ s : Fin C.levels, 0 < (E.pk.quad s).group.order)
    {plan : PublicPlan C I} (correct : plan.InstructionsCorrect) (hIns : E.pk.instructions = plan.instructions)
    (next : Fin C.levels) (hNext : next.val = t.val + 1) :
    let regs := (A.network P E.pk t N).registers x
    let off := A.product.off.castLE (A.network_preserves P E.pk t N).bound
    (∀ i b, regs (((A.outgoingFirst P E.pk t).getD i (fun _ => off)) b) = scalarWord ((E.incoming next).1[i]?.getD 0) b) ∧
      (∀ i b, regs (((A.outgoingSecond P E.pk t).getD i (fun _ => off)) b) = scalarWord ((E.incoming next).2[i]?.getD 0) b) := by
  have hMap := outgoingEntries_eval A P N E t x hP h hOrder correct hIns next hNext
  have hOff := ((A.network_preserves P E.pk t N).registers x A.product.off).trans h.products.off
  constructor
  · intro i b
    exact scalarRefs_getD_eval (E.pk.quad next).group _ _ _ _ hOff (congrArg Prod.fst hMap) i b
  · intro i b
    exact scalarRefs_getD_eval (E.pk.quad next).group _ _ _ _ hOff (congrArg Prod.snd hMap) i b

/-- Pass the retained global inputs and the emitted entry lists to the next level. -/
def advance (pk : PublicKey C I) (t : Fin C.levels) : LevelInput C I (A.width P pk t) where
  tape i := (A.tape i).castLE (A.network_preserves P pk t N).bound
  product := A.product.widen (A.network_preserves P pk t N).bound
  first := A.outgoingFirst P pk t
  second := A.outgoingSecond P pk t

theorem advance_reads (hP : P.Evaluates) (h : A.Reads (N.registers x) E t)
    (hOrder : ∀ s : Fin C.levels, 0 < (E.pk.quad s).group.order)
    {plan : PublicPlan C I} (correct : plan.InstructionsCorrect) (hIns : E.pk.instructions = plan.instructions)
    (next : Fin C.levels) (hNext : next.val = t.val + 1) :
    (A.advance P N E.pk t).Reads ((A.network P E.pk t N).registers x) E next := by
  have preserve := A.network_preserves P E.pk t N
  obtain ⟨first, second⟩ := outgoingRefs_eval A P N E t x hP h hOrder correct hIns next hNext
  exact ⟨fun i => (preserve.registers x (A.tape i)).trans (h.tapes i),
    h.products.widen preserve.bound (preserve.registers x), first, second⟩

end Obfuscation.FE1.PublicWorkNetwork.LevelInput

end
