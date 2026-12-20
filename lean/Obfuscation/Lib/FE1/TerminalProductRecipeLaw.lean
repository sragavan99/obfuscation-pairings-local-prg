module

public import Obfuscation.Lib.FE1.TerminalProductAlignment
public import Obfuscation.Lib.FE1.TerminalProductCanonical
import Obfuscation.Lib.FE1.TerminalLevelKeys

/-!
Outside Lean: Lean's `List.mem_flatMap`, `List.mem_map`, option lookup and
sigma equality laws. Checks that the live symbolic read of each recipe
matches its frozen numerical first- or second-basis entry.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork

variable {k M m roots n : ℕ}

namespace DescentPlan

variable (D : DescentPlan k M m roots n)

def terminalProbeStates (literals : RootLiterals k M m roots) (t : ℕ) (read : PointerRead) :
    (D.levelLayout t).States m :=
  D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))

abbrev TerminalFrozenProductInput (D : DescentPlan k M m roots n)
    (literals : RootLiterals k M m roots) (t : ℕ) (key : TerminalKey) : TerminalProductInput TerminalLiteralTable :=
  (terminalLiteralTable literals, terminalAddressTable D.addresses,
    (D.terminalProductNodes literals t).map TerminalSymbolicNode.rawProductMember, key)

theorem terminalFirstRecipe_value (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ)
    (recipe : (D.levelLayout t).Recipe m) (inList : recipe ∈ (D.levelLayout t).firstRecipes m) :
    ∃ term : TerminalMonomial,
      terminalFirstTerm terminalReadLiteral (TerminalFrozenProductInput D literals t recipe.1) = terminalRawMonomial term ∧
      ∀ read, recipe.2 (D.terminalProbeStates literals t read) = term.value read := by
  let L := D.levelLayout t
  change recipe ∈ L.firstRecipes m at inList
  unfold RealisationLayout.firstRecipes at inList
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp inList
  rcases List.mem_cons.mp hi with he | he
  · subst recipe
    exact ⟨some [], rfl, fun _ => rfl⟩
  · obtain ⟨h, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨y, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨a, _, he⟩ := List.mem_map.mp he
    rw [← he]
    let S := D.terminalProductNode literals hd t i
    let term := S.state.table (literals S.address.root) ⟨S.round, le_rfl⟩ ⟨h, b⟩ y a
    refine ⟨term, ?_, fun read => ?_⟩
    · exact S.terminalFirst_table literals _ i.val (D.terminalProductMember_eq literals hd t i) _ ⟨h, b⟩ y a
    · change (L.state (D.terminalProbeStates literals t read) i).table ⟨L.round i, le_rfl⟩ ⟨h, b⟩ y a = _
      have heval := D.terminalProductNode_eval literals hd t i read
      have hTable := eq_of_heq (State.mk.inj heval).2.2
      exact congrFun (congrFun (congrFun (congrFun hTable ⟨L.round i, le_rfl⟩) ⟨h, b⟩) y) a |>.symm

theorem terminalSecondRecipe_value (literals : RootLiterals k M m roots) (hd : D.direct = false) (t : ℕ)
    (recipe : (D.levelLayout t).Recipe m)
    (inList : recipe ∈ (D.levelLayout t).secondRecipes D.schedule (D.levelAddresses t))
    (easy : omissionKey recipe.1 = false) :
    ∃ term : TerminalMonomial,
      terminalSecondEasyTerm k terminalReadLiteral (TerminalFrozenProductInput D literals t recipe.1) = terminalRawMonomial term ∧
      ∀ read, recipe.2 (D.terminalProbeStates literals t read) = term.value read := by
  let L := D.levelLayout t
  let maps := D.levelAddresses t
  change recipe ∈ L.secondRecipes D.schedule maps at inList
  unfold RealisationLayout.secondRecipes at inList
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp inList
  rcases List.mem_cons.mp hi with he | he
  · subst recipe
    exact ⟨some [], rfl, fun _ => rfl⟩
  · split at he
    · rw [List.mem_append] at he
      rcases he with hDirect | hPrivate
      · obtain ⟨cell, _, he⟩ := List.mem_map.mp hDirect
        rw [← he]
        let S := D.terminalProductNode literals hd t i
        let term := S.state.cellTerm (literals S.address.root) (D.addresses S.address.root) cell
        refine ⟨term, ?_, fun read => ?_⟩
        · exact S.terminalSecond_cell literals _ i.val (D.terminalProductMember_eq literals hd t i) cell
        · change (L.state (D.terminalProbeStates literals t read) i).value (maps i) cell =
            (S.state.cellTerm (literals S.address.root) (D.addresses S.address.root) cell).value read
          refine Eq.trans ?_ (S.state.cellTerm_value (literals S.address.root) (D.addresses S.address.root) cell read).symm
          have heval := D.terminalProductNode_eval literals hd t i read
          have hMult := eq_of_heq (State.mk.inj heval).2.1
          have hTable := eq_of_heq (State.mk.inj heval).2.2
          change (L.state (D.terminalProbeStates literals t read) i).multiplier cell.bucket cell.row *
            (∏ q : Remaining (L.round i),
              (L.state (D.terminalProbeStates literals t read) i).table q cell.bucket cell.column (maps i q.val cell.row.val)) =
            (S.state.eval (literals S.address.root) read).multiplier cell.bucket cell.row *
            (∏ q : Remaining (L.round i),
              (S.state.eval (literals S.address.root) read).table q cell.bucket cell.column (maps i q.val cell.row.val))
          exact congrArg₂ (· * ·) (congrFun (congrFun hMult.symm cell.bucket) cell.row)
            (Finset.prod_congr rfl fun q _ =>
              congrFun (congrFun (congrFun (congrFun hTable.symm q) cell.bucket) cell.column) (maps i q.val cell.row.val))
      · obtain ⟨g, _, he⟩ := List.mem_flatMap.mp hPrivate
        obtain ⟨c, _, he⟩ := List.mem_map.mp he
        rw [← he] at easy
        simp [omissionKey, RealisationLayout.sumKey] at easy
    · obtain ⟨item, _, he⟩ := List.mem_map.mp he
      rw [← he]
      let S := D.terminalProductNode literals hd t i
      let term := S.state.multiplier item.1 item.2
      refine ⟨term, ?_, fun read => ?_⟩
      · exact S.terminalSecond_multiplier literals _ i.val (D.terminalProductMember_eq literals hd t i) _ item.1 item.2
      · change (L.state (D.terminalProbeStates literals t read) i).multiplier item.1 item.2 = _
        have heval := D.terminalProductNode_eval literals hd t i read
        have hMult := eq_of_heq (State.mk.inj heval).2.1
        exact congrFun (congrFun hMult item.1) item.2 |>.symm

end DescentPlan

end Obfuscation.FE1

end
