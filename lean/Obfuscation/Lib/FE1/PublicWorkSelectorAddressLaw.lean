module

public import Obfuscation.Lib.FE1.PublicWorkLevelPrinter

/-!
Checks agreement of the raw selector addresses with the typed level
addresses for tape, old row and omitted quadratic words.
Outside Lean: Lean's `List.getElem_idxOf`, `List.getElem_map`,
`finProdFinEquiv_apply_val`, and finite register cast laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

open Cslib Cslib.Circuits SelectorNetwork Network

variable {α : Type} {S : RawLevelSource α} {C : Configuration} {I : Instance}

theorem selectorColumn_eq {t : ℕ} {q : S.SelectorContext C t}
    (g : Fin ((S.selectors C t q.1).get q.2).grids) (m : Fin ((S.selectors C t q.1).get q.2).matchings) :
    S.selectorColumn C t q (finProdFinEquiv (g, m)).val = ((S.selectors C t q.1).get q.2).position g m := by
  let p : RawSelectorContext (fun a => C.matrixSide (S.I a)) (S.selectorList C t) := q
  have raw := congrArg (fun T : SelectionInstructions => T.omissions) (selectorFromRaw_at p)
  change ((S.selectors C t q.1).get q.2).omissions =
    ((S.selectorList C t q.1).getD q.2.val ([], [])).2.toArray at raw
  simp only [selectorColumn, finProdFinEquiv_apply_val, SelectionInstructions.position, raw,
    List.getD_eq_getElem?_getD, List.getElem?_toArray, Nat.mul_comm, Nat.add_comm]

private theorem omitted_at_rank {u v n : ℕ}
    (Q : Quadratic.Input C.pairing (C.groupIndex I) u v n) {j : ℕ}
    (h : (Q.omitted.map Fin.val).idxOf j < Q.omitted.length) :
    (Q.omitted.get ⟨(Q.omitted.map Fin.val).idxOf j, h⟩).val = j := by
  have h' : (Q.omitted.map Fin.val).idxOf j < (Q.omitted.map Fin.val).length := by simpa only [List.length_map] using h
  simpa only [List.getElem_map, List.get_eq_getElem] using List.getElem_idxOf h'

variable {n : ℕ} {A : LevelInput C I n} {P : LevelPrograms} {pk : PublicKey C I}
  {t : Fin C.levels} {a : α}

theorem selectorTape_eq {q : S.SelectorContext C t.val} (hArg : q.1 = a) (T : SelectionInstructions)
    (hTape : ∀ j, S.tape (a, j) = (A.tape j).val) (j : ℕ) :
    (S.selectorAddresses C t.val).tape (q, j) = ((A.selectorInputs P pk t T).tape j).val := by
  change S.tape (q.1, j) = (A.quadOriginalWire P pk t (A.tape j)).val
  rw [hArg, hTape]
  rfl

theorem selectorRow_eq {q : S.SelectorContext C t.val} (hArg : q.1 = a) (T : SelectionInstructions)
    (hWidth : S.width a = n) (hInst : S.I a = I)
    (i : Fin 2) (b : Fin (C.pairing.scalarLength (C.groupIndex I))) :
    (S.selectorAddresses C t.val).row i (q, b.val) = ((A.selectorInputs P pk t T).row i b).val := by
  change S.rowOrigin C q.1 1 i.val + b.val =
    ((A.quadInput P pk t).fromInput ((A.quadInput P pk t).rows 1 i b)).val
  rw [hArg, rowOrigin, scalarWidth, hWidth, hInst]
  simp only [LevelInput.quadInput, Quadratic.Input.fromInput, val_batchInputWire, rowWire,
    val_batchOutputWire, rowOrdinal_val]
  rfl

theorem selectorBaseOne_eq (q : S.SelectorContext C t.val) (hArg : q.1 = a)
    (hQuad : S.quad C t.val a = (A.quadInput P pk t).rawJobInput (nativeQuadKeyInput pk t))
    (hOff : S.off a = A.product.off.val)
    (p : Fin ((S.selectors C t.val q.1).get q.2).grids × Fin ((S.selectors C t.val q.1).get q.2).matchings)
    (i : Fin 2) (b : Fin (C.pairing.elementLength .one (C.groupIndex I))) :
    (S.selectorAddresses C t.val).baseOne i (q, (finProdFinEquiv p).val, b.val) =
      (((A.selectorInputs P pk t ((S.selectors C t.val q.1).get q.2)).baseOne p i) b).val := by
  let T := (S.selectors C t.val q.1).get q.2
  let Q := A.quadInput P pk t
  let j := T.position p.1 p.2
  have hc : S.selectorColumn C t.val q (finProdFinEquiv p).val = j := S.selectorColumn_eq p.1 p.2
  change (if S.omittedRank C t.val q.1 (S.selectorColumn C t.val q (finProdFinEquiv p).val) <
      quadOmittedCount (S.quad C t.val q.1) then
        rawQuadBaseOneAddress C (S.quad C t.val q.1) i.val (S.selectorColumn C t.val q (finProdFinEquiv p).val) b.val
      else S.off q.1) =
    (((LevelInput.omittedRank? Q j).map fun k => Q.baseOneOut i k b).getD
      (A.quadOriginalWire P pk t A.product.off)).val
  rw [hc, omittedRank, hArg, hQuad]
  change (if (Q.omitted.map Fin.val).idxOf j < (Q.omitted.map Fin.val).length then
      rawQuadBaseOneAddress C (Q.rawJobInput (nativeQuadKeyInput pk t)) i.val j b.val else S.off a) = _
  simp only [List.length_map, LevelInput.omittedRank?]
  split
  · rename_i h
    rw [Option.map_some, Option.getD_some]
    let k : Fin Q.omitted.length := ⟨(Q.omitted.map Fin.val).idxOf j, h⟩
    have hCol : (Q.omitted.get k).val = j := omitted_at_rank Q h
    change rawQuadBaseOneAddress C (Q.rawJobInput (nativeQuadKeyInput pk t)) i.val j b.val = (Q.baseOneOut i k b).val
    rw [← hCol]
    exact Q.rawQuadBaseOneAddress_eq C (nativeQuadKeyInput pk t) i k b
  · rw [Option.map_none, Option.getD_none, hOff]
    rfl

theorem selectorBaseTwo_eq (q : S.SelectorContext C t.val) (hArg : q.1 = a)
    (hQuad : S.quad C t.val a = (A.quadInput P pk t).rawJobInput (nativeQuadKeyInput pk t))
    (hOff : S.off a = A.product.off.val)
    (p : Fin ((S.selectors C t.val q.1).get q.2).grids × Fin ((S.selectors C t.val q.1).get q.2).matchings)
    (b : Fin (C.pairing.elementLength .two (C.groupIndex I))) :
    (S.selectorAddresses C t.val).baseTwo (q, (finProdFinEquiv p).val, b.val) =
      (((A.selectorInputs P pk t ((S.selectors C t.val q.1).get q.2)).baseTwo p) b).val := by
  let T := (S.selectors C t.val q.1).get q.2
  let Q := A.quadInput P pk t
  let j := T.position p.1 p.2
  have hc : S.selectorColumn C t.val q (finProdFinEquiv p).val = j := S.selectorColumn_eq p.1 p.2
  change (if S.omittedRank C t.val q.1 (S.selectorColumn C t.val q (finProdFinEquiv p).val) <
      quadOmittedCount (S.quad C t.val q.1) then
        rawQuadBaseTwoAddress C (S.quad C t.val q.1) (S.selectorColumn C t.val q (finProdFinEquiv p).val) b.val
      else S.off q.1) =
    (((LevelInput.omittedRank? Q j).map fun k => Q.baseTwoOut k b).getD
      (A.quadOriginalWire P pk t A.product.off)).val
  rw [hc, omittedRank, hArg, hQuad]
  change (if (Q.omitted.map Fin.val).idxOf j < (Q.omitted.map Fin.val).length then
      rawQuadBaseTwoAddress C (Q.rawJobInput (nativeQuadKeyInput pk t)) j b.val else S.off a) = _
  simp only [List.length_map, LevelInput.omittedRank?]
  split
  · rename_i h
    rw [Option.map_some, Option.getD_some]
    let k : Fin Q.omitted.length := ⟨(Q.omitted.map Fin.val).idxOf j, h⟩
    have hCol : (Q.omitted.get k).val = j := omitted_at_rank Q h
    change rawQuadBaseTwoAddress C (Q.rawJobInput (nativeQuadKeyInput pk t)) j b.val = (Q.baseTwoOut k b).val
    rw [← hCol]
    exact Q.rawQuadBaseTwoAddress_eq C (nativeQuadKeyInput pk t) k b
  · rw [Option.map_none, Option.getD_none, hOff]
    rfl

end Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

end
