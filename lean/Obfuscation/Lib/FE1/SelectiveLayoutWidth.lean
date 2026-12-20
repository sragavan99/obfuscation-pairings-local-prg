module

public import Obfuscation.Defs.FE1.SchemeWords
import Obfuscation.Lib.Routing.Shape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Ring

/-!
Checks the contribution of the serialized routing layout to the native FE view.
Outside Lean: cslib’s `length_encProd` and `length_delimit`,
cslib-frontier's `length_encList_le_mul`, `length_encNat_le_log2`, and `encBits`,
and Mathlib's natural power and logarithm bounds.
-/

@[expose] public section

namespace Obfuscation.FE1

open Routing Cslib.Encoding Turing.MultiTapeTM

private theorem encNat_length_le_succ {i n : ℕ} (h : i ≤ n) :
    (encNat i).length ≤ n + 1 :=
  (length_encNat_le_log2 h).trans (Nat.add_le_add_right (Nat.log2_le_self n) _)

private theorem layoutCellWord_length_le {q N : ℕ} (hq : 0 < q) (v : Position q)
    (cell : Cell N v) : cell.word.length ≤ 300 + N := by
  cases cell with
  | zero => change 2 ≤ 300 + N; omega
  | const b => change 3 ≤ 300 + N; omega
  | input i =>
    simp only [Cell.word, List.length_append, List.length_cons, List.length_nil]
    have hi := encNat_length_le_succ i.isLt.le
    omega
  | gate g =>
    let args := List.ofFn fun i => (g.inputs i).val
    let table := (List.range (2 ^ g.arity)).map fun r => g.table (fun i => r.testBit i.val)
    have hArgs : (encList encNat args).length ≤ 6 * (2 * 7 + 1) := by
      apply length_encList_le_mul _ (by simpa only [args, List.length_ofFn] using g.arity_le)
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact encNat_length_le_succ ((g.inputs i).isLt.le.trans (degree_table hq v).2.2.1)
    have hTable : table.length ≤ 2 ^ 6 := by
      simpa only [table, List.length_map, List.length_range] using
        Nat.pow_le_pow_right (by decide : 0 < 2) g.arity_le
    simp only [Cell.word, List.length_append, List.length_cons, List.length_nil]
    change 2 + (encGateData (args, table)).length ≤ 300 + N
    rw [encGateData, length_encProd]
    change 2 + (2 * (encList encNat args).length + 1 + table.length) ≤ 300 + N
    omega

/-- Worst-case frame length over every layout on the public grid. -/
theorem keyLayoutFrame_length_le {C : Configuration} {I : Instance} {o : ℕ}
    (hq : 0 < C.gridLog I) (key : FunctionalKey C I o) :
    let cells := D (C.gridLog I) * siteCount (C.gridLog I)
    key.layoutFrame.length ≤
      4 * (cells * (601 + 2 * I.messageWidth)) + 2 * ((o + 1) * (2 * cells + 3)) +
        4 * o + 9 := by
  let cells := D (C.gridLog I) * siteCount (C.gridLog I)
  have hCells : (encList Turing.MultiTapeTM.encBits ((positions (C.gridLog I)).map fun v => (key.layout.cell v).word)).length ≤
      cells * (601 + 2 * I.messageWidth) := by
    have h := length_encList_le_mul (b := 300 + I.messageWidth) Turing.MultiTapeTM.encBits
      (by simp only [List.length_map, positions_length, cells, le_refl])
      (l := (positions (C.gridLog I)).map fun v => (key.layout.cell v).word) (n := cells)
      (fun a ha => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
        exact layoutCellWord_length_le hq v (key.layout.cell v))
    refine h.trans_eq ?_
    ring
  have ho : routedArity o ≤ o + 1 := by cases o <;> simp [routedArity]
  have hOut : (encList encNat (List.ofFn fun i => (key.layout.output i).number.val)).length ≤
      (o + 1) * (2 * cells + 3) := by
    have h := length_encList_le_mul (b := cells + 1) encNat
      (by simpa only [List.length_ofFn] using ho)
      (l := List.ofFn fun i => (key.layout.output i).number.val) (n := o + 1)
      (fun a ha => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact encNat_length_le_succ (key.layout.output i).number.isLt.le)
    refine h.trans_eq ?_
    ring
  have hArity : (encNat o).length ≤ o + 1 := encNat_length_le_succ le_rfl
  dsimp only [cells] at hCells hOut
  unfold FunctionalKey.layoutFrame keyLayoutWord WordParser.natWord layoutWord
  simp only [length_delimit, List.length_append, length_encProd]
  omega

end Obfuscation.FE1

end
