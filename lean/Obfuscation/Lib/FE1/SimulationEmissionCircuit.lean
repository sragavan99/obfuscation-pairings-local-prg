module

public import Obfuscation.Lib.FE1.SimulationTape
public import Obfuscation.Lib.FE1.SimulationBitCircuits
import Obfuscation.Proofs.lem_share_correct
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Outside Lean: Mathlib `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`,
`Fin.lastCases_castSucc`, `Matrix.mulVec`, and `CharTwo.neg_eq`.
Checks the one-share simulator's outside emissions, triangular masks and selected-tree parity.
-/

public noncomputable section

namespace Obfuscation.Sharing

open Cslib Cslib.Circuits OpenPower ExpGarbling LocalVariables Routing
open SimulationBits

private def inputReadCircuit {n h XLen : ℕ} (u : Fin (h + 1))
    (read : Fin h × Fin XLen → Fin n) (i : Fin (h + 1)) (j : Fin XLen) : BitCircuit n :=
  Fin.insertNth (α := fun _ => Fin XLen → BitCircuit n) u (fun _ => constant n 0) (fun s k => wire (read (s, k))) i j

private theorem inputReadCircuit_value {n h XLen : ℕ} (u : Fin (h + 1))
    (read : Fin h × Fin XLen → Fin n) (word : def_bits n) (i : Fin (h + 1)) (j : Fin XLen) :
    value (inputReadCircuit u read i j) word =
      Fin.insertNth (α := fun _ => Fin XLen → ZMod 2) u (fun _ => 0)
        (fun s k => bitValue (word (read (s, k)))) i j := by
  induction i using Fin.succAboveCases u <;>
    simp only [inputReadCircuit, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      constant_value, wire_value]

private theorem inputReadCircuit_cost {n h XLen : ℕ} (u : Fin (h + 1))
    (read : Fin h × Fin XLen → Fin n) (i : Fin (h + 1)) (j : Fin XLen) :
    circuitGateCost (inputReadCircuit u read i j) ≤ 1 := by
  induction i using Fin.succAboveCases u <;>
    simp [inputReadCircuit]

private def assignedGlobalBit {h XLen : ℕ} (pos : Fin (h + 1) × Fin XLen) (x : ZMod 2) :
    SharingInputShares XLen (h + 1) := fun s i => if (s, i) = pos then x else 0

private def offTreeBitCircuit {n q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (read : Fin h × Fin XLen → Fin n) (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) : BitCircuit n :=
  let template : Template q ellP W h S₀ := .inl (f, p, v)
  let output := omittedArray u outside
  match templateInputRead data cell template with
  | none => constant n (templateValue data (fun _ _ => 0) output cell template)
  | some pos => readUnary (inputReadCircuit u read pos.1 pos.2)
      (fun bit => templateValue data (assignedGlobalBit pos bit) output cell template)

private theorem offTreeBitCircuit_value {n q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (read : Fin h × Fin XLen → Fin n) (word : def_bits n) (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    value (offTreeBitCircuit data u outside read cell f p v) word =
      sharingOffTree data u (fun s j => bitValue (word (read (s, j)))) outside cell f p v := by
  let T : Template q ellP W h S₀ := .inl (f, p, v)
  let full : SharingInputShares XLen (h + 1) :=
    Fin.insertNth u (fun _ => 0) (fun s k => bitValue (word (read (s, k))))
  let output := omittedArray u outside
  change value (match templateInputRead data cell T with
    | none => constant n (templateValue data (fun _ _ => 0) output cell T)
    | some pos => readUnary (inputReadCircuit u read pos.1 pos.2)
        (fun bit => templateValue data (assignedGlobalBit pos bit) output cell T)) word =
      templateValue data full output cell T
  cases hit : templateInputRead data cell T with
  | none =>
    rw [constant_value]
    exact templateValue_dependsOn_reads data cell T _ full output output (fun _ _ => rfl)
      (fun pos hpos => by rw [hit] at hpos; cases hpos)
  | some pos =>
    rw [readUnary_value, inputReadCircuit_value]
    apply templateValue_dependsOn_reads data cell T _ full output output (fun _ _ => rfl)
    intro pos' hpos
    rw [hit] at hpos
    cases hpos
    simp [assignedGlobalBit, full]

private theorem offTreeBitCircuit_cost {n q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (read : Fin h × Fin XLen → Fin n) (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    circuitGateCost (offTreeBitCircuit data u outside read cell f p v) ≤ 15 := by
  unfold offTreeBitCircuit
  dsimp only
  split
  · simp
  · exact (readUnary_cost _ _).trans (Nat.add_le_add_right (inputReadCircuit_cost u read _ _) _)

private def upperCircuit {n k : ℕ}
    (read : SimUpperPosition k → Fin n) (i j : Fin (k + 1)) : BitCircuit n :=
  if hij : i < j then wire (read ⟨(i, j), hij⟩)
  else constant n (if i = j then 1 else 0)

private theorem upperCircuit_value {n k : ℕ}
    (read : SimUpperPosition k → Fin n) (word : def_bits n) (i j : Fin (k + 1)) :
    value (upperCircuit read i j) word = triangularMaskU (fun r => bitValue (word (read r))) i j := by
  simp only [upperCircuit, triangularMaskU]
  split
  · simp
  · exact constant_value _ _

private theorem upperCircuit_cost {n k : ℕ}
    (read : SimUpperPosition k → Fin n) (i j : Fin (k + 1)) :
    circuitGateCost (upperCircuit read i j) ≤ 1 := by
  unfold upperCircuit
  split <;> simp

private def triangularEntryCircuit {n k : ℕ} (bit : Fin n)
    (upper : SimUpperPosition k → Fin n) (shift : Fin k → Fin n)
    (i : Fin (k + 1)) (j : Fin (k + 2)) : BitCircuit n :=
  let shiftCircuit : Fin (k + 1) → BitCircuit n := Fin.cons (wire bit) (wire ∘ shift)
  Fin.lastCases (sum fun r => times (upperCircuit upper i r) (shiftCircuit r))
    (upperCircuit upper i) j

private theorem triangularEntryCircuit_value {n k : ℕ} (bit : Fin n)
    (upper : SimUpperPosition k → Fin n) (shift : Fin k → Fin n)
    (word : def_bits n) (i : Fin (k + 1)) (j : Fin (k + 2)) :
    value (triangularEntryCircuit bit upper shift i j) word =
      triangularMaskSim (bitValue (word bit)) (fun r => bitValue (word (upper r)))
        (fun r => bitValue (word (shift r))) i j := by
  induction j using Fin.lastCases with
  | last =>
    simp only [triangularEntryCircuit, triangularMaskSim, formulaAugment, Fin.lastCases_last,
      sum_value, times_value, upperCircuit_value, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    induction r using Fin.cases <;> simp [Function.comp_apply]
  | cast j => simp only [triangularEntryCircuit, triangularMaskSim, formulaAugment,
      Fin.lastCases_castSucc, upperCircuit_value]

private theorem triangularEntryCircuit_cost {n k : ℕ} (bit : Fin n)
    (upper : SimUpperPosition k → Fin n) (shift : Fin k → Fin n)
    (i : Fin (k + 1)) (j : Fin (k + 2)) :
    circuitGateCost (triangularEntryCircuit bit upper shift i j) ≤ 1 + (k + 1) * 19 := by
  induction j using Fin.lastCases with
  | last =>
    simp only [triangularEntryCircuit, Fin.lastCases_last]
    simpa only [Fintype.card_fin] using
      (sum_cost _ 4 (fun r : Fin (k + 1) => by
        have hUpper := upperCircuit_cost upper i r
        have hShift : circuitGateCost (Fin.cons (α := fun _ => BitCircuit n) (wire bit) (wire ∘ shift) r) = 0 := by
          induction r using Fin.cases <;> simp [Function.comp_apply]
        rw [times_cost, hShift]
        omega))
  | cast j =>
    simp only [triangularEntryCircuit, Fin.lastCases_castSucc]
    exact (upperCircuit_cost _ _ _).trans (Nat.le_add_right ..)

private def connectorCircuit {n k h j : ℕ} (u : Fin (h + 1))
    (pads : TreeEdge (connectorLeafCount k h j) → Fin n) (v : ScalarVertex k h j) : BitCircuit n :=
  sum fun edge =>
    let endpoints := connectorEdgeEnds (n := k) (j := j) u edge
    plus (if endpoints.1 = v then wire (pads edge) else constant n 0)
      (if endpoints.2 = v then wire (pads edge) else constant n 0)

private theorem connectorCircuit_value {n k h j : ℕ} (u : Fin (h + 1))
    (pads : TreeEdge (connectorLeafCount k h j) → Fin n) (v : ScalarVertex k h j)
    (word : def_bits n) :
    value (connectorCircuit u pads v) word = connectorIncidence u (fun e => bitValue (word (pads e))) v := by
  simp only [connectorCircuit, sum_value, plus_value, connectorIncidence, incidence]
  apply Finset.sum_congr rfl
  intro edge _
  congr 1 <;> split <;> simp

private theorem connectorCircuit_cost {n k h j : ℕ} (u : Fin (h + 1))
    (pads : TreeEdge (connectorLeafCount k h j) → Fin n) (v : ScalarVertex k h j) :
    circuitGateCost (connectorCircuit u pads v) ≤ 1 + Fintype.card (TreeEdge (connectorLeafCount k h j)) * 32 := by
  apply sum_cost _ 17
  intro edge
  calc
    _ ≤ _ := plus_cost _ _
    _ ≤ _ := by
      have h (endpoint : ScalarVertex k h j) :
          circuitGateCost (if endpoint = v then wire (pads edge) else constant n 0) ≤ 1 := by
        split <;> simp
      exact Nat.add_le_add_right (Nat.add_le_add (h _) (h _)) 15

/-- One Boolean output of the simulator. The transcript wires carry the replacement
integer bits and the tape wires carry the outside shares, masks and edge bits. -/
def simEmissionCircuit {n q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimEmissionCoordinate (M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) h (JLoc q ellP W) XLen → Fin n)
    (transcript : SharingCell (M q) → Fin (encodedBitCount q ellP W (h + 1)) → Fin n)
    (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) : BitCircuit n :=
  let off := offTreeBitCircuit data u outside (tape ∘ .inl) cell f p
  let nonTree := fun w => if inTree u w then constant n 0 else off w
  let entry := triangularEntryCircuit (transcript cell f)
    (fun r => tape (.inr (.inl (cell, f, .inl r)))) (fun r => tape (.inr (.inl (cell, f, .inr r)))) p.1 p.2
  let anchor := if v = treeAnchor _ _ u then plus entry (sum nonTree) else constant n 0
  let edges := connectorCircuit u (fun edge => tape (.inr (.inr (f, p, edge, cell.2, cell.1)))) v
  plus (plus (nonTree v) anchor) edges

theorem simEmissionCircuit_value {n q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimEmissionCoordinate (M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) h (JLoc q ellP W) XLen → Fin n)
    (transcript : SharingCell (M q) → Fin (encodedBitCount q ellP W (h + 1)) → Fin n)
    (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W))
    (word : def_bits n) (opened : OpeningIndex q ellP → ℕ)
    (htranscript : ∀ c i, bitValue (word (transcript c i)) = openingTranscript (W := W) (h := h) opened c i) :
    value (simEmissionCircuit data u outside tape transcript cell f p v) word =
      simEmissionFromTape data u outside opened (word ∘ tape) cell f p v := by
  let off := offTreeBitCircuit data u outside (tape ∘ .inl) cell f p
  have hoff (j : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
      value (if inTree u j then constant n 0 else off j) word =
        if inTree u j then 0
        else sharingOffTree data u (fun s k => bitValue (word (tape (.inl (s, k))))) outside cell f p j := by
    split
    · exact constant_value _ _
    · exact offTreeBitCircuit_value ..
  simp only [simEmissionCircuit, simEmissionFromTape, sharingFillTree, treeCenter, plus_value,
    connectorCircuit_value, Function.comp_apply]
  have hs (v' : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) := hoff v'
  dsimp only [off] at hs
  rw [hs]
  congr 1
  congr 1
  split
  · rw [plus_value, triangularEntryCircuit_value, htranscript, sum_value]
    simp only [hs, sub_eq_add_neg, CharTwo.neg_eq]
  · exact constant_value _ _

/-- A polynomial count in the local shape parameters, accounting for all reads at the anchor. -/
theorem simEmissionCircuit_cost {n q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimEmissionCoordinate (M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) h (JLoc q ellP W) XLen → Fin n)
    (transcript : SharingCell (M q) → Fin (encodedBitCount q ellP W (h + 1)) → Fin n)
    (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    circuitGateCost (simEmissionCircuit data u outside tape transcript cell f p v) ≤
      64 + (formulaPaddingIndex S₀ + 1) * 19 +
      Fintype.card (ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) * 30 +
      Fintype.card (TreeEdge (connectorLeafCount (formulaPaddingIndex S₀) h (JLoc q ellP W))) * 32 := by
  let nontree (j : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :=
    if inTree u j then constant n 0 else offTreeBitCircuit data u outside (tape ∘ .inl) cell f p j
  have hOff (j : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
      circuitGateCost (nontree j) ≤ 15 := by
    unfold nontree
    split
    · simp
    · exact offTreeBitCircuit_cost ..
  have hSum := sum_cost nontree 15 hOff
  let upper : SimUpperPosition (formulaPaddingIndex S₀) → Fin n :=
    fun r => tape (.inr (.inl (cell, f, .inl r)))
  let shift : Fin (formulaPaddingIndex S₀) → Fin n :=
    fun r => tape (.inr (.inl (cell, f, .inr r)))
  let entry := triangularEntryCircuit (transcript cell f) upper shift p.1 p.2
  have hEntry := triangularEntryCircuit_cost (transcript cell f) upper shift p.1 p.2
  change circuitGateCost entry ≤ _ at hEntry
  have hAnchor : circuitGateCost (if v = treeAnchor _ _ u then plus entry (sum nontree) else constant n 0) ≤
      17 + (formulaPaddingIndex S₀ + 1) * 19 +
        Fintype.card (ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) * 30 := by
    split
    · exact (plus_cost _ _).trans (by omega)
    · rw [constant_cost]
      omega
  let edges := fun edge => tape (.inr (.inr (f, p, edge, cell.2, cell.1)))
  let anchor := if v = treeAnchor _ _ u then plus entry (sum nontree) else constant n 0
  change circuitGateCost (plus (plus (nontree v) anchor) (connectorCircuit u edges v)) ≤ _
  have hEdge := connectorCircuit_cost u edges v
  have hFirst := (plus_cost (nontree v) anchor).trans
    (Nat.add_le_add_right (Nat.add_le_add (hOff v) hAnchor) 15)
  exact (plus_cost _ _).trans ((Nat.add_le_add_right (Nat.add_le_add hFirst hEdge) 15).trans (by omega))

end Obfuscation.Sharing

end
