module

public import Obfuscation.Lib.FE1.TerminalQuadCircuit

/-!
Outside Lean: Lean's dependent finite append and ordinal casts.
Checks the identification between padding a simulator result and padding
its payload while preserving the leading success bit.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

theorem terminalPadWord_nested {w u m : ℕ} (fits : w ≤ u) (word : def_bits w) :
    terminalPadWord (m := m) (terminalPadWord (m := u) word) = terminalPadWord word := by
  funext i
  by_cases hi : i.val < u
  · simp only [terminalPadWord, dite_eq_left hi]
  · have hw : ¬i.val < w := fun hw => hi (hw.trans_le fits)
    simp only [terminalPadWord, dite_eq_right hi, dite_eq_right hw]

theorem terminalPadWord_encodeQuadResult {w m : ℕ} (result : Option (def_bits w)) :
    terminalPadWord (m := 1 + m) (encodeQuadSimulatorResult result) =
      encodeQuadSimulatorResult (result.map (terminalPadWord (m := m))) := by
  cases result with
  | none =>
      funext i
      simp only [Option.map_none, encodeQuadSimulatorResult, terminalPadWord]
      split <;> rfl
  | some word =>
      funext i
      refine Fin.addCases (m := 1) (n := m) (fun j => ?_) (fun j => ?_) i
      · have hj : j.val < 1 + w := j.isLt.trans_le (Nat.le_add_right _ _)
        simp only [Option.map_some, terminalPadWord, Fin.val_castAdd, dite_eq_left hj, encodeQuadSimulatorResult]
        exact (Fin.append_left (fun _ : Fin 1 => true) word j).trans
          (Fin.append_left (fun _ : Fin 1 => true) (terminalPadWord word) j).symm
      · by_cases hj : j.val < w
        · have h : 1 + j.val < 1 + w := Nat.add_lt_add_left hj 1
          simp only [Option.map_some, encodeQuadSimulatorResult, terminalPadWord, Fin.val_natAdd, dite_eq_left h,
            dite_eq_left hj, bitsAppend, Fin.append_right]
          exact Fin.append_right (fun _ : Fin 1 => true) word ⟨j.val, hj⟩
        · have h : ¬1 + j.val < 1 + w := by omega
          simp only [Option.map_some, encodeQuadSimulatorResult, terminalPadWord, Fin.val_natAdd, dite_eq_right h,
            dite_eq_right hj, bitsAppend, Fin.append_right]

end Obfuscation.FE1

end
