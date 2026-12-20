module

public import Obfuscation.Defs.Univ

namespace Obfuscation.Sanity

open Cslib.Circuits

private def oneInputWire : BoundedCircuit 3 1 1 :=
  ⟨Circuit.id Boolean.signature 1, by decide⟩

private theorem zeroGateOneInput (C : BoundedCircuit 3 1 1) (x : def_bits 1) :
    evalCircuit C.val x = x := by
  obtain ⟨⟨p, out⟩, hg⟩ := C
  rename_i g
  change 1 + 1 + g + 1 + _ ≤ 3 at hg
  have hz : g = 0 := by omega
  subst g
  cases p
  funext i
  cases ho : out i with
  | input j =>
    have eq : j = i := Subsingleton.elim j i
    subst j
    change Program.empty.trace Boolean.interpretation x (out i) = x i
    rw [ho]
    rfl
  | gate j => exact Fin.elim0 j

-- def:univ. With a single input wire and no gates, the evaluator forwards the data bit.
private def zeroGateUniversal : def_univ 3 1 1 1 where
  evaluator := Circuit.wiring Boolean.signature (fun i => Fin.natAdd 1 i)
  program := fun _ _ => false

example : zeroGateUniversal.correct := by
  intro C x
  rw [zeroGateOneInput C x]
  funext i
  exact Fin.append_right _ _ i

example : evalCircuit zeroGateUniversal.evaluator
    (bitsAppend (zeroGateUniversal.program oneInputWire) (fun _ => true)) 0 = true := by decide

-- A one-gate compiler prints the program within the size bound.
example : zeroGateUniversal.programCircuitBound 4 :=
  ⟨constBitCircuit _ false, by decide, fun _ => rfl⟩

-- A constant evaluator cannot handle even the sole projection at this shape.
example : ¬∃ U : def_univ 3 1 1 1, U.correct ∧ U.evaluator = constBitCircuit 2 true := by
  rintro ⟨U, correct, hU⟩
  have h := congrFun (correct oneInputWire (fun _ => false)) 0
  rw [hU] at h
  change true = false at h
  cases h

end Obfuscation.Sanity
