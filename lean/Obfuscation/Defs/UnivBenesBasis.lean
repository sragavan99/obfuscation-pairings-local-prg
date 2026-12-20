module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

/-- One row of a binary truth table, as a function of the second input. -/
def unaryRow : Bool → Bool → def_circuit 2 1
  | false, false => constBitCircuit 2 false
  | false, true => Circuit.wiring Boolean.signature (fun _ => 1)
  | true, false => Circuit.oneGate Boolean.Op.not (fun _ => 1)
  | true, true => constBitCircuit 2 true

private theorem eval_unaryRow (low high : Bool) (x : def_bits 2) :
    evalCircuit (unaryRow low high) x 0 = if x 1 then high else low := by
  cases low <;> cases high <;> cases h : x 1 <;>
    first | rfl | simp [evalCircuit, unaryRow, Boolean.interpretation, h]

private theorem size_unaryRow (low high : Bool) : (unaryRow low high).size ≤ 1 := by
  cases low <;> cases high <;> decide

/-- A binary function uses its first input to select one of the two unary rows. -/
def binaryOp (f : def_bits 2 → Bool) : def_circuit 2 1 :=
  let high := unaryRow (f ![true, false]) (f ![true, true])
  let low := unaryRow (f ![false, false]) (f ![false, true])
  (Boolean.muxCircuit 1).comp ((Circuit.wiring Boolean.signature (fun _ : Fin 1 => 0)).append
    (high.append low))

def b2Op : (op : (fullSignature 2 Bool).Op) →
    def_circuit ((fullSignature 2 Bool).Arity op) 1
  | .con bit => constBitCircuit 0 bit
  | .fn f => binaryOp f

private theorem eval_b2Op (op : (fullSignature 2 Bool).Op) :
    (b2Op op).Computes Boolean.interpretation (single (fullInterpretation op)) := by
  cases op with
  | con bit => intro x; rfl
  | fn f =>
    change ∀ x : def_bits 2, evalCircuit (binaryOp f) x = fun _ => f x
    intro x
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hx : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    simp only [binaryOp, evalCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      Function.comp_def]
    rw [Boolean.eval_muxCircuit]
    cases h₀ : x 0 <;> cases h₁ : x 1 <;>
      simp [h₀, h₁, eval_unaryRow, show f x = f ![x 0, x 1] from congrArg f hx]

private theorem size_b2Op (op : (fullSignature 2 Bool).Op) : (b2Op op).size ≤ 6 := by
  cases op with
  | con bit => cases bit <;> decide
  | fn f =>
    have high := size_unaryRow (f ![true, false]) (f ![true, true])
    have low := size_unaryRow (f ![false, false]) (f ![false, true])
    simp [b2Op, binaryOp]
    omega

/-- Translate a circuit over the full binary basis into the project's De Morgan basis. -/
def convertB2 {n o : ℕ} (C : Circuit (fullSignature 2 Bool) n o) : def_circuit n o :=
  ⟨C.program.simulateProgram b2Op, C.program.simulateRenaming b2Op ∘ C.outputs⟩

theorem eval_convertB2 {n o : ℕ} (C : Circuit (fullSignature 2 Bool) n o) (x : def_bits n) :
    evalCircuit (convertB2 C) x = C.eval fullInterpretation x :=
  congrArg (· ∘ C.outputs) (C.program.trace_simulate b2Op eval_b2Op x)

theorem size_convertB2 {n o : ℕ} (C : Circuit (fullSignature 2 Bool) n o) :
    (convertB2 C).size ≤ 6 * C.size := by
  change C.program.cost (fun op => (b2Op op).size) ≤ 6 * C.size
  simpa only [Program.cost_const] using C.program.cost_mono size_b2Op

end Obfuscation.Universal

end
