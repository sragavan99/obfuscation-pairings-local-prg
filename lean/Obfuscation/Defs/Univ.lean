module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

@[expose] public section

namespace Obfuscation

open Turing.MultiTapeTM

/-- `def:univ` pairs a circuit evaluator with a deterministic compiler to its program format. -/
structure def_univ (S n o P : ℕ) where
  evaluator : def_circuit (P + n) o
  program : BoundedCircuit S n o → def_bits P

/-- The evaluator on a compiled program and data agrees with the source circuit. -/
def def_univ.correct {S n o P : ℕ} (U : def_univ S n o P) : Prop :=
  ∀ (C : BoundedCircuit S n o) (x : def_bits n),
    evalCircuit U.evaluator (bitsAppend (U.program C) x) = evalCircuit C.val x

/-- A circuit computes the program from the source code within the declared resource bound. -/
def def_univ.programCircuitBound {S n o P : ℕ} (U : def_univ S n o P) (B : ℕ) : Prop :=
  ∃ comp : def_circuit (codeLength S n o) P,
    circuitSize comp ≤ (S + n + o + 2) ^ B ∧
      ∀ C : BoundedCircuit S n o, evalCircuit comp (def_code C) = U.program C

/-- The public shape for the universal evaluator and its program compiler. -/
abbrev UnivParameters := ℕ × ℕ × ℕ

/-- All universal circuit parameters are supplied in unary. -/
def univParameterEncoding : UnivParameters ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

/-- One polynomial-time machine builds the evaluator, and another computes the program from
the unary shape and padded source code. Agreement is required on well-formed inputs. -/
def UnivUniform {width : ℕ → ℕ}
    (U : ∀ S n o, 0 < S → def_univ S n o (width S)) : Prop :=
  (∃ buildEvaluator : UnivParameters → List Bool,
    ComputableInPolyTime buildEvaluator univParameterEncoding encBits ∧
      ∀ S n o (hS : 0 < S), n + o ≤ S →
        buildEvaluator (S, n, o) = circuitWord (U S n o hS).evaluator) ∧
  (∃ buildProgram : UnivParameters × List Bool → List Bool,
    ComputableInPolyTime buildProgram (encProd univParameterEncoding encBits) encBits ∧
      ∀ S n o (hS : 0 < S) (C : BoundedCircuit S n o),
        buildProgram ((S, n, o), List.ofFn (def_code C)) = List.ofFn ((U S n o hS).program C))

end Obfuscation

end
