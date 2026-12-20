module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import Cslib.Probability.PMF

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Crypto
open scoped NNReal

/-- `def:bits` carries finite laws represented by probability mass functions. -/
abbrev BitLaw (m : ℕ) := PMF (def_bits m)

/-- Independent fair bits as a law of known width. -/
def uniformBits (m : ℕ) : BitLaw m :=
  Cslib.Probability.PMF.uniformOfFintype _

/-- `def:test` bounds the size of a deterministic single-output circuit. -/
def def_test {m : ℕ} (t : ℕ) (D : def_circuit m 1) : Prop :=
  circuitSize D ≤ t

/-- The Boolean law of running a test on a draw from a fixed-length input law. -/
def testGame {m : ℕ} (D : def_circuit m 1) (X : BitLaw m) : Game :=
  X.map fun x => evalCircuit D x 0

theorem def_test_isCircuitTest {m t : ℕ} {D : def_circuit m 1} (ht : def_test t D) :
    PRG.IsCircuitTest t (fun x => PMF.pure (evalCircuit D x 0)) :=
  (PRG.isCircuitTest_iff_exists_circuit _).mpr ⟨D, (gateCount_le_circuitSize D).trans ht, rfl⟩

theorem isCircuitTest_exists_def_test {m g : ℕ} {A : Cslib.BitString m → PMF Bool}
    (h : PRG.IsCircuitTest g A) :
    ∃ D : def_circuit m 1, def_test (m + 2 + 3 * g) D ∧
      A = fun x => PMF.pure (evalCircuit D x 0) := by
  obtain ⟨D, hD, rfl⟩ := (PRG.isCircuitTest_iff_exists_circuit A).mp h
  exact ⟨D, circuitSize_le_of_gateCount D hD, rfl⟩

/-- `def:adv` is the absolute gap between the two Boolean acceptance probabilities. -/
def def_adv {m : ℕ} (D : def_circuit m 1) (X Y : BitLaw m) : ℝ≥0 :=
  Game.advantage (testGame D X) (testGame D Y)

/-- `def:indist` bounds every deterministic circuit test of size at most `t` by `eps`. -/
def def_indist {m : ℕ} (t : ℕ) (eps : ℝ≥0) (X Y : BitLaw m) : Prop :=
  ∀ D : def_circuit m 1, def_test t D → def_adv D X Y ≤ eps

/-- The single-parameter specialization of cslib-frontier's concrete game relation. -/
theorem indist_iff_within {m t : ℕ} {eps : ℝ≥0} {X Y : BitLaw m} :
    def_indist t eps X Y ↔
      Game.IndistinguishableWithin (fun D _ => testGame D X) (fun D _ => testGame D Y)
        (fun _ (_ : Unit) D => def_test t D) (fun _ _ => eps) :=
  ⟨fun h _ _ => h, fun h => h 0 ()⟩

/-- `def:algo` is a deterministic circuit on an input and a separate tape of fair bits. -/
structure def_algo (n o : ℕ) where
  /-- Tape length. -/
  coins : ℕ
  /-- The deterministic circuit on data and tape inputs. -/
  circuit : def_circuit (n + coins) o

namespace def_algo

variable {n o : ℕ}

/-- Evaluate on one particular tape. -/
def run (A : def_algo n o) (x : def_bits n) (r : def_bits A.coins) : def_bits o :=
  evalCircuit A.circuit (bitsAppend x r)

/-- Draw an independent uniform tape and evaluate. -/
def law (A : def_algo n o) (x : def_bits n) : BitLaw o :=
  (uniformBits A.coins).map (A.run x)

end def_algo

/-- A family of algorithms with an explicit size bound as a function of the parameters. -/
structure AlgoFamily (Param : Type) (inputs outputs : Param → ℕ) where
  algorithm : (p : Param) → def_algo (inputs p) (outputs p)
  sizeBound : Param → ℕ
  withinBound : ∀ p, circuitSize (algorithm p).circuit ≤ sizeBound p

/-- Fix the auxiliary draw, then process a draw from its corresponding law. -/
def processMixture {α : Type} {n o : ℕ} (Z : PMF α) (X : α → BitLaw n)
    (P : α → def_circuit n o) : BitLaw o :=
  Z.bind fun z => (X z).map (evalCircuit (P z))

/-- The law given one admissible pair and first-stage state. -/
def fixedStageView {AdmissiblePair : Type} {a m : ℕ}
    (view : AdmissiblePair → Bool → BitLaw m) (pair : AdmissiblePair)
    (state : def_bits a) (b : Bool) : BitLaw (a + m) :=
  (view pair b).map (bitsAppend state)

/-- Draw the first-stage pair and state before sampling the challenge. -/
def twoStageView {AdmissiblePair : Type} {a m : ℕ}
    (stage : PMF (AdmissiblePair × def_bits a))
    (view : AdmissiblePair → Bool → BitLaw m) (b : Bool) : BitLaw (a + m) :=
  stage.bind fun output => fixedStageView view output.1 output.2 b

end Obfuscation

end
