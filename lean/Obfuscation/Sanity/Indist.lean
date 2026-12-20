module

public import Obfuscation.Defs.Indist

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto
open scoped ENNReal

private def wireTest : def_circuit 1 1 := Circuit.id Boolean.signature 1

private noncomputable def point (b : Bool) : BitLaw 1 := PMF.pure (fun _ => b)

-- A fair one-bit tape puts half its mass on each value.
example (v : def_bits 1) : uniformBits 1 v = (1 / 2 : ℝ≥0∞) := by
  simp [uniformBits, Cslib.Probability.PMF.uniformOfFintype_apply, def_bits, Cslib.BitString]

-- def:test. A projection costs two ports and their wire.
example : def_test 3 wireTest := by
  change circuitSize wireTest ≤ 3
  decide

-- Constants are charged along with their unused input ports.
example : ¬def_test 3 (constBitCircuit 1 true) := by
  change ¬(circuitSize (constBitCircuit 1 true) ≤ 3)
  decide

-- def:adv. Identical views have zero advantage.
example : def_adv wireTest (point false) (point false) = 0 :=
  Game.advantage_self _

-- Reversing the laws does not make a separating test's gap negative.
example : def_adv wireTest (point false) (point true) = 1 := by
  rw [def_adv, Game.advantage_comm]
  change Game.advantage ((PMF.pure (fun _ : Fin 1 => true)).map _)
    ((PMF.pure (fun _ : Fin 1 => false)).map _) = 1
  rw [PMF.pure_map, PMF.pure_map]
  change Game.advantage (PMF.pure true) (PMF.pure false) = 1
  simp [Game.advantage_pure_false, Game.succProbability]

-- def:indist. Every test has zero gap between identical views.
example : def_indist 3 0 (point false) (point false) := by
  intro D _
  exact le_of_eq (Game.advantage_self (testGame D _))

-- The relation includes size-three projections.
example : ¬def_indist 3 0 (point true) (point false) := by
  intro h
  have hh := h wireTest (by change circuitSize wireTest ≤ 3; decide)
  have hgap : def_adv wireTest (point true) (point false) = 1 := by
    unfold def_adv testGame point
    rw [PMF.pure_map, PMF.pure_map]
    change Game.advantage (PMF.pure true) (PMF.pure false) = 1
    simp [Game.advantage_pure_false, Game.succProbability]
  rw [hgap] at hh
  exact not_le_of_gt zero_lt_one hh

private def coinReader : def_algo 1 1 :=
  ⟨1, Circuit.wiring Boolean.signature (fun _ => 1)⟩

-- def:algo. The second circuit input is the first coin.
example : coinReader.run (fun _ => false) (fun _ => true) 0 = true := by decide

-- Using the data input in place of the tape changes the answer.
example : coinReader.run (fun _ => true) (fun _ => false) 0 ≠ true := by decide

-- Reading the uniform tape directly gives the uniform one-bit law.
example : coinReader.law (fun _ => false) = uniformBits 1 := by
  have readsTape : coinReader.run (fun _ => false) = id := by
    funext tape i
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  change (uniformBits 1).map (coinReader.run (fun _ => false)) = uniformBits 1
  rw [readsTape]
  exact PMF.map_id _

end Obfuscation.Sanity
