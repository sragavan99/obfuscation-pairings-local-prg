module

public import Obfuscation.Defs.Primitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-! The compiler's length-doubling generator with sampled public wiring. -/

@[expose] public section

namespace Obfuscation

open Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

/-- `def:gen` gives a wiring sampler and a step circuit on that wiring and a private seed.
`GenBounded` specifies the admissible seed lengths and resource bounds. -/
structure def_gen (k : ℕ) where
  wiringWidth : ℕ
  sampleWiring : def_algo 0 wiringWidth
  step : def_circuit (wiringWidth + k) (2 * k)

/-- The generator algorithms indexed by seed length. -/
abbrev GenFamily := (k : ℕ) → def_gen k

/-- A plain doubling circuit uses a unique, empty public wiring. -/
def def_gen.unindexed {k : ℕ} (g : def_prg k) : def_gen k where
  wiringWidth := 0
  sampleWiring := ⟨0, .wiring Boolean.signature Fin.elim0⟩
  step := g.mapInputs (Fin.natAdd 0)

/-- An indexed generator has seed length at least two and obeys the resource bound at that length. -/
def GenBounded {k : ℕ} (g : def_gen k) (B_G : ℕ) : Prop :=
  let budget := k ^ B_G
  2 ≤ k ∧ g.wiringWidth ≤ budget ∧ g.sampleWiring.coins ≤ budget ∧
    circuitSize g.sampleWiring.circuit ≤ budget ∧ circuitSize g.step ≤ budget

/-- Sample the public wiring and include it alongside the step on an independent uniform seed. -/
noncomputable def GenReal {k : ℕ} (g : def_gen k) : BitLaw (g.wiringWidth + 2 * k) :=
  (uniformBits g.sampleWiring.coins).bind fun r =>
    let wiring := g.sampleWiring.run Fin.elim0 r
    (uniformBits k).map fun seed =>
      bitsAppend wiring (evalCircuit g.step (bitsAppend wiring seed))

/-- Use the same wiring sampler and an independent uniform output. -/
noncomputable def GenIdeal {k : ℕ} (g : def_gen k) : BitLaw (g.wiringWidth + 2 * k) :=
  (uniformBits g.sampleWiring.coins).bind fun r =>
    let wiring := g.sampleWiring.run Fin.elim0 r
    (uniformBits (2 * k)).map (bitsAppend wiring)

/-- `def:gen-secure` compares the real and uniform output laws with the wiring given to the test. -/
noncomputable def def_gen_secure {k : ℕ} (g : def_gen k) (t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps (GenReal g) (GenIdeal g)

/-- The sampler and step descriptions include the public widths used to read their codes. -/
def GenCircuitDescriptions {k : ℕ} (g : def_gen k) : List Bool :=
  encList encNat [g.wiringWidth, g.sampleWiring.coins] ++
    encList encBits [circuitWord g.sampleWiring.circuit, circuitWord g.step]

/-- A single polynomial-time machine prints both circuit descriptions from unary seed lengths
of at least two. -/
def GenUniform (G : GenFamily) : Prop :=
  ∃ printCircuits : ℕ → List Bool,
    ComputableInPolyTime printCircuits encUnary encBits ∧
      ∀ k ≥ 2, printCircuits k = GenCircuitDescriptions (G k)

end Obfuscation

end
