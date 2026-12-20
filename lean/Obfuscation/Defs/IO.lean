module

public import Obfuscation.Defs.Indist
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Provenance: published-definition — `def:io` and [BV15] Definition 2.2.

The concrete interface uses `circuitSize` and fixed public widths. In the
two-stage game the first stage chooses the shape Ξ, the pair C_0, C_1 and a
state. The second stage reads the state and an independent obfuscation of
C_β. The averaging in `def:io` is `Statements.lem_two_stage`, the fixed-pair
bound applied after fixing the first-stage output.
-/

@[expose] public section

namespace Obfuscation

open Turing.MultiTapeTM
open scoped NNReal

/-- `def:io` is an obfuscator with fixed randomness width and public output size cap. -/
structure def_io (lambda s n o : ℕ) where
  outSize : ℕ
  coins : ℕ
  obfuscate : BoundedCircuit s n o → def_bits coins → BoundedCircuit outSize n o

/-- An obfuscator at all public circuit shapes and security parameters. -/
abbrev IOFamily := (lambda s n o : ℕ) → def_io lambda s n o

/-- Both circuits in a challenge pair have the same size, arities and evaluation. -/
structure IOPair (s n o : ℕ) where
  left : BoundedCircuit s n o
  right : BoundedCircuit s n o
  sameSize : circuitSize left.val = circuitSize right.val
  sameEval : ∀ x, evalCircuit left.val x = evalCircuit right.val x

/-- Select the circuit named by the challenge bit. -/
def IOPair.select {s n o : ℕ} (pair : IOPair s n o) (b : Bool) : BoundedCircuit s n o :=
  if b then pair.right else pair.left

variable {lambda s n o : ℕ}

/-- Perfect correctness compares evaluations on every input and tape. -/
def IOCorrect (O : def_io lambda s n o) : Prop :=
  ∀ (C : BoundedCircuit s n o) r x, evalCircuit (O.obfuscate C r).val x = evalCircuit C.val x

/-- A public polynomial in the security parameter and the combined circuit shape bounds size. -/
def IOSize (O : def_io lambda s n o) (p : Polynomial (Polynomial ℕ)) : Prop :=
  O.outSize ≤ (p.eval (Polynomial.C lambda)).eval (s + n + o)

/-- The challenge view gives the padded encoding, with the same length in both worlds. -/
noncomputable def IOView (O : def_io lambda s n o) (C : BoundedCircuit s n o) :
    BitLaw (codeLength O.outSize n o) :=
  (uniformBits O.coins).map fun r => def_code (O.obfuscate C r)

/-- Concrete iO security quantifies over all admissible pairs at the public shape. -/
noncomputable def IOSecure (O : def_io lambda s n o) (t : ℕ) (eps : ℝ≥0) : Prop :=
  ∀ pair : IOPair s n o, def_indist t eps (IOView O pair.left) (IOView O pair.right)

/-- An input to the uniform obfuscator contains the shape, circuit code and random tape. -/
abbrev IOMachineInput := ℕ × ℕ × ℕ × ℕ × List Bool × List Bool

/-- The four public parameters are unary and the code and tape carry their own framing. -/
def ioMachineInputEncoding : IOMachineInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary
    (encProd encUnary (encProd encBits encBits))))

/-- The sampler uses a deterministic polynomial-time machine to print
`encList encNat [outSize, coins]` from the unary public parameters. It draws a uniform
tape of length `coins` and runs the deterministic polynomial-time evaluator on the
encoded circuit and tape. -/
def IOUniform (O : IOFamily) : Prop :=
  (∃ machineOutput : IOMachineInput → List Bool,
    ComputableInPolyTime machineOutput ioMachineInputEncoding encBits ∧
      ∀ lambda s n o (C : BoundedCircuit s n o) (r : def_bits (O lambda s n o).coins),
        machineOutput (lambda, s, n, o, List.ofFn (def_code C), List.ofFn r) =
          List.ofFn (def_code ((O lambda s n o).obfuscate C r))) ∧
    ComputableInPolyTime
      (fun (lambda, s, n, o) =>
        let obfuscator := O lambda s n o
        [obfuscator.outSize, obfuscator.coins])
      (encProd encUnary (encProd encUnary (encProd encUnary encUnary))) (encList encNat)

/-- The first stage may choose the public shape along with its pair and state. -/
structure IOStageOutput (shapeCap stateLen : ℕ) where
  s : ℕ
  n : ℕ
  o : ℕ
  within : s + n + o ≤ shapeCap
  outputPositive : 0 < o
  pair : IOPair s n o
  state : def_bits stateLen

/-- Header with three fixed-width unary fields. -/
def IOStageOutput.header {cap a : ℕ} (out : IOStageOutput cap a) : def_bits (3 * (cap + 1)) :=
  let field := fun v => List.ofFn fun i : Fin (cap + 1) => decide (i.val < v)
  Cslib.BitString.ofList _ (field out.s ++ field out.n ++ field out.o)

/-- Maximum width of either input circuit description at the cap. -/
def ioStageCodeCap (cap : ℕ) : ℕ := 128 * (cap + 1) ^ 2

/-- Both padded input circuit descriptions and the state have public widths. -/
def ioStageWidth (cap a : ℕ) : ℕ := 3 * (cap + 1) + (ioStageCodeCap cap + (ioStageCodeCap cap + a))

/-- Encode the first-stage output, retaining both input circuit descriptions. -/
def IOStageOutput.encode {cap a : ℕ} (out : IOStageOutput cap a) :
    def_bits (ioStageWidth cap a) :=
  let left := Cslib.BitString.ofList (ioStageCodeCap cap) (List.ofFn (def_code out.pair.left))
  let right := Cslib.BitString.ofList (ioStageCodeCap cap) (List.ofFn (def_code out.pair.right))
  bitsAppend out.header (bitsAppend left (bitsAppend right out.state))

/-- A non-uniform two-stage circuit adversary at one security parameter. -/
structure IOAdversary (O : IOFamily) (lambda : ℕ) where
  shapeCap : ℕ
  stateLen : ℕ
  challengeCap : ℕ
  first : def_algo 0 (ioStageWidth shapeCap stateLen)
  select : def_bits first.coins → IOStageOutput shapeCap stateLen
  firstSpec : ∀ r, first.run Fin.elim0 r = (select r).encode
  challengeFits : ∀ r, let out := select r
    codeLength (O lambda out.s out.n out.o).outSize out.n out.o ≤ challengeCap
  second : def_circuit (stateLen + (3 * (shapeCap + 1) + challengeCap)) 1

/-- The second stage reads the state, shape header and one padded obfuscated circuit. -/
noncomputable def IOAdversary.view {O : IOFamily} {lambda : ℕ} (A : IOAdversary O lambda)
    (b : Bool) : BitLaw (A.stateLen + (3 * (A.shapeCap + 1) + A.challengeCap)) :=
  (uniformBits A.first.coins).bind fun r =>
    let out := A.select r
    (IOView (O lambda out.s out.n out.o) (out.pair.select b)).map fun word =>
      bitsAppend out.state (bitsAppend out.header
        (Cslib.BitString.ofList A.challengeCap (List.ofFn word)))

/-- The two circuit sizes already count the tape and the public field widths. -/
def IOAdversary.size {O : IOFamily} {lambda : ℕ} (A : IOAdversary O lambda) : ℕ :=
  circuitSize A.first.circuit + circuitSize A.second

/-- A nonnegative function is negligible when each inverse power eventually bounds it. -/
def NegligibleGap (gap : ℕ → ℝ≥0) : Prop :=
  ∀ d : ℕ, ∃ onset : ℕ, ∀ lambda ≥ onset, gap lambda ≤ (((lambda : ℝ≥0) + 1) ^ d)⁻¹

/-- `def:io-target` requires uniform polynomial-time sampling, perfect correctness and
negligible gap against all polynomial-size two-stage circuit families. The sampler
computes the output cap and tape length, draws a uniform tape of that length, and
runs the evaluator. -/
noncomputable def def_io_target (O : IOFamily) : Prop :=
  IOUniform O ∧
    (∃ p : Polynomial ℕ, ∀ lambda s n o,
      (O lambda s n o).outSize + (O lambda s n o).coins ≤ p.eval (lambda + s + n + o + 1)) ∧
    (∀ lambda s n o, 0 < o → IOCorrect (O lambda s n o)) ∧
    ∀ A : (lambda : ℕ) → IOAdversary O lambda,
      (∃ q : Polynomial ℕ, ∀ lambda, (A lambda).size ≤ q.eval (lambda + 1)) →
        NegligibleGap (fun lambda =>
          def_adv (A lambda).second ((A lambda).view false) ((A lambda).view true))

end Obfuscation

end
