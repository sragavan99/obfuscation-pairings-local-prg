module

public import Obfuscation.Defs.Indist
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Obfuscation

open Turing.MultiTapeTM
open scoped NNReal

/-- `def:fe-1key` has joint issuance for one fixed circuit, public encryption and deterministic decryption. -/
structure def_fe_1key (mu N tau o : ℕ) where
  pkLen : ℕ
  keyLen : ℕ
  ctLen : ℕ
  joint : def_algo (codeLength tau N o) (pkLen + keyLen)
  enc : def_algo (pkLen + N) ctLen
  dec : def_circuit (keyLen + ctLen) o
  compileEnc : def_bits pkLen → def_circuit (N + enc.coins) ctLen
  encSizeCap : ℕ
  comp : def_circuit pkLen (codeLength encSizeCap (N + enc.coins) ctLen)

/-- FE algorithms indexed by the public parameter tuple. The properties apply at positive
security and function-size parameters where the corresponding circuits are used. -/
abbrev FEFamily := (mu N tau o : ℕ) → def_fe_1key mu N tau o

variable {mu N tau o : ℕ}

/-- Issue the public key and the single functional key with one joint coin tape. -/
def FEJoint (E : def_fe_1key mu N tau o) (f : BoundedCircuit tau N o)
    (coins : def_bits E.joint.coins) : def_bits E.pkLen × def_bits E.keyLen :=
  let issued := E.joint.run (def_code f) coins
  (bitsLeft issued, bitsRight issued)

/-- Public encryption with explicit randomness. -/
def FEEnc (E : def_fe_1key mu N tau o) (pk : def_bits E.pkLen) (x : def_bits N)
    (coins : def_bits E.enc.coins) : def_bits E.ctLen :=
  E.enc.run (bitsAppend pk x) coins

/-- Deterministic decryption with the issued functional key. -/
def FEDec (E : def_fe_1key mu N tau o) (key : def_bits E.keyLen) (ct : def_bits E.ctLen) :
    def_bits o :=
  evalCircuit E.dec (bitsAppend key ct)

/-- Correctness holds for every issuance tape and every encryption tape. -/
def FECorrect (E : def_fe_1key mu N tau o) : Prop :=
  ∀ (f : BoundedCircuit tau N o) (x : def_bits N) j r,
    let issued := FEJoint E f j
    FEDec E issued.2 (FEEnc E issued.1 x r) = evalCircuit f.val x

/-- One selective view contains both jointly issued keys and one ciphertext. -/
noncomputable def FEView (E : def_fe_1key mu N tau o) (f : BoundedCircuit tau N o)
    (x : def_bits N) : BitLaw ((E.pkLen + E.keyLen) + E.ctLen) :=
  (uniformBits E.joint.coins).bind fun j =>
    let issued := FEJoint E f j
    (uniformBits E.enc.coins).map fun r =>
      bitsAppend (bitsAppend issued.1 issued.2) (FEEnc E issued.1 x r)

/-- Selective security for any equal-image messages fixed along with the function before issuance. -/
noncomputable def FESelective (E : def_fe_1key mu N tau o) (t : ℕ) (eps : ℝ≥0) : Prop :=
  ∀ (f : BoundedCircuit tau N o) (x₀ x₁ : def_bits N),
    evalCircuit f.val x₀ = evalCircuit f.val x₁ →
      def_indist t eps (FEView E f x₀) (FEView E f x₁)

/-- The common succinctness bound for the key, ciphertext, encrypting tape and circuit. -/
noncomputable def FEBudget (mu N tau A : ℕ) (delta : ℝ) : ℝ :=
  ((mu + N + 2 : ℕ) : ℝ) ^ A * (tau : ℝ) ^ (1 - delta)

/-- For each issued key the public compiler implements encryption within the common cap. -/
noncomputable def FESuccinct (E : def_fe_1key mu N tau o) (A : ℕ) (delta : ℝ) : Prop :=
  let budget := FEBudget mu N tau A delta
  0 < delta ∧ delta ≤ 1 ∧ (E.pkLen : ℝ) ≤ budget ∧ (E.ctLen : ℝ) ≤ budget ∧
    (E.enc.coins : ℝ) ≤ budget ∧
    ∀ (f : BoundedCircuit tau N o) j,
      let pk := (FEJoint E f j).1
      (circuitSize (E.compileEnc pk) : ℝ) ≤ budget ∧
        ∀ x r, evalCircuit (E.compileEnc pk) (bitsAppend x r) = FEEnc E pk x r

/-- Joint issuance, decryption and the public compiler meet the polynomial resource bound.
On issued keys, the latter prints the fixed-width code of the public encryption circuit. -/
def FEEfficient (E : def_fe_1key mu N tau o) (B : ℕ) : Prop :=
  let budget := (mu + N + tau) ^ B
  circuitSize E.joint.circuit ≤ budget ∧ circuitSize E.dec ≤ budget ∧
    E.joint.coins ≤ budget ∧ E.keyLen ≤ budget ∧ circuitSize E.comp ≤ budget ∧
    ∀ (f : BoundedCircuit tau N o) j,
      let pk := (FEJoint E f j).1
      ∃ h : circuitSize (E.compileEnc pk) ≤ E.encSizeCap,
        evalCircuit E.comp pk = def_code ⟨E.compileEnc pk, h⟩

/-- FE parameters in the order read by the uniform machine. -/
abbrev FEParameters := ℕ × ℕ × ℕ × ℕ

/-- All four FE parameters are supplied in unary. -/
def feParameterEncoding : FEParameters ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

/-- Codes of Joint, Dec and Comp with the public widths required to interpret them. -/
def FECircuitDescriptions (E : def_fe_1key mu N tau o) : List Bool :=
  encList encNat [E.pkLen, E.keyLen, E.ctLen, E.joint.coins, E.enc.coins, E.encSizeCap] ++
    encList encBits [circuitWord E.joint.circuit, circuitWord E.dec, circuitWord E.comp]

/-- One polynomial-time machine prints the three circuit descriptions from unary parameters. -/
def FEUniform (E : FEFamily) : Prop :=
  ∃ printCircuits : FEParameters → List Bool,
    ComputableInPolyTime printCircuits feParameterEncoding encBits ∧
      ∀ mu N tau o, 0 < mu → 0 < tau →
        printCircuits (mu, N, tau, o) = FECircuitDescriptions (E mu N tau o)

end Obfuscation

end
