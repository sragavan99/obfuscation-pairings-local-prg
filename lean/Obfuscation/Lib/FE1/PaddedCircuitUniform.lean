module

public import Obfuscation.Lib.FE1.PaddedEncryptionCode
public import Obfuscation.Lib.FE1.PaddedBudgetMachine
public import Obfuscation.Lib.FE1.PaddedJointGroups
import Obfuscation.Lib.FE1.PRFSecurity
import Obfuscation.Lib.FE1.SymmetricUniform
import Obfuscation.Lib.CompilerProof.TwoStageSecurity
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
Checks the exact public width machines, uniform compilation of word
algorithms, and conversion from a uniform printer's polynomial resource
bound to the FE efficiency exponent.
Outside Lean: cslib-frontier's uniform `CircuitValue` compilation,
machine output-length bound and list and arithmetic composition rules;
Mathlib's polynomial composition and evaluation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- The native instance coordinates of the FE parameter tuple. -/
abbrev paddedInstance (p : FEParameters) : Instance := ⟨p.1, p.2.1, p.2.2.1⟩

def paddedWidth (C : Configuration) (A : ℕ) (p : FEParameters) : ℕ :=
  Nat.floor (FEBudget p.1 p.2.1 p.2.2.1 A (saving C.generator))

def paddedCap (C : Configuration) (A : ℕ) (p : FEParameters) : ℕ :=
  Nat.floor (5 * FEBudget p.1 p.2.1 p.2.2.1 A (saving C.generator))

def paddedKeyWidth (keyBound : Polynomial ℕ) (p : FEParameters) : ℕ :=
  paddedFunctionalKeyWidth (keyBound.eval (paddedJointScale p))

def paddedSetupWidth (C : Configuration) (tailBound : Polynomial ℕ) (p : FEParameters) : ℕ :=
  C.setupPrefixWidth (paddedInstance p) + tailBound.eval (paddedJointScale p)

theorem paddedWidth_polyTime (C : Configuration) (valid : C.Valid) (A : ℕ) :
    ComputableInPolyTime (paddedWidth C A) feParameterEncoding encUnary :=
  (paddedBudgetWidth_polyTime C.generator A 1).of_enc_eq fun p => by
    simpa only [paddedWidth, Nat.cast_one, one_mul] using
      congrArg encUnary (paddedBudgetWidth_eq C.generator valid.1 A 1 p).symm

theorem paddedCap_polyTime (C : Configuration) (valid : C.Valid) (A : ℕ) :
    ComputableInPolyTime (paddedCap C A) feParameterEncoding encUnary :=
  (paddedBudgetWidth_polyTime C.generator A 5).of_enc_eq fun p =>
    congrArg encUnary (paddedBudgetWidth_eq C.generator valid.1 A 5 p).symm

theorem paddedKeyWidth_polyTime (keyBound : Polynomial ℕ) :
    ComputableInPolyTime (paddedKeyWidth keyBound) feParameterEncoding encUnary := by
  have h := (computable_natPolynomial keyBound).comp paddedJointScale_polyTime
  exact unary_add' h ((unary_clog_const 2).comp (unary_add' h (const 1)))

set_option maxHeartbeats 1000000 in
theorem paddedSetupWidth_polyTime (C : Configuration) (valid : C.Valid) (tailBound : Polynomial ℕ) :
    ComputableInPolyTime (paddedSetupWidth C tailBound) feParameterEncoding encUnary := by
  let p := id' (encIn := feParameterEncoding)
  have shape : ComputableInPolyTime (fun p : FEParameters => (p.1, p.2.1, p.2.2.1))
      feParameterEncoding PublicWorkNetwork.shapeEncoding :=
    p.fst'.prod (p.snd'.fst'.prod p.snd'.snd'.fst')
  have prefixPoly := (paddedJointPrefixWidth_polyTime C valid).comp shape
  have tailPoly := (computable_natPolynomial tailBound).comp paddedJointScale_polyTime
  refine (unary_add' prefixPoly tailPoly).of_enc_eq ?_
  intro p
  rfl

theorem codeLength_polyTime {α : Type} {enc : α ↪ List Bool} {s n o : α → ℕ}
    (hS : ComputableInPolyTime s enc encUnary)
    (hN : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime o enc encUnary) :
    ComputableInPolyTime (fun p => codeLength (s p) (n p) (o p)) enc encUnary := by
  have logarithm := (unary_log_const 2).comp (unary_add' hN hS)
  have field := unary_add' (unary_mul' (const 2) (unary_add' logarithm (const 1))) (const 1)
  have gate := unary_add' (const 7) (unary_mul' (const 2) field)
  have framedGate := unary_add' (unary_mul' (const 2) gate) (const 1)
  have framedList := unary_add' (unary_mul' (const 2) (unary_mul' hS framedGate)) (const 1)
  have word := unary_add' framedList (unary_mul' hO field)
  simpa only [codeLength, codeWordBound, wireFrameLength, Nat.log2_eq_log_two, Function.comp_def] using
    unary_add' (unary_mul' (const 2) word) (const 1)

/-- Compile a polynomial-time list algorithm to a circuit with exact public
ports, reading absent output bits as zero. -/
theorem exists_paddedWordCircuit {α : Type} {enc : α ↪ List Bool} {n o : α → ℕ}
    {run : α × List Bool → List Bool}
    (hN : ComputableInPolyTime n enc encUnary)
    (hO : ComputableInPolyTime o enc encUnary)
    (hRun : ComputableInPolyTime run (encProd enc encBits) encBits) :
    ∃ circuits : ∀ a, def_circuit (n a) (o a),
      ComputableInPolyTime (fun a => (circuits a).code) enc Boolean.encCode ∧
      ∀ a (word : def_bits (n a)), evalCircuit (circuits a) word =
        BitString.ofList (o a) (run (a, List.ofFn word)) := by
  obtain ⟨circuits, printer, hEval⟩ := CircuitValue.exists_uniformCircuitFamily hN hO hRun
  exact ⟨circuits, printer, fun a word => funext (hEval a word)⟩

theorem feDescriptions_polyTime {E : FEFamily}
    {joint dec comp : FEParameters → Compiler.RawCode}
    (hPk : ComputableInPolyTime (fun (p : FEParameters) => (E p.1 p.2.1 p.2.2.1 p.2.2.2).pkLen)
      feParameterEncoding encUnary)
    (hKey : ComputableInPolyTime (fun (p : FEParameters) => (E p.1 p.2.1 p.2.2.1 p.2.2.2).keyLen)
      feParameterEncoding encUnary)
    (hCt : ComputableInPolyTime (fun (p : FEParameters) => (E p.1 p.2.1 p.2.2.1 p.2.2.2).ctLen)
      feParameterEncoding encUnary)
    (hJ : ComputableInPolyTime (fun (p : FEParameters) => (E p.1 p.2.1 p.2.2.1 p.2.2.2).joint.coins)
      feParameterEncoding encUnary)
    (hE : ComputableInPolyTime (fun (p : FEParameters) => (E p.1 p.2.1 p.2.2.1 p.2.2.2).enc.coins)
      feParameterEncoding encUnary)
    (hCap : ComputableInPolyTime (fun (p : FEParameters) => (E p.1 p.2.1 p.2.2.1 p.2.2.2).encSizeCap)
      feParameterEncoding encUnary)
    (hJoint : ComputableInPolyTime joint feParameterEncoding Boolean.encCode)
    (hDec : ComputableInPolyTime dec feParameterEncoding Boolean.encCode)
    (hComp : ComputableInPolyTime comp feParameterEncoding Boolean.encCode)
    (hj : ∀ p : FEParameters, joint p = (E p.1 p.2.1 p.2.2.1 p.2.2.2).joint.circuit.code)
    (hd : ∀ p : FEParameters, dec p = (E p.1 p.2.1 p.2.2.1 p.2.2.2).dec.code)
    (hc : ∀ p : FEParameters, comp p = (E p.1 p.2.1 p.2.2.1 p.2.2.2).comp.code) :
    ComputableInPolyTime (fun p : FEParameters => FECircuitDescriptions (E p.1 p.2.1 p.2.2.1 p.2.2.2))
      feParameterEncoding encBits := by
  let b := unary_to_binary
  have widths := cons' (b.comp hPk) (cons' (b.comp hKey) (cons' (b.comp hCt)
    (cons' (b.comp hJ) (cons' (b.comp hE) (cons' (b.comp hCap) (const []))))))
  let serial := Compiler.computable_projectCodeWord
  have words := cons' (serial.comp hJoint) (cons' (serial.comp hDec) (cons' (serial.comp hComp) (const [])))
  have serialize {α : Type} {enc : α ↪ List Bool} {f : FEParameters → α}
      (h : ComputableInPolyTime f feParameterEncoding enc) :
      ComputableInPolyTime (fun p => enc (f p)) feParameterEncoding encBits :=
    h.of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.bitsAppend (serialize widths) (serialize words)).of_enc_eq ?_
  intro p
  simp only [FECircuitDescriptions, Function.comp_def,
    hj, hd, hc, circuitWord]

theorem feParameterEncoding_length (p : FEParameters) :
    (feParameterEncoding p).length = 2 * paddedJointScale p + p.2.2.2 + 3 := by
  rcases p with ⟨mu, N, tau, o⟩
  simp only [feParameterEncoding, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate,
    paddedJointScale]
  omega

/-- A unary polynomial-time resource report gives a single power at
inhabited FE shapes. -/
theorem exists_feResourceExponent {resource : FEParameters → ℕ}
    (hResource : ComputableInPolyTime resource feParameterEncoding encUnary) :
    ∃ e, ∀ mu N tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau N o) →
      resource (mu, N, tau, o) ≤ (mu + N + tau) ^ e := by
  obtain ⟨p, hp⟩ := (ComputableInPolyTime.polyBounded hResource).exists_polynomial
  let q := p.comp (3 * Polynomial.X + 3)
  obtain ⟨e, he⟩ := poly_eval_le_pow q
  refine ⟨e, fun mu N tau o hMu hTau ⟨f⟩ => ?_⟩
  have oLe : o ≤ tau := (Nat.le_add_left o N).trans ((ports_le_circuitSize f.val).trans f.property)
  have len : (feParameterEncoding (mu, N, tau, o)).length ≤ 3 * (mu + N + tau) + 3 := by
    rw [feParameterEncoding_length]
    dsimp [paddedJointScale]
    omega
  apply (hp (mu, N, tau, o)).trans
  refine le_trans (evalNatPolynomial_monotone p len) ?_
  simpa only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_ofNat] using he (mu + N + tau) (by omega)

end Obfuscation.FE1

end
