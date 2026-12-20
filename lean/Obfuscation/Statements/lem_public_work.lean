module

public import Obfuscation.Defs.FE1.Encrypt
public import Obfuscation.Defs.FE1.Setup

/-!
Provenance: new-here — `lem:public-work`.

A single natural exponent E_1 works for every permitted H. The positive
coefficient C_H, encryption machine and printer can depend on H. The native
public-key, ciphertext and tape widths and the circuit size are at most
C_H Y^E_1 M^(2−γ). The encryption circuit has its public key wired in and
counts ports and wire incidences. Time bounds use unary public parameters
and the bit strings for the key, message and tape. Those lengths are
polynomial in the parameters. The plans of both descent branches use the
setup witness that fits at the shared cap from `lem:formula`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1 Turing.MultiTapeTM

/-- `lem:public-work` bounds the four public quantities with the exponent chosen before H. -/
def lem_public_work : Prop :=
  ∀ (B : SPRG.Family) (c : ℚ) (capacityFloor tapeExponent : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ),
    B.Valid → P.Valid → 0 < c → 32 ≤ capacityFloor → 6 ≤ jP → B.costExponent ≤ tapeExponent →
    ∃ E₁ : ℕ, ∀ H : ℕ, minimumRootDegree B c ≤ H →
      ∃ coefficient : ℝ, 0 < coefficient ∧
        let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
        let parameters := encProd encUnary (encProd encUnary encUnary)
        ∃ printEnc : (ℕ × ℕ × ℕ) × List Bool → List Bool,
          ComputableInPolyTime printEnc (encProd parameters encBits) encBits ∧
          ∃ runEnc : (ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool → List Bool,
            ComputableInPolyTime runEnc
              (encProd parameters (encProd encBits (encProd encBits encBits))) encBits ∧
            ∀ (I : Instance), 0 < I.security → 0 < I.messageWidth → 0 < I.functionCap →
              let shape := (I.security, I.messageWidth, I.functionCap)
              let Y := I.innerY B c C.constants
              let M := C.matrixSide I
              let bound := coefficient * (Y : ℝ) ^ E₁ * (M : ℝ) ^ (2 - gamma B)
              ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
                (setupPrefix : def_bits (C.setupPrefixWidth I)),
                let functionWord := List.ofFn (def_code f)
                ∃ S : SetupPlan C I o,
                  prepareSetup C I o functionWord (List.ofFn setupPrefix) = some S ∧
                  let ins := S.plan.instructions
                  let tapeWidth := ins.tapeWidth F (C.groupIndex I) (C.scalarTapeWidth I)
                  let ctWidth := Ciphertext.wordWidth C I ins
                  (tapeWidth : ℝ) ≤ bound ∧ (ctWidth : ℝ) ≤ bound ∧
                  ∀ setupTail : def_bits S.tailWidth,
                    let pk := (setup C I o functionWord (List.ofFn setupPrefix ++ List.ofFn setupTail)).1
                    (pk.length : ℝ) ≤ bound ∧
                    ∃ enc : def_circuit (I.messageWidth + tapeWidth) ctWidth,
                      (circuitSize enc : ℝ) ≤ bound ∧
                      printEnc (shape, pk) = circuitWord enc ∧
                      ∀ (x : def_bits I.messageWidth) (tape : def_bits tapeWidth),
                        let ct := encrypt C I pk x (List.ofFn tape)
                        List.ofFn (evalCircuit enc (bitsAppend x tape)) = ct ∧
                          runEnc (shape, pk, List.ofFn x, List.ofFn tape) = ct

end Obfuscation.Statements

end
