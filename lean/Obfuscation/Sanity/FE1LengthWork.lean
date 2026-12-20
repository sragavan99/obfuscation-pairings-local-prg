module

public import Obfuscation.Statements.lem_lengths
public import Obfuscation.Statements.lem_public_work
public import Obfuscation.Statements.lem_short_side
public import Obfuscation.Statements.thm_fe_sublinear

/-!
Provenance: new-here — checks of `def:instruction-list`, `lem:lengths`, `lem:short-side`,
`lem:public-work` and `thm:fe-sublinear`.
The examples relate the instruction widths to the native size bounds and
compose the public-work witnesses with the sublinear bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling LocalVariables OpenPower Turing.MultiTapeTM

private def twoLevels : InstructionList 2 :=
  ⟨fun t => if t.val = 0 then
    ⟨#[⟨true, []⟩], #[some ⟨true, []⟩], 3, []⟩
  else
    ⟨#[⟨false, []⟩, ⟨false, []⟩, ⟨false, []⟩, ⟨false, []⟩], #[], 9, []⟩, 3⟩

/-- Root blocks multiply the padded first-list length only at level zero. -/
example (F : def_pairing) (κ : ℕ) :
    (twoLevels.lengthChoice F κ 5 13).levelCounts 0 = ⟨15, 3, 13⟩ ∧
    (twoLevels.lengthChoice F κ 5 13).levelCounts 1 = ⟨4, 3, 0⟩ := by
  exact ⟨rfl, rfl⟩

example (h : Statements.lem_lengths) (C : Configuration) (I : Instance)
    (valid : C.Valid) (shapeValid : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth 2)
    (setupPrefix : def_bits (C.setupPrefixWidth I)) :
    let functionWord := List.ofFn (def_code f)
    ∃ S : SetupPlan C I 2,
      prepareSetup C I 2 functionWord (List.ofFn setupPrefix) = some S ∧
      let F := C.pairing
      let κ := C.groupIndex I
      let ellG := F.descriptionLength κ
      let ell₁ := F.elementLength .one κ
      let ell₂ := F.elementLength .two κ
      let ellP := C.scalarTapeWidth I
      let ins := S.plan.instructions
      let counts := ins.lengthChoice F κ (C.shares I * C.extendedWidth I + 1) (C.rootColumns I)
      let M := C.matrixSide I
      let te := emittedTemplates (C.gridLog I) ellP (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I)
      let scalars := AM (C.gridLog I) ellP
      let tapeWidth := ins.tapeWidth F κ ellP
      (∀ level : Fin C.levels, S.plan.columns level = counts.keyColumnsAt M te scalars level) ∧
      tapeWidth ≤ counts.encryptTapeBound I.messageWidth (C.padBits I) (C.shares I)
        (C.matrixTypes I) M (C.seedTapeWidth I) ellP ∧
      ∀ setupTail : def_bits S.tailWidth,
        let tailWord := List.ofFn setupTail
        let issued := setup C I 2 functionWord (List.ofFn setupPrefix ++ tailWord)
        issued.1.length ≤ counts.publicKeyBound I.word.length ins.word.length (C.shares I)
          (C.wiringWidth I) ellG ell₁ ell₂ ∧
        issued.2.length ≤ counts.functionalKeyBound issued.1.length
          (S.issue tailWord).layoutFrame.length ell₂ ∧
        ∀ (x : def_bits I.messageWidth) (tape : def_bits tapeWidth),
          (encrypt C I issued.1 x (List.ofFn tape)).length ≤
            counts.ciphertextBound (6 * 32 * (2 * ellP + 1)) ell₁ ell₂ :=
  h C I valid shapeValid 2 f setupPrefix

/-- At j_p = 6 the encoding exponent is 3072 and the short-side powers specialize explicitly. -/
example (h : Statements.lem_short_side) (B : SPRG.Family) (c : ℚ) (e : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) :
    ∃ E : ℕ, E = 3072 ∧
      ∀ H : ℕ, minimumRootDegree B c ≤ H →
        ∃ coefficient : ℕ, 0 < coefficient ∧
          ∀ I : Instance, 0 < I.security → 0 < I.messageWidth → 0 < I.functionCap →
            let C : Constants := ⟨32, H, e⟩
            let Y := I.innerY B c C
            let hS := I.shareCount B c C
            let h := I.sharingIndex B c C
            let q := I.gridLog B c C
            let W := I.groupW B c C
            let kap := I.groupParameter B c C P 6
            let Pp := I.orderBits B c C P 6
            let ellP := I.drawBits B c C P 6
            let aux := formulaAuxLength ellP W hS
            let S₀ := formulaCap ellP W hS
            let bounded := fun (exponent : ℕ) (values : List ℕ) =>
              ∀ value ∈ values, value ≤ coefficient * Y ^ exponent
            bounded 1 [W, 1 + 4 * (2 * q)] ∧
            bounded 24 [kap, Pp, ellP, ellM ellP, wB ellP, maskWidth ellP W,
              openedWidth ellP W hS, aux] ∧
            bounded 48 [I.messageWidth + NB ellP] ∧
            bounded 25 [AM q ellP] ∧
            bounded 49 [encodedBitCount q ellP W hS, JLoc q ellP W] ∧
            2 * S₀ ≤ 2 ^ 514 * aux ^ 128 ∧
            bounded E [2 ^ 514 * aux ^ 128] ∧
            bounded (4 * E + 113)
              [I.outputTypes B c C P 6, emittedTemplates q ellP W h S₀,
                rawTemplates q ellP W h, templateCount q ellP W h S₀] :=
  h B c 32 e P 6 hB hP hc (by decide) (by decide)

/-- The four public bounds at the same H and the actual tape and ciphertext widths. -/
example (work : Statements.lem_public_work) (sublinear : Statements.thm_fe_sublinear)
    (B : SPRG.Family) (c : ℚ) (e : ℕ) {F : def_pairing} (P : Theorem.PairingImplementation F)
    (hB : B.Valid) (hd : 0 < B.arity) (hs : 0 < B.stretch) (hP : P.Valid) (hc : 0 < c)
    (he : B.costExponent ≤ e) :
    ∃ E₁ : ℕ,
      let b := stretchDenominator B
      let j := powerDenominator c
      let EStar := 2 + E₁ + 8 * j * (b + 1)
      let H := max (minimumRootDegree B c) (Nat.ceil (4 * (EStar : ℝ) / gamma B))
      let C : Configuration := ⟨B, F, P, c, 6, ⟨32, H, e⟩⟩
      let I : Instance := ⟨2, 3, 8⟩
      let parameters := encProd encUnary (encProd encUnary encUnary)
      ∃ coefficient : ℝ, 0 < coefficient ∧
        let K := 2 ^ (2 * b + 6) * Nat.ceil coefficient
        let Q₀ := 2 * (32 + 36 + 6 * B.arity + j + b)
        let AStar := 2 + EStar + Nat.clog 2 (2 + K * Q₀ ^ EStar)
        let budget := FEBudget 2 3 8 AStar (saving B)
        (K : ℝ) * (I.innerY B c C.constants : ℝ) ^ EStar * (8 : ℝ) ^ (1 - 1 / (2 / gamma B)) ≤ budget ∧
        ∃ printEnc : (ℕ × ℕ × ℕ) × List Bool → List Bool,
          ComputableInPolyTime printEnc (encProd parameters encBits) encBits ∧
          ∃ runEnc : (ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool → List Bool,
            ComputableInPolyTime runEnc (encProd parameters (encProd encBits (encProd encBits encBits))) encBits ∧
            ∀ (f : BoundedCircuit 8 3 2) (setupPrefix : def_bits (C.setupPrefixWidth I)),
              let functionWord := List.ofFn (def_code f)
              ∃ S : SetupPlan C I 2,
                prepareSetup C I 2 functionWord (List.ofFn setupPrefix) = some S ∧
                let ins := S.plan.instructions
                let tapeWidth := ins.tapeWidth F (C.groupIndex I) (C.scalarTapeWidth I)
                let ctWidth := Ciphertext.wordWidth C I ins
                (tapeWidth : ℝ) ≤ budget ∧ (ctWidth : ℝ) ≤ budget ∧
                ∀ setupTail : def_bits S.tailWidth,
                  let pk := (setup C I 2 functionWord (List.ofFn setupPrefix ++ List.ofFn setupTail)).1
                  (pk.length : ℝ) ≤ budget ∧
                  ∃ enc : def_circuit (3 + tapeWidth) ctWidth,
                    (circuitSize enc : ℝ) ≤ budget ∧
                    printEnc ((2, 3, 8), pk) = circuitWord enc ∧
                    ∀ (x : def_bits 3) (tape : def_bits tapeWidth),
                      let ct := encrypt C I pk x (List.ofFn tape)
                      List.ofFn (evalCircuit enc (bitsAppend x tape)) = ct ∧
                        runEnc ((2, 3, 8), pk, List.ofFn x, List.ofFn tape) = ct := by
  obtain ⟨E₁, atDegree⟩ := work B c 32 e P 6 hB hP hc (by decide) (by decide) he
  let H := Theorem.feRootDegree B c E₁
  let C : Configuration := ⟨B, F, P, c, 6, ⟨32, H, e⟩⟩
  let I : Instance := ⟨2, 3, 8⟩
  obtain ⟨coefficient, positive, printEnc, printTime, runEnc, runTime, atInstance⟩ :=
    atDegree H (le_max_left _ _)
  have sizing := sublinear B c 32 e E₁ hd hs hc (by decide) coefficient positive
    I (by decide) (by decide) (by decide)
  refine ⟨E₁, coefficient, positive, sizing.1, printEnc, printTime, runEnc, runTime, ?_⟩
  intro f setupPrefix
  obtain ⟨S, ready, tapeBound, ctBound, issued⟩ :=
    atInstance I (by decide) (by decide) (by decide) 2 f setupPrefix
  let ins := S.plan.instructions
  let tapeWidth := ins.tapeWidth F (C.groupIndex I) (C.scalarTapeWidth I)
  let ctWidth := Ciphertext.wordWidth C I ins
  have sameSide : C.matrixSide I = I.matrixWidth B c C.constants := I.routingWidth_eq B c C.constants
  have castSide : (C.matrixSide I : ℝ) = (I.matrixWidth B c C.constants : ℝ) := by rw [sameSide]
  have nonnegative : ((0 : ℕ) : ℝ) ≤ coefficient * (I.innerY B c C.constants : ℝ) ^ E₁ *
      (I.matrixWidth B c C.constants : ℝ) ^ (2 - gamma B) := by
    rw [Nat.cast_zero]
    positivity
  have transfer := sizing.2 0 ctWidth tapeWidth 0
    nonnegative (by rw [← castSide]; exact ctBound) (by rw [← castSide]; exact tapeBound) nonnegative
  refine ⟨S, ready, transfer.2.2.1, transfer.2.1, ?_⟩
  intro setupTail
  let pk := (setup C I 2 (List.ofFn (def_code f)) (List.ofFn setupPrefix ++ List.ofFn setupTail)).1
  obtain ⟨pkBound, enc, encBound, printed, runs⟩ := issued setupTail
  have result := sizing.2 pk.length ctWidth tapeWidth (circuitSize enc)
    (by rw [← castSide]; exact pkBound) (by rw [← castSide]; exact ctBound)
    (by rw [← castSide]; exact tapeBound) (by rw [← castSide]; exact encBound)
  exact ⟨result.1, enc, result.2.2.2, printed, runs⟩

end Obfuscation.FE1

end
