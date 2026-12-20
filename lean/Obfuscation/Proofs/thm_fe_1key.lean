module

public import Obfuscation.Statements.thm_fe_1key
import Obfuscation.Lib.FE1.CompilerBridge
import Obfuscation.Lib.FE1.PaddedFamilyConstruction
import Obfuscation.Lib.FE1.PaddedSetupBounds
import Obfuscation.Lib.FE1.PaddedWordMachines
import Obfuscation.Lib.FE1.PaddedEncryptMachine
import Obfuscation.Lib.FE1.PaddedDecryptNative
import Obfuscation.Lib.FE1.PaddedJointSetup
import Obfuscation.Lib.FE1.PaddedRootAdviceColumn
import Obfuscation.Lib.FE1.PublicWorkSetup
import Obfuscation.Lib.FE1.Dimensions
import Obfuscation.Proofs.lem_lengths
import Obfuscation.Proofs.lem_public_work
import Obfuscation.Proofs.thm_fe_sublinear
import Obfuscation.Proofs.thm_fe_correct
import Obfuscation.Proofs.lem_fe_selective
import Mathlib.Tactic.Linarith

/-!
Outside Lean: cslib-frontier MultiTape.PolyTime (ComputableInPolyTime)
and its product, unary and bit encodings, and Mathlib Polynomial.eval
and Tactic.Linarith. The native scheme proofs, port and gate padding,
and resource and selective transfers use the project's own lemmas.

The proof of `thm:fe-1key` chooses the exponent and coefficient in the paper's
order. It aligns the length and public-work witnesses at one setup plan and
lifts the four native bounds. With the
padded implementation, it derives correctness, the exact circuit size
and evaluation, and selective security at the enlarged reserve. The
word machines use a fixed polynomial reserve for the functional key and
setup tail. A uniform circuit evaluates the function code at zero input
width, and the selective view uses the exact padded word parser.
-/

@[expose] public noncomputable section

namespace Obfuscation

open FE1 FE1.PublicWorkNetwork Turing.MultiTapeTM

private def NativePaddingData (C : Configuration) (AStar : ℕ)
    (printEnc : (ℕ × ℕ × ℕ) × List Bool → List Bool)
    (runEnc : (ℕ × ℕ × ℕ) × List Bool × List Bool × List Bool → List Bool) : Prop :=
  ∀ (I : Instance), C.ValidInstance I →
    let shape := (I.security, I.messageWidth, I.functionCap)
    let budget := FEBudget I.security I.messageWidth I.functionCap AStar (saving C.generator)
    ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
      (setupPrefix : def_bits (C.setupPrefixWidth I)),
      let functionWord := List.ofFn (def_code f)
      ∃ S : SetupPlan C I o,
        prepareSetup C I o functionWord (List.ofFn setupPrefix) = some S ∧
        let instructions := S.plan.instructions
        let choice := instructions.lengthChoice C.pairing (C.groupIndex I) (C.rootBlocks I) (C.rootColumns I)
        let tape := instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
        let ct := Ciphertext.wordWidth C I instructions
        ∀ tail : def_bits S.tailWidth,
          let tailWord := List.ofFn tail
          let issued := setup C I o functionWord (List.ofFn setupPrefix ++ tailWord)
          ∃ enc : def_circuit (I.messageWidth + tape) ct,
            (issued.1.length : ℝ) ≤ budget ∧ (ct : ℝ) ≤ budget ∧ (tape : ℝ) ≤ budget ∧
            (circuitSize enc : ℝ) ≤ budget ∧
            issued.2.length ≤ choice.functionalKeyBound issued.1.length
              (S.issue tailWord).layoutFrame.length (C.pairing.elementLength .two (C.groupIndex I)) ∧
            printEnc (shape, issued.1) = circuitWord enc ∧
            ∀ (x : def_bits I.messageWidth) (r : def_bits tape),
              let rawCt := encrypt C I issued.1 x (List.ofFn r)
              List.ofFn (evalCircuit enc (bitsAppend x r)) = rawCt ∧
                runEnc (shape, issued.1, List.ofFn x, List.ofFn r) = rawCt

theorem thm_fe_1key : Statements.thm_fe_1key := by
  intro B c floor e F P jP hB hP hc hFloor hjP he
  obtain ⟨E₁, hPublic⟩ := lem_public_work B c floor e P jP hB hP hc hFloor hjP he
  let EStar := Theorem.feWorkExponent B c E₁
  let H := Theorem.feRootDegree B c E₁
  have hH : minimumRootDegree B c ≤ H := le_max_left _ _
  obtain ⟨coefficient, hCoefficient, hComputations⟩ := hPublic H hH
  refine ⟨E₁, coefficient, hCoefficient, ?_⟩
  let C_H := Theorem.feEnlargedCoefficient B coefficient
  let YBar₀ := Theorem.feCapacityEnvelope B c floor
  let AStar := Theorem.feAbsorptionExponent EStar C_H YBar₀
  let C : Configuration := ⟨B, F, P, c, jP, ⟨floor, H, e⟩⟩
  let valid : C.Valid := ⟨hB, hP, hjP, he⟩
  obtain ⟨printEnc, hPrint, runEnc, hRun, hByInstance⟩ := hComputations
  have hNativeBounds : NativePaddingData C AStar printEnc runEnc := by
    intro I hI shape budget o f setupPrefix functionWord
    have hMu : 0 < I.security := hI.1
    have hN : 0 < I.messageWidth := hI.2.1
    have hTau : 0 < I.functionCap := hI.2.2.1
    obtain ⟨S, hSetup, hTape, hCt, hWork⟩ := hByInstance I hMu hN hTau o f setupPrefix
    obtain ⟨S', hSetup', hLength⟩ := lem_lengths C I valid hI o f setupPrefix
    have same : S' = S := Option.some.inj (hSetup'.symm.trans hSetup)
    subst S'
    refine ⟨S, hSetup, fun tail => ?_⟩
    obtain ⟨hPk, enc, size, printed, computes⟩ := hWork tail
    let tape := S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    let ct := Ciphertext.wordWidth C I S.plan.instructions
    let issued := setup C I o (List.ofFn (def_code f)) (List.ofFn setupPrefix ++ List.ofFn tail)
    have side : C.matrixSide I = I.matrixWidth B c C.constants := I.routingWidth_eq B c C.constants
    let rawBound := coefficient * (I.innerY B c C.constants : ℝ) ^ E₁ * (C.matrixSide I : ℝ) ^ (2 - gamma B)
    change (issued.1.length : ℝ) ≤ rawBound at hPk
    change (ct : ℝ) ≤ rawBound at hCt
    change (tape : ℝ) ≤ rawBound at hTape
    change (circuitSize enc : ℝ) ≤ rawBound at size
    dsimp only [rawBound] at hPk hCt hTape size
    rw [side] at hPk hCt hTape size
    have sublinear := (thm_fe_sublinear B c floor e E₁ hB.1 hB.2.1 hc hFloor coefficient hCoefficient
      I hMu hN hTau).2
    obtain ⟨pkBound, ctBound, tapeBound, encBound⟩ :=
      sublinear issued.1.length ct tape (circuitSize enc) hPk hCt hTape size
    exact ⟨enc, pkBound, ctBound, tapeBound, encBound, (hLength.2.2 tail).2.1,
      printed, computes⟩
  obtain ⟨width, reserve, nativeFits, nativeSecure⟩ := lem_fe_selective C valid
  have savingPos : 0 < saving B := by
    have gammaPos := (gamma_bounds B hB.1).1
    change 0 < gamma B / 4
    linarith
  have savingLe : saving B ≤ 1 := by
    have ⟨_, lower, upper⟩ := gamma_bounds B hB.1
    change gamma B / 4 ≤ 1
    linarith
  have hA : 1 ≤ AStar := by
    dsimp only [AStar, Theorem.feAbsorptionExponent]
    omega
  have positive (p : FEParameters) (hMu : 0 < p.1) (hN : 0 < p.2.1) (hTau : 0 < p.2.2.1) :
      C.ValidInstance (paddedInstance p) :=
    ⟨hMu, hN, hTau, hB.1, hB.2.1, hc, hFloor, hH⟩
  have nativeWork : PaddedNativeWork C AStar printEnc := by
    intro I shape o f head S prepared budget tape ct tail key
    obtain ⟨S', prepared', data⟩ := hNativeBounds I shape o f head
    have same : S' = S := Option.some.inj (prepared'.symm.trans prepared)
    subst S'
    obtain ⟨enc, pkBound, ctBound, tapeBound, encBound, _, printed, computes⟩ := data tail
    have issued := publicWork_setup_issue valid f head S prepared (List.ofFn tail)
    rw [issued] at pkBound printed computes
    exact ⟨enc, pkBound, ctBound, tapeBound, encBound, printed, fun x r => (computes x r).1⟩
  obtain ⟨key, tail, setupFits⟩ := exists_paddedSetupBounds C valid width nativeFits
  have nativeJoint : ∃ run : PaddedJointInput → List Bool × List Bool,
      ComputableInPolyTime run paddedJointInputEncoding (encProd encBits encBits) ∧
      ∀ (I : Instance), C.ValidInstance I → ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o) tape,
        run ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f), tape) =
          setup C I o (List.ofFn (def_code f)) tape := by
    refine exists_paddedJointNativeSetup_of_terms C valid (rawRootColumnTerms C)
      (computable_rawRootColumnTerms C) ?_
    intro I _ o layout sharing hSharing column
    exact rawRootColumnTerms_eq C I layout sharing hSharing column
  have nativeDecrypt : ∃ run : RawDecryptInput → List Bool,
      ComputableInPolyTime run rawDecryptEncoding encBits ∧
      ∀ (I : Instance) o sk ct, run (((I.security, I.messageWidth, I.functionCap), o), sk, ct) =
        List.ofFn (decrypt C I o sk ct) :=
    ⟨rawDecrypt C, rawDecrypt_polyTime C valid, rawDecrypt_eq C⟩
  obtain ⟨joint, jointPoly, jointExact⟩ := nativeJoint
  obtain ⟨dec, decPoly, decExact⟩ := nativeDecrypt
  have jointTime := paddedJointMachine_polyTime C AStar key jointPoly
  have encTime := paddedEncryptMachine_polyTime C valid AStar (computable_runExactPaddedSource C valid)
  have decTime := paddedDecryptMachine_polyTime C valid key decPoly
  have specs := PaddedMachineSpecifications.mk (C := C) (A := AStar) (key := key) (tail := tail)
    (paddedJointMachine_spec C valid AStar key tail joint jointExact)
    (paddedEncryptMachine_spec C AStar (runExactPaddedSource C) (runExactPaddedSource_eq C valid))
    (paddedDecryptMachine_spec C AStar key dec decExact)
  obtain ⟨data, extra, efficiency, _, _, extend, time, uniform, view⟩ :=
    exists_paddedFamilyConstruction C valid AStar hA savingPos savingLe thm_fe_correct positive
      width key tail nativeFits setupFits jointTime encTime decTime hPrint specs nativeWork
  refine ⟨data, reserve + extra, efficiency, ?_, time, uniform, extend, ?_, ?_⟩
  · intro I hI o
    dsimp only
    rw [paddedFEFamily_of_pos data I.security I.messageWidth I.functionCap o hI.2.1]
    have implementation := data.realizes I hI o
    have budgetFits := w124_budget_ge_four hI.1 hI.2.1 hI.2.2.1 hA savingLe
    exact ⟨fe_correct_of_padded_implementation thm_fe_correct valid hI implementation,
      padded_fe_succinctness rfl budgetFits rfl rfl rfl rfl implementation, implementation⟩
  · exact padded_selective_of_native nativeSecure view
  · exact padded_selective_of_native (cor_fe_selective_common C valid width reserve nativeSecure) view

end Obfuscation

end
