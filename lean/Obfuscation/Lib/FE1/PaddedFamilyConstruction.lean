module

public import Obfuscation.Lib.FE1.PaddedMachineResources
public import Obfuscation.Statements.thm_fe_correct
import Obfuscation.Lib.FE1.PaddedViewBounds
import Obfuscation.Lib.FE1.PaddedViewParserReserve
import Obfuscation.Lib.FE1.PaddedViewLaw
import Obfuscation.Lib.FE1.CompilerBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
Checks that exact polynomial-time word machines give the padded family,
including its full description printer, efficiency, and selective-view bridge.
Outside Lean: cslib-frontier's unary comparison, conditional composition,
and the polynomial bound on computation with unary output.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

private theorem paddedFamily_uniform {C : Configuration} {A : ℕ} (data : PaddedFEData C A)
    (positive : ComputableInPolyTime (fun p : FEParameters =>
      FECircuitDescriptions (data.positiveFamily p.1 p.2.1 p.2.2.1 p.2.2.2)) feParameterEncoding encBits)
    (zero : ComputableInPolyTime (fun p : ℕ × ℕ => (data.zeroInputDecoder p.1 p.2).code)
      zeroDecoderParameters Boolean.encCode) : FEUniform (paddedFEFamily C A data) := by
  let p := id' (encIn := feParameterEncoding)
  have isZero := unary_decide_eq p.snd'.fst' (const 0)
  have printer := isZero.ite (emptyInputDescriptions_polyTime data.zeroInputDecoder zero) positive
  refine ⟨_, printer, fun mu N tau o _ _ => ?_⟩
  cases N <;> rfl

set_option maxHeartbeats 2500000 in
theorem exists_paddedFamilyConstruction (C : Configuration) (valid : C.Valid) (A : ℕ)
    (hA : 1 ≤ A) (savingPos : 0 < saving C.generator) (savingLe : saving C.generator ≤ 1)
    (nativeCorrect : Statements.thm_fe_correct)
    (positive : ∀ p : FEParameters, 0 < p.1 → 0 < p.2.1 → 0 < p.2.2.1 →
      C.ValidInstance (paddedInstance p))
    (nativeWidth key tail : Polynomial ℕ)
    (fits : ∀ I, C.ValidInstance I → NativeViewFits C I
      (nativeWidth.eval (I.innerY C.generator C.compression C.constants)))
    (setupFits : PaddedSetupFits C key tail)
    {runJoint : PaddedJointInput → List Bool × List Bool}
    {runEnc : PaddedEncryptInput → List Bool} {runDec : PaddedDecryptInput → List Bool}
    {printNative : PrinterInput → List Bool}
    (hJoint : ComputableInPolyTime runJoint paddedJointInputEncoding (encProd encBits encBits))
    (hEnc : ComputableInPolyTime runEnc paddedEncryptInputEncoding encBits)
    (hDec : ComputableInPolyTime runDec paddedDecryptInputEncoding encBits)
    (hPrint : ComputableInPolyTime printNative printerEncoding encBits)
    (spec : PaddedMachineSpecifications C A key tail runJoint runEnc runDec)
    (native : PaddedNativeWork C A printNative) :
    ∃ (data : PaddedFEData C A) (extra : Polynomial ℕ) (e : ℕ),
      data.keyBound = key ∧ data.setupTailBound = tail ∧
      (∀ mu N tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau N o) →
        let family := paddedFEFamily C A data
        FECorrect (family mu N tau o) ∧ FESuccinct (family mu N tau o) (A + 3) (saving C.generator) ∧
          FEEfficient (family mu N tau o) e) ∧
      PaddedFEPolynomialTime (paddedFEFamily C A data) ∧ FEUniform (paddedFEFamily C A data) ∧
      PaddedViewBridge C (paddedFEFamily C A data) data.keyBound nativeWidth extra := by
  obtain ⟨M⟩ := exists_paddedMachineCircuits C valid A key tail hJoint hEnc hDec hPrint
  obtain ⟨D, Dprint, Dcorrect⟩ := exists_uniformZeroDecoder
  have realized := fun p shape => M.realizes spec valid native setupFits p shape
  let data : PaddedFEData C A :=
    ⟨key, tail, D, Dcorrect, fun I o => M.circuits (I.security, I.messageWidth, I.functionCap, o),
      fun I shape o => (realized (I.security, I.messageWidth, I.functionCap, o) shape).1⟩
  have hUniform : FEUniform (paddedFEFamily C A data) :=
    paddedFamily_uniform data (M.descriptions_polyTime valid) Dprint
  have atPositive := M.polynomialTime valid spec positive hJoint hEnc hDec hPrint
    (fun p shape => (realized p shape).2)
  obtain ⟨e, hResource⟩ := exists_feResourceExponent (M.resourceCharge_polyTime valid)
  obtain ⟨eZero, hZero⟩ := exists_emptyInputEfficiency D Dprint
  obtain ⟨dim, hDim⟩ := exists_paddedViewDimensionBound C valid A key nativeWidth
  obtain ⟨extra, hExtra⟩ := exists_paddedViewReserve C valid dim
  refine ⟨data, extra, max e eZero, rfl, rfl, ?_, ?_, hUniform, ?_⟩
  · intro mu N tau o hMu hTau hClass
    cases N with
    | zero =>
      exact ⟨emptyInputFEWith_correct D Dcorrect mu tau o,
        emptyInputFEWith_succinct D mu tau o (A + 3) savingPos savingLe,
        fe_efficient_mono (by omega) (le_max_right _ _) (hZero mu tau o hMu hTau hClass)⟩
    | succ N =>
      let p : FEParameters := (mu, N + 1, tau, o)
      have shape := positive p hMu (Nat.succ_pos N) hTau
      obtain ⟨implementation, printed⟩ := realized p shape
      have budget := w124_budget_ge_four hMu (Nat.succ_pos N) hTau hA savingLe
      have succinct : PaddedFESuccinctness (M.scheme p) A (saving C.generator) :=
        padded_fe_succinctness rfl budget rfl rfl rfl rfl implementation
      have size : ∀ (f : BoundedCircuit tau (N + 1) o) j,
          circuitSize ((M.scheme p).compileEnc (FEJoint (M.scheme p) f j).1) ≤ paddedCap C A p := by
        intro f j
        exact (succinct.2.2.2.2.2 f j).1.le
      have efficient := efficient_of_resourceCharge (M.scheme p)
        (hResource mu (N + 1) tau o hMu hTau hClass) (M.compares p printed size)
      exact ⟨fe_correct_of_padded_implementation nativeCorrect valid shape implementation,
        fe_succinct_of_w124 savingPos savingLe succinct,
        fe_efficient_mono (by omega) (le_max_left _ _) efficient⟩
  · obtain ⟨runS, hS, runE, hE, runD, hD, printE, hPrintE, machines⟩ := atPositive
    refine ⟨runS, hS, runE, hE, runD, hD, printE, hPrintE, ?_⟩
    intro mu N tau o hMu hN hTau
    rw [paddedFEFamily_of_pos data mu N tau o hN]
    exact machines mu N tau o hMu hN hTau
  · intro I shape Y width cap o f scheme
    let p : FEParameters := (I.security, I.messageWidth, I.functionCap, o)
    let E := M.scheme p
    have hScheme : scheme = E := paddedFEFamily_of_pos data I.security I.messageWidth I.functionCap o shape.2.1
    dsimp only [scheme] at hScheme ⊢
    rw [hScheme]
    obtain ⟨processor, charge, evaluation⟩ := hExtra I o cap width Y E (hDim I shape o ⟨f⟩)
    have implementation := (realized p shape).1
    exact ⟨processor, charge, evaluation, fun x =>
      paddedView_eq_FEView valid shape implementation (fits I shape) f x processor evaluation⟩

end Obfuscation.FE1

end
