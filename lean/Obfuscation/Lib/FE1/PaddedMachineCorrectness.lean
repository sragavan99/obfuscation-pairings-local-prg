module

public import Obfuscation.Lib.FE1.PaddedMachineCircuits
import Obfuscation.Lib.FE1.PaddedEndpoint
import Obfuscation.Lib.FE1.PaddedSetupBounds
import Obfuscation.Lib.FE1.PaddedSetupTape
import Obfuscation.Lib.FE1.PublicWorkIssuedKey
import Mathlib.Algebra.Order.Floor.Semiring

/-!
Checks the frozen padded implementation from exact word-machine
refinements, with the true public and functional key bounds, and the exact
native encryption circuit from the issued key.
Outside Lean: cslib-frontier's circuit code constructor, bit-string length
and concatenation equations, and Mathlib's natural-floor inequality.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM
open PublicWorkNetwork

variable {C : Configuration} {A : ℕ} {keyBound tailBound : Polynomial ℕ}
variable {runJoint : PaddedJointInput → List Bool × List Bool}
variable {runEnc : PaddedEncryptInput → List Bool}
variable {runDec : PaddedDecryptInput → List Bool}
variable {printNative : PrinterInput → List Bool}

structure PaddedMachineSpecifications (C : Configuration) (A : ℕ) (key : Polynomial ℕ)
    (tail : Polynomial ℕ) (runJoint : PaddedJointInput → List Bool × List Bool)
    (runEnc : PaddedEncryptInput → List Bool) (runDec : PaddedDecryptInput → List Bool) : Prop where
  joint : ∀ p, C.ValidInstance (paddedInstance p) →
    ∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tail p)),
      let raw := setup C (paddedInstance p) p.2.2.2 (List.ofFn (def_code f)) (List.ofFn j)
      runJoint (p, List.ofFn (def_code f), List.ofFn j) =
        (List.ofFn (BitString.ofList (paddedWidth C A p) raw.1),
          padFunctionalKey (key.eval (paddedJointScale p)) raw.2)
  enc : ∀ p, C.ValidInstance (paddedInstance p) →
    ∀ (pk : def_bits (paddedWidth C A p)) (x : def_bits p.2.1) (r : def_bits (paddedWidth C A p)),
      runEnc (p, List.ofFn pk, List.ofFn x, List.ofFn r) =
        List.ofFn (paddedEncrypt C (paddedInstance p) (paddedWidth C A p) (List.ofFn pk) x (List.ofFn r))
  dec : ∀ p, C.ValidInstance (paddedInstance p) →
    ∀ (sk : def_bits (paddedKeyWidth key p)) (ct : def_bits (paddedWidth C A p)),
      runDec (p, List.ofFn sk, List.ofFn ct) =
        List.ofFn (paddedDecrypt C (paddedInstance p) p.2.2.2 (key.eval (paddedJointScale p))
          (List.ofFn sk) (List.ofFn ct))

/-- The source circuit and native public dimensions at each plan selected
by a supported setup prefix. -/
def PaddedNativeWork (C : Configuration) (A : ℕ) (printNative : PrinterInput → List Bool) : Prop :=
  ∀ (I : Instance), C.ValidInstance I → ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
    (head : def_bits (C.setupPrefixWidth I)) (S : SetupPlan C I o),
    prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head) = some S →
    let budget := FEBudget I.security I.messageWidth I.functionCap A (saving C.generator)
    let tape := S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    let ct := Ciphertext.wordWidth C I S.plan.instructions
    ∀ tail : def_bits S.tailWidth,
      let pk := (S.issue (List.ofFn tail)).publicKey
      ∃ enc : def_circuit (I.messageWidth + tape) ct,
        (pk.word.length : ℝ) ≤ budget ∧ (ct : ℝ) ≤ budget ∧ (tape : ℝ) ≤ budget ∧
        (circuitSize enc : ℝ) ≤ budget ∧
        printNative ((I.security, I.messageWidth, I.functionCap), pk.word) = circuitWord enc ∧
        ∀ x r, List.ofFn (evalCircuit enc (bitsAppend x r)) = encrypt C I pk.word x (List.ofFn r)

abbrev PaddedSetupFits (C : Configuration) (key tail : Polynomial ℕ) : Prop :=
  ∀ I, C.ValidInstance I → ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
    (head : def_bits (C.setupPrefixWidth I)) (S : SetupPlan C I o),
    prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head) = some S →
      let scale := I.security + I.messageWidth + I.functionCap
      S.tailWidth ≤ tail.eval scale ∧
        ∀ coins : def_bits S.tailWidth, (S.issue (List.ofFn coins)).word.length ≤ key.eval scale

namespace PaddedMachineCircuits

variable (M : PaddedMachineCircuits C A keyBound tailBound runJoint runEnc runDec printNative)

abbrev scheme (p : FEParameters) := (M.circuits p).toFE

theorem joint_eq (spec : PaddedMachineSpecifications C A keyBound tailBound runJoint runEnc runDec) (p : FEParameters) (shape : C.ValidInstance (paddedInstance p))
    (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tailBound p)) :
    let raw := setup C (paddedInstance p) p.2.2.2 (List.ofFn (def_code f)) (List.ofFn j)
    let issued := FEJoint (M.scheme p) f j
    issued.1 = BitString.ofList (paddedWidth C A p) raw.1 ∧
      List.ofFn issued.2 = padFunctionalKey (keyBound.eval (paddedJointScale p)) raw.2 := by
  intro raw issued
  have h := M.joint_eval p (def_code f) j
  rw [spec.joint p shape f j] at h
  have hLeft : (List.ofFn (BitString.ofList (paddedWidth C A p) raw.1)).length = paddedWidth C A p :=
    List.length_ofFn
  have hRight : (padFunctionalKey (keyBound.eval (paddedJointScale p)) raw.2).length = paddedKeyWidth keyBound p :=
    length_padFunctionalKey ..
  change evalCircuit (M.circuits p).joint (bitsAppend (def_code f) j) = _ at h
  rw [BitString.ofList_append hLeft hRight, BitString.ofList_ofFn] at h
  have h₁ := congrArg (bitsLeft (n := paddedWidth C A p) (m := paddedKeyWidth keyBound p)) h
  have h₂ := congrArg (bitsRight (n := paddedWidth C A p) (m := paddedKeyWidth keyBound p)) h
  change issued.1 = _ at h₁
  change issued.2 = _ at h₂
  let l := BitString.ofList (paddedWidth C A p) raw.1
  let r := BitString.ofList (paddedKeyWidth keyBound p)
    (padFunctionalKey (keyBound.eval (paddedJointScale p)) raw.2)
  have left : bitsLeft (n := paddedWidth C A p) (m := paddedKeyWidth keyBound p)
      (bitsAppend l r) = l := funext (Fin.append_left l r)
  have right : bitsRight (n := paddedWidth C A p) (m := paddedKeyWidth keyBound p)
      (bitsAppend l r) = r := funext (Fin.append_right l r)
  exact ⟨h₁.trans left, (congrArg List.ofFn (h₂.trans right)).trans (BitString.ofFn_ofList hRight)⟩

theorem enc_eq (spec : PaddedMachineSpecifications C A keyBound tailBound runJoint runEnc runDec) (p : FEParameters) (shape : C.ValidInstance (paddedInstance p))
    (pk : def_bits (paddedWidth C A p)) (x : def_bits p.2.1) (r : def_bits (paddedWidth C A p)) :
    FEEnc (M.scheme p) pk x r =
      paddedEncrypt C (paddedInstance p) (paddedWidth C A p) (List.ofFn pk) x (List.ofFn r) := by
  have h := M.enc_eval p pk x r
  rw [spec.enc p shape, BitString.ofList_ofFn] at h
  exact h

theorem dec_eq (spec : PaddedMachineSpecifications C A keyBound tailBound runJoint runEnc runDec) (p : FEParameters) (shape : C.ValidInstance (paddedInstance p))
    (sk : def_bits (paddedKeyWidth keyBound p)) (ct : def_bits (paddedWidth C A p)) :
    FEDec (M.scheme p) sk ct =
      paddedDecrypt C (paddedInstance p) p.2.2.2 (keyBound.eval (paddedJointScale p))
        (List.ofFn sk) (List.ofFn ct) := by
  have h := M.dec_eval p sk ct
  rw [spec.dec p shape, BitString.ofList_ofFn] at h
  exact h

private theorem exact_compile_code (C : Configuration) (A : ℕ)
    {I : Instance} {o : ℕ} {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (ins : pk.instructions = P.instructions)
    {ct : ℕ} (enc : def_circuit (I.messageWidth +
      pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) ct)
    (printed : printNative ((I.security, I.messageWidth, I.functionCap), pk.word) = circuitWord enc)
    {width cap : ℕ}
    (widthEq : paddedBudgetWidth C.generator A 1 (I.security, I.messageWidth, I.functionCap, o) = width)
    (capEq : paddedBudgetWidth C.generator A 5 (I.security, I.messageWidth, I.functionCap, o) = cap)
    (fit : pk.word.length ≤ width)
    (tapeFit : pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤ width)
    (positive : 0 < I.messageWidth + width) :
    paddedEncryptionPrinterCode C A printNative
        ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (BitString.ofList width pk.word)) =
      (padEncryptionCircuit enc tapeFit width cap ⟨0, positive⟩).code := by
  subst width cap
  exact paddedEncryptionPrinterCode_of_issued C A correct pk ins enc printed fit tapeFit positive

set_option maxHeartbeats 3500000 in
theorem realizes (spec : PaddedMachineSpecifications C A keyBound tailBound runJoint runEnc runDec) (valid : C.Valid) (nativeWork : PaddedNativeWork C A printNative)
    (setupFits : PaddedSetupFits C keyBound tailBound) (p : FEParameters)
    (shape : C.ValidInstance (paddedInstance p)) :
    PaddedFEImplementation C (paddedInstance p) p.2.2.2 (M.scheme p)
      (FEBudget p.1 p.2.1 p.2.2.1 A (saving C.generator)) (keyBound.eval (paddedJointScale p))
      (tailBound.eval (paddedJointScale p)) ∧
      (∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tailBound p)),
        let pk := (FEJoint (M.scheme p) f j).1
        paddedEncryptionPrinterCode C A printNative (p, List.ofFn pk) = ((M.scheme p).compileEnc pk).code) := by
  suffices each : ∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2)
      (j : def_bits (paddedSetupWidth C tailBound p)),
      let E := M.scheme p
      let native := feScheme C (paddedInstance p)
      let functionWord := List.ofFn (def_code f)
      let setupTape := List.ofFn j
      let rawKeys := native.setup p.2.2.2 functionWord setupTape
      let issued := FEJoint E f j
      let budget := FEBudget p.1 p.2.1 p.2.2.1 A (saving C.generator)
      paddedEncryptionPrinterCode C A printNative (p, List.ofFn issued.1) = (E.compileEnc issued.1).code ∧
      ∃ S : SetupPlan C (paddedInstance p) p.2.2.2,
        prepareSetup C (paddedInstance p) p.2.2.2 functionWord setupTape = some S ∧
        S.tailWidth ≤ tailBound.eval (paddedJointScale p) ∧
        let tape := S.plan.instructions.tapeWidth C.pairing (C.groupIndex (paddedInstance p))
          (C.scalarTapeWidth (paddedInstance p))
        let ct := Ciphertext.wordWidth C (paddedInstance p) S.plan.instructions
        (rawKeys.1.length : ℝ) ≤ budget ∧ rawKeys.2.length ≤ keyBound.eval (paddedJointScale p) ∧
        (tape : ℝ) ≤ budget ∧ (ct : ℝ) ≤ budget ∧
        issued.1 = Cslib.BitString.ofList E.pkLen rawKeys.1 ∧
        List.ofFn issued.2 = padFunctionalKey (keyBound.eval (paddedJointScale p)) rawKeys.2 ∧
        readPaddedFunctionalKey (keyBound.eval (paddedJointScale p)) (List.ofFn issued.2) = some rawKeys.2 ∧
        ∃ (fit : tape ≤ E.enc.coins) (source : Fin (p.2.1 + E.enc.coins))
          (enc : def_circuit (p.2.1 + tape) ct),
          (circuitSize enc : ℝ) ≤ budget ∧
          (E.compileEnc issued.1).code = (padEncryptionCircuit enc fit E.ctLen E.encSizeCap source).code ∧
          (∀ x r, List.ofFn (evalCircuit enc (bitsAppend x r)) =
            native.encrypt rawKeys.1 x (List.ofFn r)) ∧
          ∀ x r,
            let rawCt := native.encrypt rawKeys.1 x ((List.ofFn r).take tape)
            let paddedCt := Cslib.BitString.ofList E.ctLen rawCt
            FEEnc E issued.1 x r = paddedCt ∧
            paddedDecrypt C (paddedInstance p) p.2.2.2 (keyBound.eval (paddedJointScale p))
              (List.ofFn issued.2) (List.ofFn paddedCt) = native.decrypt p.2.2.2 rawKeys.2 rawCt by
    exact ⟨⟨rfl, rfl, M.enc_eq spec p shape, M.dec_eq spec p shape, fun f j => (each f j).2⟩,
      fun f j => (each f j).1⟩
  intro f j
  let I := paddedInstance p
  let o := p.2.2.2
  let scale := paddedJointScale p
  let budget := FEBudget p.1 p.2.1 p.2.2.1 A (saving C.generator)
  let head := bitsLeft (n := C.setupPrefixWidth I) (m := tailBound.eval scale) j
  let tail := bitsRight (n := C.setupPrefixWidth I) (m := tailBound.eval scale) j
  have joined : bitsAppend head tail = j := by
    funext i
    refine Fin.addCases (fun s => ?_) (fun s => ?_) i
    · exact Fin.append_left head tail s
    · exact Fin.append_right head tail s
  have hSplit : List.ofFn j = List.ofFn head ++ List.ofFn tail :=
    (congrArg List.ofFn joined.symm).trans (List.ofFn_fin_append head tail)
  obtain ⟨S, prepared⟩ := prepareSetup_some valid shape f (List.ofFn head)
  obtain ⟨tailFit, keyFits⟩ := setupFits I shape o f head S prepared
  let shortTail : def_bits S.tailWidth := fun i => tail (Fin.castLE tailFit i)
  let sk := S.issue (List.ofFn shortTail)
  let tape := S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
  let ct := Ciphertext.wordWidth C I S.plan.instructions
  have hSetup : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn j) = some S := by
    rw [hSplit, prepareSetup_append_exactPrefix valid f head, prepared]
  have hRaw : setup C I o (List.ofFn (def_code f)) (List.ofFn j) = (sk.publicKey.word, sk.word) := by
    have same : S.issue (List.ofFn tail) = sk :=
      (S.issue_take (List.ofFn tail)).symm.trans (congrArg S.issue (ofFn_restrict tailFit tail).symm)
    have hIssue : setup C I o (List.ofFn (def_code f)) (List.ofFn head ++ List.ofFn tail) =
        ((S.issue (List.ofFn tail)).publicKey.word, (S.issue (List.ofFn tail)).word) :=
      publicWork_setup_issue (C := C) (I := I) (o := o) valid f head S prepared (List.ofFn tail)
    calc
      _ = setup C I o (List.ofFn (def_code f)) (List.ofFn head ++ List.ofFn tail) :=
        congrArg (setup C I o (List.ofFn (def_code f))) hSplit
      _ = ((S.issue (List.ofFn tail)).publicKey.word, (S.issue (List.ofFn tail)).word) := hIssue
      _ = _ := congrArg (fun key : FunctionalKey C I o => (key.publicKey.word, key.word)) same
  obtain ⟨enc, pkBudget, ctBudget, tapeBudget, encBudget, printed, hCompute⟩ :=
    nativeWork I shape o f head S prepared shortTail
  let width := paddedWidth C A p
  let cap := paddedCap C A p
  have pkFit : sk.publicKey.word.length ≤ width := Nat.le_floor pkBudget
  have tapeFit : tape ≤ width := Nat.le_floor tapeBudget
  have ctFit : ct ≤ width := Nat.le_floor ctBudget
  have hPositive : 0 < I.messageWidth + width := Nat.add_pos_left shape.2.1 _
  have widthEq : paddedBudgetWidth C.generator A 1 p = width := by
    simpa only [width, paddedWidth, Nat.cast_one, one_mul] using paddedBudgetWidth_eq C.generator valid.1 A 1 p
  have capEq : paddedBudgetWidth C.generator A 5 p = cap :=
    paddedBudgetWidth_eq C.generator valid.1 A 5 p
  have correct := publicWork_prepared_instructions valid shape f (List.ofFn head) prepared
  have hCode : paddedEncryptionPrinterCode C A printNative
      (p, List.ofFn (BitString.ofList width sk.publicKey.word)) =
      (padEncryptionCircuit enc tapeFit width cap ⟨0, hPositive⟩).code := by
    have wh : (I.security, I.messageWidth, I.functionCap, o) = p := by
      rcases p with ⟨mu, N, tau, o⟩
      rfl
    have hW : paddedBudgetWidth C.generator A 1 (I.security, I.messageWidth, I.functionCap, o) = width :=
      congrArg (paddedBudgetWidth C.generator A 1) wh |>.trans widthEq
    have hC : paddedBudgetWidth C.generator A 5 (I.security, I.messageWidth, I.functionCap, o) = cap :=
      congrArg (paddedBudgetWidth C.generator A 5) wh |>.trans capEq
    exact exact_compile_code C A correct sk.publicKey rfl enc printed hW hC pkFit tapeFit hPositive
  let issued := FEJoint (M.scheme p) f j
  have hJoint := M.joint_eq spec p shape f j
  change issued.1 = BitString.ofList width (setup C I o (List.ofFn (def_code f)) (List.ofFn j)).1 ∧
    List.ofFn issued.2 = padFunctionalKey (keyBound.eval scale) (setup C I o (List.ofFn (def_code f)) (List.ofFn j)).2 at hJoint
  rw [hRaw] at hJoint
  have hKeyFit := keyFits shortTail
  have read := read_padFunctionalKey hKeyFit
  have hCompiled :
      (M.scheme p).compileEnc issued.1 = padEncryptionCircuit enc tapeFit width cap ⟨0, hPositive⟩ := by
    change (M.circuits p).compileEnc issued.1 = _
    rw [hJoint.1, M.compileEnc_eq]
    exact paddedCompileEnc_eq_of_code _ _ _ _ _ _ hCode
  constructor
  · change paddedEncryptionPrinterCode C A printNative (p, List.ofFn issued.1) =
      ((M.scheme p).compileEnc issued.1).code
    rw [hCompiled, hJoint.1]
    exact hCode
  dsimp only [feScheme, Scheme.setup, Scheme.encrypt, Scheme.decrypt]
  rw [hRaw]
  refine ⟨S, hSetup, tailFit, pkBudget, hKeyFit, tapeBudget, ctBudget, hJoint.1, hJoint.2, ?_,
    tapeFit, ⟨0, hPositive⟩, enc, encBudget, congrArg Circuit.code hCompiled, hCompute, ?_⟩
  · rw [hJoint.2]
    exact read
  · intro x r
    let rawCt := encrypt C I sk.publicKey.word x ((List.ofFn r).take tape)
    have lengthCt : rawCt.length = ct := issuedCiphertext_length valid S (List.ofFn shortTail) _ x
    have lengthFit : rawCt.length ≤ width := lengthCt.trans_le ctFit
    constructor
    · change FEEnc (M.scheme p) issued.1 x r = BitString.ofList width rawCt
      have transport := congrArg (fun key => FEEnc (M.scheme p) key x r) hJoint.1
      exact transport.trans ((M.enc_eq spec p shape (BitString.ofList width sk.publicKey.word) x r).trans
        (paddedEncrypt_of_issued sk pkFit x (List.ofFn r)))
    · change paddedDecrypt C I o (keyBound.eval scale) (List.ofFn issued.2)
        (List.ofFn (BitString.ofList width rawCt)) = decrypt C I o sk.word rawCt
      exact (congrArg (fun key => paddedDecrypt C I o (keyBound.eval scale) key
        (List.ofFn (BitString.ofList width rawCt))) hJoint.2).trans
        (paddedDecrypt_of_issued sk hKeyFit lengthCt lengthFit)

end PaddedMachineCircuits

end Obfuscation.FE1

end
