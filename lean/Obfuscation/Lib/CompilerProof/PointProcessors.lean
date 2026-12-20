module

public import Obfuscation.Lib.CompilerProof.CutGames
public import Obfuscation.Lib.CompilerProof.PointInput
public import Obfuscation.Lib.CompilerProof.PuncturedCutAssembly
public import Obfuscation.Lib.CompilerProof.ProcessorCosts
public import Obfuscation.Lib.CompilerProof.RecursiveProcessor

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits

/-- The caps required for circuit construction at a point comparison. -/
structure PointCutCaps {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (B M : ℕ) : Prop where
  fits : (I.feAt (i + 2)).pkLen ≤ d.R
  efficient : FEEfficient (I.feAt (i + 2)) B
  encryptor : ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
    (j : def_bits (I.feAt (i + 2)).joint.coins) (key : EncryptionKey d I.generator.wiringWidth (i + 2)),
    resize key.publicKey = (FEJoint (I.feAt (i + 2)) f j).1 → circuitSize (compilePEnc I key) ≤ d.S
  child : ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
    (j : def_bits (I.feAt (i + 2)).joint.coins)
    (left right : EncryptionKey d I.generator.wiringWidth (i + 2)),
    resize left.publicKey = (FEJoint (I.feAt (i + 2)) f j).1 →
    resize right.publicKey = (FEJoint (I.feAt (i + 2)) f j).1 →
    ∀ hole ct, circuitSize (puncturedCutChildCircuit I (i + 1) left right hole ct) ≤ d.S
  dims : 256 * (i + 1 + 1 + d.R + d.S + d.S + d.S) ≤ M
  code : codeWordBound d.S (i + 1) (d.levelOutput n o (i + 1)) ≤ M

/-- A lower-call test takes the exact source code and the two issued-key fields. -/
def PointChildTest {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) (within : i + 2 ≤ n)
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth → Bool)
    (test : def_circuit (SourceCodeWidth d n o (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)) 1) : Prop :=
  ∀ (child : def_circuit (i + 1) (d.R + d.R)) (fit : circuitSize child ≤ d.S)
      (pk : def_bits d.R) (key : def_bits (I.feAt (i + 2)).keyLen),
    let child' : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)) :=
      ⟨child.comapOutputs (Fin.cast (lowerOutput_eq d (o := o) (by omega))),
        (compiler_circuitSize_comapOutputs_cast _ _).trans_le fit⟩
    evalCircuit test (bitsAppend (def_code child') (bitsAppend pk key)) 0 =
      consume child (paddedSecret pk key)

/-- From wire descriptions of the issued keys, tape and challenge ciphertext, reconstruct the
punctured cut, encode the lower source, and feed the fixed test of the rest of the chain. -/
theorem exists_pointObserverCircuit {d : CompilerDimensions} {n o i w B M : ℕ}
    (I : Input d n o) (within : i + 2 ≤ n) (caps : PointCutCaps (i := i) I B M)
    (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
    (slots : PairedSlots I) (hole : def_bits (i + 2))
    (tape : TapeKeyFields w d.d I.generator.wiringWidth (i + 2))
    (readPk : def_circuit w (I.feAt (i + 2)).pkLen)
    (readKey : def_circuit w (I.feAt (i + 2)).keyLen)
    (readCt : def_circuit w d.R)
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth → Bool)
    (test : def_circuit (SourceCodeWidth d n o (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)) 1)
    (hTest : PointChildTest I within consume test) :
    ∃ C : def_circuit w 1,
      circuitGateCost C ≤ 3 * circuitGateCost readPk + circuitGateCost readKey +
        circuitGateCost readCt + 2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3 +
        circuitGateCost test + 1 ∧
      ∀ (x : def_bits w) (j : def_bits (I.feAt (i + 2)).joint.coins),
        evalCircuit readPk x = (FEJoint (I.feAt (i + 2)) f j).1 →
        let pk := evalCircuit readPk x
        let key := fun side => slots.key (tape.tape x) pk side
        evalCircuit C x 0 =
          consume (puncturedCutChildCircuit I (i + 1) (key false) (key true) hole (evalCircuit readCt x))
            (paddedSecret (resize pk) (evalCircuit readKey x)) := by
  let F := I.feAt (i + 2)
  let keyFields (side : Bool) : EncryptionKeyFields w d.d I.generator.wiringWidth (i + 2) :=
    ⟨tape, fun j => .inl (slots.secrets (slots.position side) j), .inl (slots.position side)⟩
  obtain ⟨C₀, hc₀, eq₀⟩ := exists_compilePEncTableCircuit I (keyFields false) readPk caps.fits caps.efficient
  obtain ⟨C₁, hc₁, eq₁⟩ := exists_compilePEncTableCircuit I (keyFields true) readPk caps.fits caps.efficient
  have hOut := lowerOutput_eq d (o := o) (show i + 1 < n by omega)
  obtain ⟨cut, hCut, eqCut⟩ := exists_puncturedCutCodeCircuit (R := d.R) (s := d.S) (t := d.S) (S := d.S)
    hole hOut caps.dims caps.code
  let pk := (resizeCircuit F.pkLen d.R).comp readPk
  let childCode := cut.comp ((C₀.append C₁).append readCt)
  refine ⟨test.comp (childCode.append (pk.append readKey)), ?_, ?_⟩
  · simp only [childCode, pk, circuitGateCost_comp, circuitGateCost_append]
    have h₂ := gateCost_resizeCircuit_le F.pkLen d.R
    omega
  · intro x j issued
    let publicKey := evalCircuit readPk x
    let tapeKey := tape.tape x
    let k (side : Bool) := slots.key tapeKey publicKey side
    let enc (side : Bool) := compilePEnc I (k side)
    have hPk (side : Bool) : resize (k side).publicKey = (FEJoint F f j).1 :=
      (resize_resize_of_le caps.fits _).trans issued
    have encFit (side : Bool) : circuitSize (enc side) ≤ d.S := caps.encryptor f j (k side) (hPk side)
    have countFit (side : Bool) : (enc side).size ≤ d.S :=
      (gateCount_le_circuitSize (enc side)).trans (encFit side)
    have hC₀ : evalCircuit C₀ x = encodeCountedCircuitTable (i + 2) d.S d.R (enc false).code :=
      eq₀ x f j issued (encFit false)
    have hC₁ : evalCircuit C₁ x = encodeCountedCircuitTable (i + 2) d.S d.R (enc true).code :=
      eq₁ x f j issued (encFit true)
    let ciphertext := evalCircuit readCt x
    let child := puncturedCutChildCircuit I (i + 1) (k false) (k true) hole ciphertext
    have hChild : circuitSize child ≤ d.S :=
      caps.child f j (k false) (k true) (hPk false) (hPk true) hole ciphertext
    have hChildCode := eqCut (enc false) (enc true) ciphertext (countFit false) (countFit true) hChild
    change evalCircuit cut _ = def_code
      (⟨child.comapOutputs (Fin.cast hOut),
        (compiler_circuitSize_comapOutputs_cast _ _).trans_le hChild⟩ :
        BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1))) at hChildCode
    simp only [childCode, pk, eval_comp, eval_append, eval_resizeCircuit, hC₀, hC₁]
    change evalCircuit test
      (bitsAppend (evalCircuit cut _) (bitsAppend (resize publicKey) (evalCircuit readKey x))) 0 = _
    rw [hChildCode]
    exact hTest child hChild (resize publicKey) (evalCircuit readKey x)

/-- For the generator comparison, issuance and the selected message are fixed. The encryption
of that message uses the small compiled encryptor and reads the challenge coins from the tape. -/
theorem exists_puncturedPointTapeTest {d : CompilerDimensions} {n o i B M A : ℕ} {delta : ℝ}
    (I : Input d n o) (within : i + 2 ≤ n) (caps : PointCutCaps (i := i) I B M)
    (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
    (slots : PairedSlots I) (hole : def_bits (i + 2)) (msg : def_bits (d.messageWidth (i + 2)))
    (j : def_bits (I.feAt (i + 2)).joint.coins)
    (succinct : FESuccinct (I.feAt (i + 2)) A delta)
    (encCap : circuitSize ((I.feAt (i + 2)).compileEnc (FEJoint (I.feAt (i + 2)) f j).1) ≤ d.R)
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth → Bool)
    (test : def_circuit (SourceCodeWidth d n o (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)) 1)
    (testOK : PointChildTest I within consume test) :
    let F := I.feAt (i + 2)
    let w := punctureKeyWidth d.d I.generator.wiringWidth (i + 2) + d.R
    ∃ C : def_circuit w 1,
      circuitSize C ≤ w + 3 * F.pkLen + F.keyLen + d.messageWidth (i + 2) + d.R +
        2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3 + circuitGateCost test + 5 ∧
      PointTapeTest I.generator F f hole msg (observePuncturedCut slots hole consume) j C := by
  dsimp only
  let F := I.feAt (i + 2)
  let issued := FEJoint F f j
  let W := punctureKeyWidth d.d I.generator.wiringWidth (i + 2)
  let w := W + d.R
  let pk : def_circuit w F.pkLen := literal issued.1
  let key : def_circuit w F.keyLen := literal issued.2
  let readTape := TapeKeyFields.fromEncoding hole (Fin.castAdd d.R : Fin W → Fin w)
  obtain ⟨mkCt, hCt, evalCt⟩ :=
    exists_pointCiphertextCircuit I f j msg (succinct.2.2.2.2.2 f j).2 encCap
  let ct := (Circuit.wiring Boolean.signature (Fin.natAdd W)).comp mkCt
  obtain ⟨C, hCost, hC⟩ := exists_pointObserverCircuit I within caps f slots hole
    readTape pk key ct consume test testOK
  refine ⟨C, ?_, ?_⟩
  · have hCt' : circuitGateCost ct ≤ d.R + d.messageWidth (i + 2) + 2 := by
      simpa only [ct, circuitGateCost_comp, circuitGateCost_wiring, Nat.add_zero] using hCt
    rw [circuitSize_eq_ports_add_gateCost]
    simp only [pk, key, gateCost_literal] at hCost
    change w + 2 + _ ≤ _
    omega
  · intro coins root tape
    let wirings := fun depth : Fin (i + 2 + 1) =>
      I.generator.sampleWiring.run Fin.elim0 (Cslib.BitString.block coins depth)
    let ordinary := TapeKey.regular root wirings
    let punctured := ordinary.puncture I.generator hole rfl
    let word := bitsAppend punctured.encode tape
    have hTape : readTape.tape word = punctured :=
      TapeKeyFields.tape_fromEncoding hole _ _ punctured (left_append _ _) rfl
    have hCt' : evalCircuit ct word = resize (FEEnc F issued.1 msg (resize tape)) := by
      change evalCircuit ((Circuit.wiring Boolean.signature (Fin.natAdd W)).comp mkCt) word = _
      rw [eval_comp, show evalCircuit mkCt word = _ from evalCt punctured.encode tape]
      exact right_append _ _
    have comparison := hC word j (eval_literal issued.1 word)
    dsimp only [pk, key] at comparison
    simp only [eval_literal, hTape, hCt'] at comparison
    change evalCircuit C word 0 = pointTapeObserve I.generator F f msg
      (observePuncturedCut slots hole consume) j word
    simp only [pointTapeObserve, observePuncturedCut, word, left_append, right_append, TapeKey.decode_encode]
    exact comparison

/-- For the FE comparison, the punctured tape is fixed and the issued keys and ciphertext
are projected from the selective transcript. -/
theorem exists_puncturedPointFETest {d : CompilerDimensions} {n o i B M : ℕ}
    (I : Input d n o) (within : i + 2 ≤ n) (caps : PointCutCaps (i := i) I B M)
    (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
    (slots : PairedSlots I) (hole : def_bits (i + 2))
    (tape : TapeKey d.d I.generator.wiringWidth (i + 2))
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth → Bool)
    (test : def_circuit (SourceCodeWidth d n o (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)) 1)
    (testOK : PointChildTest I within consume test) :
    let F := I.feAt (i + 2)
    let w := (F.pkLen + F.keyLen) + F.ctLen
    ∃ C : def_circuit w 1,
      circuitSize C ≤ w + 2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3 + circuitGateCost test + 4 ∧
      ∀ j ct, let issued := FEJoint F f j
        let word := bitsAppend (bitsAppend issued.1 issued.2) ct
        evalCircuit C word 0 = pointFEObserve I.generator F (observePuncturedCut slots hole consume) tape word := by
  dsimp only
  let F := I.feAt (i + 2)
  let w := (F.pkLen + F.keyLen) + F.ctLen
  let pk : def_circuit w F.pkLen := Circuit.wiring Boolean.signature
    (Fin.castAdd F.ctLen ∘ Fin.castAdd F.keyLen)
  let key : def_circuit w F.keyLen := Circuit.wiring Boolean.signature
    (Fin.castAdd F.ctLen ∘ Fin.natAdd F.pkLen)
  let rawCt : def_circuit w F.ctLen := Circuit.wiring Boolean.signature
    (Fin.natAdd (F.pkLen + F.keyLen))
  let ct := (resizeCircuit F.ctLen d.R).comp rawCt
  obtain ⟨C, hCost, hC⟩ := exists_pointObserverCircuit I within caps f slots hole
    (.fixed tape) pk key ct consume test testOK
  refine ⟨C, ?_, ?_⟩
  · rw [circuitSize_eq_ports_add_gateCost]
    have hCt : circuitGateCost ct ≤ 1 := by
      simpa only [ct, rawCt, circuitGateCost_comp, circuitGateCost_wiring, Nat.zero_add] using
        gateCost_resizeCircuit_le F.ctLen d.R
    simp only [pk, key, circuitGateCost_wiring, Nat.mul_zero, Nat.zero_add] at hCost
    omega
  · intro j c
    let issued := FEJoint F f j
    let word := bitsAppend (bitsAppend issued.1 issued.2) c
    have hPk : evalCircuit pk word = issued.1 := by
      change bitsLeft (bitsLeft word) = issued.1
      simp only [word, left_append]
    have hKey : evalCircuit key word = issued.2 := by
      change bitsRight (bitsLeft word) = issued.2
      simp only [word, left_append, right_append]
    have hCt : evalCircuit ct word = resize c := by
      change evalCircuit ((resizeCircuit F.ctLen d.R).comp rawCt) word = _
      rw [eval_comp, eval_resizeCircuit]
      exact congrArg resize (right_append _ _)
    have comparison := hC word j hPk
    dsimp only at comparison
    rw [hPk, hKey, hCt, TapeKeyFields.tape_fixed] at comparison
    change evalCircuit C word 0 = _
    simp only [pointFEObserve, observePuncturedCut, left_append, right_append]
    exact comparison

end Obfuscation.Compiler

namespace Obfuscation

open Cslib.Circuits Compiler

/-- The named compiler supplies all caps for the punctured-cut reduction. -/
theorem compiler_point_cut_caps (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o i : ℕ)
    (within : i + 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    PointCutCaps (i := i) I a.efficiencyExponent (compilerReductionWidth a d) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  have hFe := compiler_level_resources a delta E G resources lambda s n o (i + 2) (by omega) within
  refine ⟨hFe.fits.1, hFe.efficient, ?_,
    fun f j l r hl hr => (compiler_cut_child_sizes a delta E G resources lambda s n o
      (i + 1) (by omega) within f j l r hl hr).2, ?_, ?_⟩
  · intro f j key hPk
    have hPenc := (compiler_child_size_bound a delta E G resources lambda s n o
      (i + 1) (by omega) within f j key hPk).1
    have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
    exact hPenc.trans ((Nat.mul_le_mul_right d.R
      (Nat.pow_le_pow_right (show 0 < d.w by omega) (by omega))).trans
      (compilerDimensions_circuitCaps a lambda n s o).1)
  · have hSlack : 2048 * d.outputSize ≤ M := compiler_output_slack_le_reductionWidth a lambda s n o
    have hSource : d.S ≤ d.outputSize :=
      (compiler_sourceCap_le_dimensionCap a lambda s n o).trans
        (compiler_dimensionCap_le_outputSize a lambda s n o)
    have hCipher : d.R ≤ d.outputSize :=
      (compiler_R_le_dimension_cap a lambda s n o).trans
        (compiler_dimensionCap_le_outputSize a lambda s n o)
    have hArity : i + 2 + d.levelOutput n o (i + 2) ≤ d.S :=
      compiler_level_shape a lambda s n o (i + 2) within
    change 256 * (i + 1 + 1 + d.R + d.S + d.S + d.S) ≤ M
    omega
  · have hCode : codeLength d.S (i + 1) (d.levelOutput n o (i + 1)) ≤ M :=
      (compiler_source_code_widths a lambda s n o (i + 1) (by omega)).2.2
    exact (show codeWordBound d.S (i + 1) (d.levelOutput n o (i + 1)) ≤
      codeLength d.S (i + 1) (d.levelOutput n o (i + 1)) by unfold codeLength; omega).trans hCode

/-- The extra circuit size for a point comparison is uniformly bounded before the lower test. -/
theorem compiler_point_reduction_overheads (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (within : i + 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let F := I.feAt (i + 2)
    let M := compilerReductionWidth a d
    let cutCost := 2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3
    (punctureKeyWidth d.d I.generator.wiringWidth (i + 2) + d.R) + 3 * F.pkLen +
      F.keyLen + d.messageWidth (i + 2) + d.R + cutCost + 5 ≤ M ^ 6 ∧
    ((F.pkLen + F.keyLen) + F.ctLen) + cutCost + 4 ≤ M ^ 6 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let F := I.feAt (i + 2)
  let M := compilerReductionWidth a d
  have hM : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hCube : M ≤ M ^ 3 := Nat.le_pow (by decide)
  have hBudget : 20000 * M ^ 3 ≤ M ^ 6 := by
    rw [show 6 = 3 + 3 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ ((show 20000 ≤ (64 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_left hM _))
  have hPEnc := compiler_penc_table_cost a delta E G resources lambda s n o (i + 2) (by omega) within
  have hFe := compiler_level_resources a delta E G resources lambda s n o (i + 2) (by omega) within
  have hCodec := compiler_level_resource_caps a delta E G resources lambda s n o (i + 2) (by omega) within
  have hW : d.outputSize ≤ M := compiler_outputSize_le_reductionWidth a lambda s n o
  have hMsg : d.messageWidth (i + 2) ≤ M := hCodec.messageWidth.trans hW
  have hR : d.R ≤ M := (compiler_R_le_dimension_cap a lambda s n o).trans
    ((compiler_dimensionCap_le_outputSize a lambda s n o).trans hW)
  have hKey : F.keyLen ≤ M :=
    hFe.fits.2.2.2.1.trans ((compiler_secret_size_caps a lambda s n o).2.2.1.trans
      ((compiler_secretWidth_le_outputSize a lambda s n o).trans hW))
  have hPk : F.pkLen ≤ M := hFe.fits.1.trans hR
  have hCt : F.ctLen ≤ M := hFe.fits.2.1.trans hR
  have hCharge : compilerPunctureCharge d I.generator (i + 2) ≤ M ^ 3 :=
    (compiler_reduction_chargeBounds a delta E G resources lambda s n o (i + 2) (by omega) within).2
  have hTape : punctureKeyWidth d.d I.generator.wiringWidth (i + 2) + d.R ≤ M ^ 3 := by
    dsimp only [compilerPunctureCharge] at hCharge
    change 1 + (i + 2) + (i + 2 + 1) * (d.d + I.generator.wiringWidth) + d.R ≤ M ^ 3
    omega
  change compilePEncTableCost I (i + 2) ≤ 2048 * M ^ 3 at hPEnc
  change
    (punctureKeyWidth d.d I.generator.wiringWidth (i + 2) + d.R) + 3 * F.pkLen + F.keyLen +
      d.messageWidth (i + 2) + d.R + (2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3) + 5 ≤ M ^ 6 ∧
    ((F.pkLen + F.keyLen) + F.ctLen) + (2 * compilePEncTableCost I (i + 2) + 6000 * M ^ 3) + 4 ≤ M ^ 6
  constructor <;> omega

end Obfuscation

end
