module

public import Obfuscation.Lib.FE1.PublicWorkNetwork
public import Obfuscation.Defs.FE1.Encrypt
import Obfuscation.Lib.CompilerProof.UniformMetadata
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's `Circuit.evalOutputs_code`,
`Circuits.computableInPolyTime_evalOutputs`, unary-power and logarithm
laws, and the polynomial-time product and composition rules.
Uses Lean's `List.ofFn_add`.

Checks the common running machine obtained from a checked printer and the
polynomial-time public dimensions of the encryption network.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM

abbrev Shape := ℕ × ℕ × ℕ
abbrev shapeEncoding : Shape ↪ List Bool := encProd encUnary (encProd encUnary encUnary)
abbrev PrinterInput := Shape × List Bool
abbrev printerEncoding : PrinterInput ↪ List Bool := encProd shapeEncoding encBits
abbrev RunnerInput := Shape × List Bool × List Bool × List Bool
abbrev runnerEncoding : RunnerInput ↪ List Bool :=
  encProd shapeEncoding (encProd encBits (encProd encBits encBits))

def runPrinted (print : PrinterInput → List Bool) (p : RunnerInput) : List Bool :=
  evalOutputs Boolean.interpretation false (projectCodeDecoder.decode (print (p.1, p.2.1)))
    (p.2.2.1 ++ p.2.2.2)

theorem computable_runPrinted (print : PrinterInput → List Bool)
    (hPrint : ComputableInPolyTime print printerEncoding encBits) :
    ComputableInPolyTime (runPrinted print) runnerEncoding encBits := by
  open ComputableInPolyTime in
  have hShape := fst shapeEncoding (encProd encBits (encProd encBits encBits))
  have hWords := snd shapeEncoding (encProd encBits (encProd encBits encBits))
  have hCode := computable_projectCodeDecoder.comp (hPrint.comp (hShape.prod hWords.fst'))
  have hInput := bitsToList.comp (ComputableInPolyTime.bitsAppend hWords.snd'.fst' hWords.snd'.snd')
  exact listToBits.comp (Circuits.computableInPolyTime_evalOutputs Boolean.interpretation false hCode hInput)

theorem runPrinted_word (print : PrinterInput → List Bool) (p : PrinterInput)
    {n m o : ℕ} (E : def_circuit (n + m) o) (x : def_bits n) (t : def_bits m)
    (h : print p = circuitWord E) :
    runPrinted print (p.1, p.2, List.ofFn x, List.ofFn t) =
      List.ofFn (evalCircuit E (bitsAppend x t)) := by
  unfold runPrinted
  dsimp only
  rw [h, circuitWord, projectCodeDecoder.decode_enc]
  have hLeft (i : Fin n) :
      Fin.append x t (Fin.castLE (Nat.le_add_right n m) i) = x i :=
    Fin.append_left x t i
  simpa only [List.ofFn_add, bitsAppend, hLeft, Fin.append_right] using
    Circuit.evalOutputs_code E Boolean.interpretation false (bitsAppend x t)

/-- Read the triple in the order used by the frozen public printer. -/
def instanceOfShape (p : Shape) : Instance := ⟨p.1, p.2.1, p.2.2⟩

theorem computable_innerY (C : Configuration) :
    ComputableInPolyTime
      (fun p : Shape => (instanceOfShape p).innerY C.generator C.compression C.constants)
      shapeEncoding encUnary := by
  unfold Instance.innerY Instance.innerYAtDepth Theorem.nextPowerOfTwo
  apply ComputableInPolyTime.unary_pow_clog_const
  polytime [instanceOfShape, shapeEncoding]

theorem computable_outputBaseFloor (C : Configuration) :
    ComputableInPolyTime
      (fun p : Shape => (instanceOfShape p).outputBaseFloor C.generator C.compression C.constants)
      shapeEncoding encUnary := by
  have y := computable_innerY C
  polytime [Instance.outputBaseFloor, instanceOfShape, shapeEncoding]

theorem computable_outputBase (C : Configuration) :
    ComputableInPolyTime
      (fun p : Shape => (instanceOfShape p).outputBase C.generator C.compression C.constants)
      shapeEncoding encUnary := by
  unfold Instance.outputBase Theorem.nextPowerOfTwo
  exact ComputableInPolyTime.unary_pow_clog_const (computable_outputBaseFloor C) 2 2

theorem computable_matrixSide (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.matrixSide (instanceOfShape p)) shapeEncoding encUnary := by
  simp only [Instance.routingWidth_eq, Instance.matrixWidth]
  exact (ComputableInPolyTime.unary_pow _).comp (computable_outputBase C)

theorem computable_nativeLength (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.nativeLength (instanceOfShape p)) shapeEncoding encUnary :=
  (ComputableInPolyTime.unary_pow _).comp (computable_outputBase C)

theorem computable_groupW (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.groupW (instanceOfShape p)) shapeEncoding encUnary := by
  have y := computable_innerY C
  have width := computable_matrixSide C
  simp only [Instance.routingWidth_eq] at width
  change ComputableInPolyTime (fun p : Shape =>
    (instanceOfShape p).innerY C.generator C.compression C.constants +
      Nat.clog 2 (2 * (instanceOfShape p).matrixWidth C.generator C.compression C.constants + 2))
    shapeEncoding encUnary
  polytime

theorem computable_groupIndex (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.groupIndex (instanceOfShape p)) shapeEncoding encUnary := by
  have w := computable_groupW C
  change ComputableInPolyTime (fun p : Shape =>
    Instance.groupInitial C.implementation C.groupExponent * C.groupW (instanceOfShape p) ^ (4 * C.groupExponent))
    shapeEncoding encUnary
  polytime

theorem computable_drawBits (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.scalarTapeWidth (instanceOfShape p)) shapeEncoding encUnary := by
  have w := computable_groupW C
  have κ := computable_groupIndex C
  change ComputableInPolyTime (fun p : Shape =>
    C.implementation.upperOrderCoefficient * C.groupIndex (instanceOfShape p) +
      2 * C.groupW (instanceOfShape p) ^ 4) shapeEncoding encUnary
  polytime

theorem computable_shares (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.shares (instanceOfShape p)) shapeEncoding encUnary := by
  have y := computable_innerY C
  change ComputableInPolyTime (fun p : Shape =>
    (instanceOfShape p).innerY C.generator C.compression C.constants ^ 5 - 1 + 1)
    shapeEncoding encUnary
  polytime

theorem computable_gridLog (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.gridLog (instanceOfShape p)) shapeEncoding encUnary := by
  have floor := computable_outputBaseFloor C
  change ComputableInPolyTime (fun p : Shape =>
    Nat.clog 2 ((instanceOfShape p).outputBaseFloor C.generator C.compression C.constants) *
      (stretchDenominator C.generator + 1)) shapeEncoding encUnary
  polytime

theorem computable_wiringWidth (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.wiringWidth (instanceOfShape p)) shapeEncoding encUnary := by
  have length := computable_nativeLength C
  have side := computable_matrixSide C
  change ComputableInPolyTime (fun p : Shape =>
    SPRG.tapeWiringLength (C.nativeLength (instanceOfShape p)) C.generator.arity
      C.constants.tapeExponent (C.matrixSide (instanceOfShape p))) shapeEncoding encUnary
  polytime [SPRG.tapeWiringLength, SPRG.publicFieldLength, SPRG.tapeLength, SPRG.logLength,
    SPRG.slotWiringLength, SPRG.rowWidth, SPRG.addressWidth, SPRG.framedWidth]

theorem computable_seedTapeWidth (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.seedTapeWidth (instanceOfShape p)) shapeEncoding encUnary := by
  have length := computable_nativeLength C
  change ComputableInPolyTime (fun p : Shape =>
    SPRG.tapeLength (C.nativeLength (instanceOfShape p)) C.constants.tapeExponent) shapeEncoding encUnary
  polytime [SPRG.tapeLength, SPRG.logLength]

theorem computable_padBits (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.padBits (instanceOfShape p)) shapeEncoding encUnary := by
  have bits := computable_drawBits C
  change ComputableInPolyTime (fun p : Shape =>
    2 * (6 * 32 * (2 * C.scalarTapeWidth (instanceOfShape p) + 1)) * C.scalarTapeWidth (instanceOfShape p))
    shapeEncoding encUnary
  polytime

theorem computable_extendedWidth (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.extendedWidth (instanceOfShape p)) shapeEncoding encUnary :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encUnary (encProd encUnary encUnary)).fst'
    (computable_padBits C)

theorem computable_inputSplitWidth (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.inputSplitWidth (instanceOfShape p)) shapeEncoding encUnary := by
  have y := computable_innerY C
  have width := computable_extendedWidth C
  change ComputableInPolyTime (fun p : Shape =>
    ((instanceOfShape p).innerY C.generator C.compression C.constants ^ 5 - 1) *
      C.extendedWidth (instanceOfShape p)) shapeEncoding encUnary
  polytime

private theorem computable_formulaBound (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.formulaBound (instanceOfShape p)) shapeEncoding encUnary := by
  open OpenPower in
  let aux (p : Shape) :=
    formulaAuxLength (C.scalarTapeWidth (instanceOfShape p)) (C.groupW (instanceOfShape p))
      ((instanceOfShape p).shareCount C.generator C.compression C.constants)
  have ell := computable_drawBits C
  have w := computable_groupW C
  have y := computable_innerY C
  have auxTime : ComputableInPolyTime aux shapeEncoding encUnary := by
    change ComputableInPolyTime (fun p : Shape =>
      let ell := C.scalarTapeWidth (instanceOfShape p)
      let w := C.groupW (instanceOfShape p)
      let hs := (instanceOfShape p).innerY C.generator C.compression C.constants ^ 5
      2 ^ 16 * (1 + (2 * ell + 2 * w ^ 4 + 8 + Nat.clog 2 (hs + 1)) + hs + ell))
      shapeEncoding encUnary
    polytime
  have root := ComputableInPolyTime.unary_pow_clog_const auxTime 2 2
  have power := (ComputableInPolyTime.unary_pow 128).comp root
  have scaled := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (2 ^ 385)) power
  apply scaled.of_enc_eq
  intro p
  change encUnary (2 ^ (384 + 128 * Nat.clog 2 (aux p) + 1)) =
    encUnary (2 ^ 385 * (2 ^ Nat.clog 2 (aux p)) ^ 128)
  rw [← pow_mul, ← pow_add]
  have h : 384 + 128 * Nat.clog 2 (aux p) + 1 =
      385 + Nat.clog 2 (aux p) * 128 := by omega
  rw [h]

theorem computable_matrixTypes (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.matrixTypes (instanceOfShape p)) shapeEncoding encUnary := by
  open ExpGarbling LocalVariables OpenPower Sharing in
  let q (p : Shape) := C.gridLog (instanceOfShape p)
  let ell (p : Shape) := C.scalarTapeWidth (instanceOfShape p)
  let w (p : Shape) := C.groupW (instanceOfShape p)
  let h (p : Shape) := C.sharingIndex (instanceOfShape p)
  let S (p : Shape) := C.formulaBound (instanceOfShape p)
  open ComputableInPolyTime in
  have hq : ComputableInPolyTime q shapeEncoding encUnary := computable_gridLog C
  have hell : ComputableInPolyTime ell shapeEncoding encUnary := computable_drawBits C
  have hw : ComputableInPolyTime w shapeEncoding encUnary := computable_groupW C
  have hS : ComputableInPolyTime S shapeEncoding encUnary := computable_formulaBound C
  have hh : ComputableInPolyTime h shapeEncoding encUnary := by
    refine (unary_sub' (computable_shares C) (const 1)).of_enc_eq ?_
    intro p
    rw [Configuration.shares, Nat.add_sub_cancel]
  have bM : ComputableInPolyTime (fun p => Routing.bM (q p)) shapeEncoding encUnary :=
    unary_mul' (const 2) hq
  have d : ComputableInPolyTime (fun p => Routing.D (q p)) shapeEncoding encUnary :=
    unary_add' (const 1) (unary_mul' (const 4) bM)
  have wire : ComputableInPolyTime (fun p => wireCoinCount (q p) (ell p)) shapeEncoding encUnary :=
    unary_mul' d (unary_add' (unary_mul' (const 4) hell) (const 1))
  have am : ComputableInPolyTime (fun p => AM (q p) (ell p)) shapeEncoding encUnary :=
    unary_mul' d (unary_add' (unary_mul' (const 65) (unary_add' (unary_mul' (const 2) hell) (const 1))) (const 1))
  have mw : ComputableInPolyTime (fun p => maskWidth (ell p) (w p)) shapeEncoding encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hell) (unary_mul' (const 2) ((unary_pow 4).comp hw))) (const 8)
  have masks := unary_mul' am mw
  have opened : ComputableInPolyTime (fun p => encodedBitCount (q p) (ell p) (w p) (h p + 1))
      shapeEncoding encUnary :=
    unary_mul' am (unary_add' mw ((unary_clog_const 2).comp (unary_add' (unary_add' hh (const 1)) (const 1))))
  have j : ComputableInPolyTime (fun p => JLoc (q p) (ell p) (w p)) shapeEncoding encUnary :=
    unary_add' (unary_mul' (unary_add' (const 1) bM) wire) masks
  have n := unary_sub' (unary_mul' (const 2) hS) (const 2)
  have scalar := unary_mul' (unary_add' n (const 1)) (unary_add' n (const 2))
  have mentions := unary_sub' ((unary_pow 3).comp (unary_add' hh (const 1))) ((unary_pow 3).comp hh)
  have leaves := unary_mul' (unary_mul' scalar (unary_add' j (const 1))) mentions
  have edges := unary_add' leaves (unary_sub' leaves (const 1))
  have slots := unary_add' ((unary_pow 2).comp (unary_add' n (const 2))) (unary_mul' scalar edges)
  exact unary_add' (unary_add' wire masks) (unary_mul' opened slots)

theorem computable_seedBlockCount (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.seedBlockCount (instanceOfShape p)) shapeEncoding encUnary :=
  ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (computable_shares C) (computable_matrixTypes C))
    (computable_matrixSide C)

end Obfuscation.FE1.PublicWorkNetwork

end
