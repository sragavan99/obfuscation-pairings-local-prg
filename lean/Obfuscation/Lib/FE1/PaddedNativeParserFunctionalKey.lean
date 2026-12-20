module

public import Obfuscation.Lib.FE1.PaddedNativeParserPublicKey
public import Obfuscation.Lib.FE1.PaddedNativeParserColumns
public import Obfuscation.Lib.FE1.PaddedDecryptLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's option and list composition machines.
Checks exact polynomial-time prefix reading of an arbitrary native functional-key word.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open WordParser Turing.MultiTapeTM ComputableInPolyTime

abbrev RawFunctionalKey := RawPublicKey × RawDecryptLayout × List (List Bool)

abbrev rawFunctionalKeyEncoding : RawFunctionalKey ↪ List Bool :=
  encProd rawPublicKeyEncoding (encProd RawDecryptLayoutEncoding (encList encBits))

abbrev FunctionalKeyInput := (Shape × ℕ) × List Bool

abbrev functionalKeyInputEncoding : FunctionalKeyInput ↪ List Bool :=
  encProd (encProd shapeEncoding encUnary) encBits

def rawKeyLayoutShape (C : Configuration) (p : Shape × ℕ) : LayoutDecryptShape :=
  let I := instanceOfShape p.1
  let q := C.gridLog I
  ((Routing.bM q, Routing.siteCount q), I.messageWidth, p.2)

theorem computable_rawKeyLayoutShape (C : Configuration) :
    ComputableInPolyTime (rawKeyLayoutShape C) (encProd shapeEncoding encUnary) LayoutDecryptShapeEncoding := by
  let shape := fst shapeEncoding encUnary
  have side := (computable_matrixSide C).comp shape
  have sites := unary_mul' side side
  have bits := unary_mul' (const 2) ((computable_gridLog C).comp shape)
  have message := shape.snd'.fst'
  refine ((bits.prod sites).prod (message.prod (snd shapeEncoding encUnary))).of_enc_eq ?_
  intro p
  simp only [rawKeyLayoutShape, Routing.siteCount_eq, Function.comp_apply]
  rfl

def exactRawKeySecretWidths (C : Configuration) (p : InstructionInput) : List ℕ :=
  List.ofFn fun t : Fin C.levels => exactRawLevelSecretWidth C p t.val

theorem computable_exactRawKeySecretWidths (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (exactRawKeySecretWidths C) instructionInputEncoding (encList encNat) := by
  refine (mapConst (List.finRange C.levels) (fun t _ => computable_exactRawLevelSecretWidth C valid t.val)).of_enc_eq ?_
  intro p
  simp only [exactRawKeySecretWidths, List.finRange, List.map_ofFn]
  rfl

def rawFunctionalKey {C : Configuration} {I : Instance} {o : ℕ} (sk : FunctionalKey C I o) : RawFunctionalKey :=
  (rawPublicKey sk.publicKey, rawDecryptLayout sk.layout, List.ofFn fun t => List.ofFn (sk.keys t))

def readRawFunctionalKeyPrefix (C : Configuration) (p : FunctionalKeyInput) : Option (RawFunctionalKey × List Bool) := do
  let (publicKey, tail) ← readRawPublicKeyPrefix C (p.1.1, p.2)
  let (layoutWord, tail) ← readFrame tail
  let layout ← readRawKeyLayout (rawKeyLayoutShape C p.1, layoutWord)
  let (keys, rest) ← readKeyBlocks C.levels (exactRawKeySecretWidths C (p.1.1, publicKey.2.1)) tail
  pure ((publicKey, layout, keys), rest)

theorem computable_readRawFunctionalKeyPrefix (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (readRawFunctionalKeyPrefix C) functionalKeyInputEncoding
      (resultEncoding rawFunctionalKeyEncoding) := by
  let input := functionalKeyInputEncoding
  let pub := encProd rawPublicKeyEncoding encBits
  let frame := encProd encBits encBits
  let key := encProd (encList encBits) encBits
  let afterPub := encProd input pub
  let afterFrame := encProd afterPub frame
  let afterLayout := encProd afterFrame RawDecryptLayoutEncoding
  have base := id' (encIn := input)
  unfold readRawFunctionalKeyPrefix
  apply computable_bindOption ((computable_readRawPublicKeyPrefix C valid).comp (base.fst'.fst'.prod base.snd'))
  apply computable_bindOption (computable_readFrame.comp (snd input pub).snd')
  have layoutShape := (computable_rawKeyLayoutShape C).comp (fst afterPub frame).fst'.fst'
  have payload := (snd afterPub frame).fst'
  apply computable_bindOption (computable_readRawKeyLayout.comp (layoutShape.prod payload))
  have start := (fst afterFrame RawDecryptLayoutEncoding).fst'.fst'.fst'.fst'
  have instructions := (fst afterFrame RawDecryptLayoutEncoding).fst'.snd'.fst'.snd'.fst'
  have suffix := (fst afterFrame RawDecryptLayoutEncoding).snd'.snd'
  have widths := (computable_exactRawKeySecretWidths C valid).comp (start.prod instructions)
  apply computable_bindOption ((computable_readBinaryKeyBlocks C.levels).comp (widths.prod suffix))
  have publicKey := (fst afterLayout key).fst'.fst'.snd'.fst'
  have layout := (fst afterLayout key).snd'
  have keys := (snd afterLayout key).fst'
  have rest := (snd afterLayout key).snd'
  exact (optionSome _).comp ((publicKey.prod (layout.prod keys)).prod rest)

theorem readRawFunctionalKeyPrefix_eq (C : Configuration) (I : Instance) (o : ℕ) (word : List Bool) :
    readRawFunctionalKeyPrefix C (((I.security, I.messageWidth, I.functionCap), o), word) =
      mapParsed rawFunctionalKey (FunctionalKey.read C I o) word := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold readRawFunctionalKeyPrefix FunctionalKey.read
  simp only [readRawPublicKeyPrefix_eq, mapParsed]
  cases pk : PublicKey.read C I word with
  | none => simp
  | some a =>
    rcases a with ⟨publicKey, tail⟩
    simp only [Option.map_some, bind, Option.bind_some]
    cases frame : readFrame tail with
    | none => simp
    | some a =>
      rcases a with ⟨payload, tail⟩
      simp only [Option.bind_some, rawKeyLayoutShape, hI, readRawKeyLayout_eq]
      cases layout : readKeyLayoutWord (C.gridLog I) I.messageWidth o payload with
      | none => simp
      | some layout =>
        simp only [Option.map_some, Option.bind_some, rawPublicKey]
        have widths : exactRawKeySecretWidths C ((I.security, I.messageWidth, I.functionCap), publicKey.instructions.raw) =
              List.ofFn (fun t => groupMatrixLength C.pairing (C.groupIndex I) .two
                (publicKey.instructions.columns (C := C) (I := I) t) 3) := by
          unfold exactRawKeySecretWidths
          congr 1
          funext t
          exact exactRawLevelSecretWidth_eq_native C I publicKey.instructions t
        rw [widths, readKeyBlocks_eq_readFields]
        cases hK : readFields C.levels (fun t => readFixed (groupMatrixLength C.pairing (C.groupIndex I) .two
          (publicKey.instructions.columns (C := C) (I := I) t) 3)) tail <;>
          simp [mapParsed, hK, rawFunctionalKey, rawPublicKey]

end Obfuscation.FE1.PublicWorkNetwork

end
