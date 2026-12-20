module

public import Obfuscation.Lib.FE1.PaddedJointQuadSecret
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-!
Checks the joint native key serialization from the live wirings, instruction
and layout words and tabulated quadratic input data.
Outside Lean: cslib-frontier's `delimit`, `unary_to_binary`, `bitsAppend`,
`flatMapToBitsWithInput`, and `ComputableInPolyTime.of_enc_eq`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

theorem jointNatWord_polyTime : ComputableInPolyTime WordParser.natWord encUnary encBits := by
  unfold WordParser.natWord
  have code : ComputableInPolyTime (fun n : ℕ => encNat n) encNat encBits := id'.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.delimit.comp code).comp unary_to_binary

theorem jointInstanceWord_polyTime :
    ComputableInPolyTime (fun p => (instanceOfShape p).word) shapeEncoding encBits := by
  let p := id' (encIn := shapeEncoding)
  exact ((jointNatWord_polyTime.comp p.fst').bitsAppend (jointNatWord_polyTime.comp p.snd'.fst')).bitsAppend
    (jointNatWord_polyTime.comp p.snd'.snd')

abbrev JointNativeInput := (Shape × List Bool) × (List Bool × List Bool) × List JointQuadSecretInput

abbrev jointNativeInputEncoding : JointNativeInput ↪ List Bool :=
  encProd printerEncoding (encProd (encProd encBits encBits) (encList jointQuadSecretInputEncoding))

def jointNativeWords (F : def_pairing) (p : JointNativeInput) : List Bool × List Bool :=
  let (shape, wires) := p.1
  let (instructions, layout) := p.2.1
  let levels := p.2.2
  let pk := (instanceOfShape shape).word ++ wires ++ instructions ++ levels.flatMap (jointQuadPublicWord F ∘ Prod.fst)
  (pk, pk ++ layout ++ levels.flatMap (jointQuadSecretWord F))

theorem jointNativeWords_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (jointNativeWords F) jointNativeInputEncoding (encProd encBits encBits) := by
  let p := id' (encIn := jointNativeInputEncoding)
  let level := snd jointNativeInputEncoding jointQuadSecretInputEncoding
  have publicKeys := flatMapToBitsWithInput (f := fun _ x => jointQuadPublicWord F x.1)
    p.snd'.snd' ((jointQuadPublicWord_polyTime valid).comp level.fst')
  have secretKeys := flatMapToBitsWithInput (f := fun _ x => jointQuadSecretWord F x)
    p.snd'.snd' ((jointQuadSecretWord_polyTime valid).comp level)
  let pk := (((jointInstanceWord_polyTime.comp p.fst'.fst').bitsAppend p.fst'.snd').bitsAppend
    p.snd'.fst'.fst').bitsAppend publicKeys
  exact pk.prod ((pk.bitsAppend p.snd'.fst'.snd').bitsAppend secretKeys)

variable {C : Configuration} {I : Instance} {o : ℕ}

def SetupPlan.jointNativeInput (S : SetupPlan C I o) (tail : List Bool) : JointNativeInput :=
  (((I.security, I.messageWidth, I.functionCap), (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)),
    (S.plan.instructions.word, (S.issue tail).layoutFrame),
      (List.finRange C.levels).map fun t => S.jointQuadSecretInput t tail)

theorem SetupPlan.jointNativeWords_eq (S : SetupPlan C I o) (tail : List Bool) :
    jointNativeWords C.pairing (S.jointNativeInput tail) = ((S.issue tail).publicKey.word, (S.issue tail).word) := by
  have hShape : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold SetupPlan.jointNativeInput jointNativeWords PublicKey.word FunctionalKey.word
  simp only [hShape, List.flatMap_map, Function.comp_def]
  have hPublic : ∀ t : Fin C.levels,
      jointQuadPublicWord C.pairing (S.jointQuadSecretInput t tail).1 = List.ofFn ((S.issue tail).publicKey.levels t) :=
    fun t => S.jointQuadPublicWord_eq t tail
  simp only [hPublic, SetupPlan.jointQuadSecretWord_eq]
  rfl

end Obfuscation.FE1

end
