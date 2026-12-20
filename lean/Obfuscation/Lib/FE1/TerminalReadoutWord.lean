module

public import Obfuscation.Lib.FE1.TerminalCiphertextWord
public import Obfuscation.Lib.FE1.TerminalInstructionWord
public import Obfuscation.Lib.FE1.PublicWorkOmissions
public import Obfuscation.Defs.FE1.OrderTerminal
import Obfuscation.Lib.FE1.PublicWorkKeyFields
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Checks the live terminal serialization, including the repeated public key,
the layout, the root matrix and exactly the written ciphertext fields.
Outside Lean: cslib-frontier's `ComputableInPolyTime.flatMapToBitsWithInput`,
`bitsAppend`, `bitsFlatten`, and unary arithmetic, and Lean's
list lookup and concatenation laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding

abbrev TerminalReadoutInput := InstructionInput × List Bool × List (List Bool) × List Bool × List (List Bool)

abbrev terminalReadoutEncoding : TerminalReadoutInput ↪ List Bool :=
  encProd instructionInputEncoding (encProd Turing.MultiTapeTM.encBits (encProd (encList Turing.MultiTapeTM.encBits)
    (encProd Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encBits))))

/-- Parse the complete word into its public key, functional entries and sent ciphertext. -/
def terminalLevelReadout (C : Configuration) (p : TerminalReadoutInput) (t : ℕ) :
    List Bool × List Bool × List Bool :=
  let I := instanceOfShape p.1.1
  let dims := pairingPublicWidths C.implementation (C.groupIndex I)
  let one := dims.getD 2 0
  let two := dims.getD 3 0
  let u := rawFirstWidth C p.1 t
  let v := rawSecondWidth C p.1 t
  let pk := rawLevelKeyWidth C p.1 t
  let ct := 3 * one + (u * one + ((2 * v + 2 * u) * one + v * two))
  let word := p.2.2.2.2.getD t []
  let keys := word.length - ct - pk
  (word.take pk, terminalSlice word pk keys,
    terminalSentWord one two u v (rawSecondIndices C p.1 t false) (word.drop (pk + keys)))

/-- Serialize the view from the live instruction records and complete level words. -/
def terminalRawView (C : Configuration) (p : TerminalReadoutInput) : List Bool :=
  let parts := (List.finRange C.levels).map fun t => terminalLevelReadout C p t.val
  let pk := (instanceOfShape p.1.1).word ++ p.2.2.1.flatten ++ terminalRawInstructionWord p.1.2 ++
    parts.flatMap Prod.fst
  pk ++ (pk ++ p.2.1 ++ parts.flatMap (Prod.fst ∘ Prod.snd)) ++
    (p.2.2.2.1 ++ parts.flatMap (Prod.snd ∘ Prod.snd))

private theorem terminalLevelReadout_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => terminalLevelReadout C p t) terminalReadoutEncoding
      (encProd Turing.MultiTapeTM.encBits (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) := by
  let inp := id' (encIn := terminalReadoutEncoding)
  have dims := (computable_keyGroupWidths C valid).comp inp.fst'.fst'
  have hOne := listGetDWithInput dims (const 2) 0
  have hTwo := listGetDWithInput dims (const 3) 0
  have hU := (computable_rawFirstWidth C valid t).comp inp.fst'
  have hV := (computable_rawSecondWidth C valid t).comp inp.fst'
  have hPk := (computable_rawLevelKeyWidth C valid t).comp inp.fst'
  have hCt := unary_add' (unary_mul' (const 3) hOne) (unary_add' (unary_mul' hU hOne)
    (unary_add' (unary_mul' (unary_add' (unary_mul' (const 2) hV) (unary_mul' (const 2) hU)) hOne)
      (unary_mul' hV hTwo)))
  have hWord := listGetDWithInput inp.snd'.snd'.snd'.snd' (const t) []
  have hKeys := unary_sub' (unary_sub' (length_bits_comp hWord) hCt) hPk
  have hEasy := (computable_rawSecondIndices C valid t false).comp inp.fst'
  exact (bitsTakeWithInput hWord hPk).prod ((terminalSlice_polyTime hWord hPk hKeys).prod
    (terminalSentWord_polyTime hOne hTwo hU hV hEasy (bitsDropWithInput hWord (unary_add' hPk hKeys))))

/-- The live readout runs in polynomial time over the raw records and words. -/
theorem terminalRawView_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (terminalRawView C) terminalReadoutEncoding Turing.MultiTapeTM.encBits := by
  let levels := List.finRange C.levels
  let inp := id' (encIn := terminalReadoutEncoding)
  have hInstance := computable_instanceWord.comp inp.fst'.fst'
  have hWiring := bitsFlatten inp.snd'.snd'.fst'
  have hInstructions := terminalRawInstructionWord_polyTime.comp inp.fst'.snd'
  have pubs := bitsFlatten (mapConst levels (fun t _ => (terminalLevelReadout_polyTime C valid t.val).fst'))
  have keys := bitsFlatten (mapConst levels (fun t _ => (terminalLevelReadout_polyTime C valid t.val).snd'.fst'))
  have sent := bitsFlatten (mapConst levels (fun t _ => (terminalLevelReadout_polyTime C valid t.val).snd'.snd'))
  have pk := ((hInstance.bitsAppend hWiring).bitsAppend hInstructions).bitsAppend pubs
  refine ((pk.bitsAppend ((pk.bitsAppend inp.snd'.fst').bitsAppend keys)).bitsAppend
    (inp.snd'.snd'.snd'.fst'.bitsAppend sent)).of_enc_eq ?_
  intro p
  simp only [terminalRawView, levels, List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def, id_eq]

set_option maxHeartbeats 600000 in
private theorem terminalLevelReadout_eq {C : Configuration} {I : Instance} {o : ℕ}
    (S : SetupPlan C I o) (correct : S.plan.InstructionsCorrect) (words : S.plan.CompleteLevelWords)
    (matrix : MatrixBWord C I) (t : Fin C.levels) :
    let v := S.plan.splitCompleteLevel t (words t)
    let omissions := S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
    terminalLevelReadout C (((I.security, I.messageWidth, I.functionCap), S.plan.instructions.raw),
      delimit (keyLayoutWord o S.layout), List.ofFn (List.ofFn ∘ S.wirings), List.ofFn matrix,
      List.ofFn fun j => List.ofFn (words j)) t.val =
      (List.ofFn v.publicKey, List.ofFn v.keys, (PartialQuadWords.erase (quadSplitCiphertext v.ciphertext) omissions).word) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let u := S.plan.firstWidth t
  let v := S.plan.secondWidth t
  let Q := S.plan.columns t
  let w := words t
  let pk := quadPublicKeyLength F κ u v
  let key := groupMatrixLength F κ .two Q 3
  let ct := quadCiphertextLength F κ u v
  let tail : def_bits (key + ct) := bitsRight (n := pk) w
  have hWord : (List.ofFn fun j => List.ofFn (words j)).getD t.val [] = List.ofFn w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using t.isLt)]
    simp only [List.getElem_ofFn, Option.getD_some]
    rfl
  have split {a b : ℕ} (z : def_bits (a + b)) :
      List.ofFn z = List.ofFn (bitsLeft (m := b) z) ++ List.ofFn (bitsRight (n := a) z) := by
    rw [← List.ofFn_fin_append]
    apply congrArg List.ofFn
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact (Fin.append_left (bitsLeft z) (bitsRight z) j).symm
    · exact (Fin.append_right (bitsLeft z) (bitsRight z) j).symm
  have whole : List.ofFn w = List.ofFn (bitsLeft (m := key + ct) w) ++
      (List.ofFn (bitsLeft (m := ct) tail) ++ List.ofFn (bitsRight (n := key) tail)) := by
    exact (split w).trans (congrArg (List.ofFn (bitsLeft (m := key + ct) w) ++ ·) (split tail))
  have keyLen : (List.ofFn w).length - ct - pk = key := by
    rw [List.length_ofFn]
    change pk + (key + ct) - ct - pk = key
    omega
  have publicWord : (List.ofFn w).take pk = List.ofFn (bitsLeft (m := key + ct) w) := by
    rw [whole, List.take_left' List.length_ofFn]
  have keyWord : terminalSlice (List.ofFn w) pk key = List.ofFn (bitsLeft (m := ct) tail) := by
    rw [terminalSlice, whole, List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
  have ctWord : (List.ofFn w).drop (pk + key) = List.ofFn (bitsRight (n := key) tail) := by
    rw [whole, ← List.drop_drop, List.drop_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  unfold terminalLevelReadout
  dsimp only
  rw [show instanceOfShape (I.security, I.messageWidth, I.functionCap) = I by cases I; rfl,
    pairingPublicWidths_eq, rawFirstWidth_eq_native correct t, rawSecondWidth_eq_native correct t,
    rawLevelKeyWidth_eq_native correct t, rawEasyIndices_eq_native correct t, hWord]
  change ((List.ofFn w).take pk, terminalSlice (List.ofFn w) pk ((List.ofFn w).length - ct - pk),
    terminalSentWord (F.elementLength .one κ) (F.elementLength .two κ) u v _
      ((List.ofFn w).drop (pk + ((List.ofFn w).length - ct - pk)))) = _
  rw [keyLen, publicWord, keyWord, ctWord, terminalSentWord_eq]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem terminalRawView_eq {C : Configuration} {I : Instance} {o : ℕ}
    (S : SetupPlan C I o) (correct : S.plan.InstructionsCorrect)
    (matrix : MatrixBWord C I) (words : S.plan.CompleteLevelWords) :
    terminalRawView C (((I.security, I.messageWidth, I.functionCap), S.plan.instructions.raw),
      delimit (keyLayoutWord o S.layout), List.ofFn (List.ofFn ∘ S.wirings), List.ofFn matrix,
      List.ofFn fun j => List.ofFn (words j)) = S.orderViewWord matrix words := by
  let p : TerminalReadoutInput := (((I.security, I.messageWidth, I.functionCap), S.plan.instructions.raw),
    delimit (keyLayoutWord o S.layout), List.ofFn (List.ofFn ∘ S.wirings), List.ofFn matrix,
    List.ofFn fun j => List.ofFn (words j))
  have instanceEq : instanceOfShape p.1.1 = I := by cases I; rfl
  have levels : (fun t : Fin C.levels => terminalLevelReadout C p t.val) = fun t =>
      let quad := S.plan.splitCompleteLevel t (words t)
      (List.ofFn quad.publicKey, List.ofFn quad.keys,
        (PartialQuadWords.erase (quadSplitCiphertext quad.ciphertext)
          (S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)).word) :=
    funext (terminalLevelReadout_eq S correct words matrix)
  have hInstructions : terminalRawInstructionWord p.1.2 = S.plan.instructions.word :=
    terminalRawInstructionWord_eq _
  have hWirings : p.2.2.1.flatten = (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings) := by
    change (List.ofFn (List.ofFn ∘ S.wirings)).flatten = _
    simp only [List.ofFn_eq_map, List.flatten_eq_flatMap, List.flatMap_map, id_eq, Function.comp_def]
  have hLayout : p.2.1 = delimit (keyLayoutWord o S.layout) := by
    dsimp only [p, Prod.fst, Prod.snd]
  have hMatrix : p.2.2.2.1 = List.ofFn matrix := by
    dsimp only [p, Prod.fst, Prod.snd]
  change terminalRawView C p = _
  unfold terminalRawView
  rw [levels, instanceEq, hInstructions, hWirings]
  unfold SetupPlan.orderViewWord viewWord FunctionalKey.word FunctionalKey.layoutFrame ciphertextWord
  simp only [List.flatMap_map, Function.comp_def, PublicKey.word]
  let quad := fun t => S.plan.splitCompleteLevel t (words t)
  let publicKey := I.word ++ (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings) ++
    S.plan.instructions.word ++ (List.finRange C.levels).flatMap (fun t => List.ofFn (quad t).publicKey)
  let keys := (List.finRange C.levels).flatMap (fun t => List.ofFn (quad t).keys)
  let sent := (List.finRange C.levels).flatMap fun t =>
    (PartialQuadWords.erase (quadSplitCiphertext (quad t).ciphertext)
      (S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)).word
  let join (layout matrix : List Bool) := publicKey ++ (publicKey ++ layout ++ keys) ++ (matrix ++ sent)
  exact congrArg₂ join hLayout hMatrix

end Obfuscation.FE1.PublicWorkNetwork

end
