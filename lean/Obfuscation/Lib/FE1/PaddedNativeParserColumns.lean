module

public import Obfuscation.Lib.FE1.PaddedNativeParserWidths
import Obfuscation.Lib.FE1.PublicWorkInputShares
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's fixed-degree arithmetic, logarithm, list map,
and binary summation machines and mathlib's natural exponent laws.
Checks exact level column counts and functional-key field widths for arbitrary native instructions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime Bilinear

theorem computable_nativeFormulaBound (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.formulaBound (instanceOfShape p)) shapeEncoding encUnary := by
  open OpenPower in
  let aux (p : Shape) := formulaAuxLength (C.scalarTapeWidth (instanceOfShape p)) (C.groupW (instanceOfShape p))
    ((instanceOfShape p).shareCount C.generator C.compression C.constants)
  have draw := computable_drawBits C
  have group := computable_groupW C
  have inner := computable_innerY C
  have auxTime : ComputableInPolyTime aux shapeEncoding encUnary := by
    change ComputableInPolyTime (fun p : Shape =>
      let ell := C.scalarTapeWidth (instanceOfShape p)
      let w := C.groupW (instanceOfShape p)
      let hs := (instanceOfShape p).innerY C.generator C.compression C.constants ^ 5
      2 ^ 16 * (1 + (2 * ell + 2 * w ^ 4 + 8 + Nat.clog 2 (hs + 1)) + hs + ell)) shapeEncoding encUnary
    polytime
  have root := unary_pow_clog_const auxTime 2 2
  have scaled := unary_mul' (const (2 ^ 385)) ((unary_pow 128).comp root)
  refine scaled.of_enc_eq ?_
  intro p
  change encUnary (2 ^ (384 + 128 * Nat.clog 2 (aux p) + 1)) =
    encUnary (2 ^ 385 * (2 ^ Nat.clog 2 (aux p)) ^ 128)
  rw [← pow_mul, ← pow_add]
  have eq : 384 + 128 * Nat.clog 2 (aux p) + 1 = 385 + Nat.clog 2 (aux p) * 128 := by omega
  rw [eq]

theorem computable_nativeRootColumns (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.rootColumns (instanceOfShape p)) shapeEncoding encUnary := by
  open ExpGarbling LocalVariables OpenPower Sharing in
  let q (p : Shape) := C.gridLog (instanceOfShape p)
  let ell (p : Shape) := C.scalarTapeWidth (instanceOfShape p)
  let w (p : Shape) := C.groupW (instanceOfShape p)
  let h (p : Shape) := C.sharingIndex (instanceOfShape p)
  let S (p : Shape) := C.formulaBound (instanceOfShape p)
  have hq : ComputableInPolyTime q shapeEncoding encUnary := computable_gridLog C
  have hell : ComputableInPolyTime ell shapeEncoding encUnary := computable_drawBits C
  have hw : ComputableInPolyTime w shapeEncoding encUnary := computable_groupW C
  have hS : ComputableInPolyTime S shapeEncoding encUnary := computable_nativeFormulaBound C
  have hh : ComputableInPolyTime h shapeEncoding encUnary := computable_sharingIndex C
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
  have opened : ComputableInPolyTime (fun p => encodedBitCount (q p) (ell p) (w p) (h p + 1))
      shapeEncoding encUnary :=
    unary_mul' am (unary_add' mw ((unary_clog_const 2).comp (unary_add' (unary_add' hh (const 1)) (const 1))))
  have j : ComputableInPolyTime (fun p => JLoc (q p) (ell p) (w p)) shapeEncoding encUnary :=
    unary_add' (unary_mul' (unary_add' (const 1) bM) wire) (unary_mul' am mw)
  have n := unary_sub' (unary_mul' (const 2) hS) (const 2)
  have scalar := unary_mul' (unary_add' n (const 1)) (unary_add' n (const 2))
  have inner := unary_mul' scalar (unary_add' j (const 1))
  have shares := unary_add' hh (const 1)
  have triples := (unary_pow 3).comp shares
  have mentions := unary_sub' triples ((unary_pow 3).comp hh)
  have leaves := unary_mul' inner mentions
  have vertices := unary_add' (unary_mul' inner triples) (unary_mul' shares leaves)
  have templates := unary_mul' opened (unary_mul' scalar vertices)
  have side := computable_matrixSide C
  exact unary_mul' (unary_mul' side side) (unary_add' templates am)

def exactRawSelectorColumns (payload : ℕ) (s : RawSelector) : ℕ :=
  2 * payload * exactRawSelectorMass s * digitBase (s.1.getD 1 0)

private theorem computable_exactRawSelectorColumns :
    ComputableInPolyTime (fun p : ℕ × RawSelector => exactRawSelectorColumns p.1 p.2)
      (encProd encNat rawSelectorEncoding) encNat := by
  have selector := snd encNat rawSelectorEncoding
  have cap := listGetD_binary (encA := encNat) 0 selector.fst' (const 1)
  have digit := computable_exactDigitBase.comp cap
  have mass := computable_exactRawSelectorMass.comp selector
  exact binary_mul' (binary_mul' (binary_mul' (const 2) (fst encNat rawSelectorEncoding)) mass) digit

def exactRawColumns (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let I := instanceOfShape p.1
  let dims := pairingPublicWidths C.implementation (C.groupIndex I)
  let payload := payloadLength (dims.getD 2 0) (dims.getD 3 0)
  if t = 0 then C.rootColumns I else ((rawIncoming p.2 t).map (exactRawSelectorColumns payload)).sum

theorem computable_exactRawColumns (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => exactRawColumns C p t) instructionInputEncoding encNat := by
  let shape := fst shapeEncoding rawInstructionsEncoding
  have root := unary_to_binary.comp ((computable_nativeRootColumns C).comp shape)
  have group := (computable_keyGroupWidths C valid).comp shape
  have one := listGetDWithInput group (const 2) 0
  have two := listGetDWithInput group (const 3) 0
  have pay := unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)
  have payload := unary_to_binary.comp (unary_add' (const 1) (unary_mul' (const 2) pay))
  have incoming := (computable_rawIncoming t).comp (snd shapeEncoding rawInstructionsEncoding)
  have other := binary_sum.comp (mapWith computable_exactRawSelectorColumns payload incoming)
  by_cases ht : t = 0
  · exact root.of_enc_eq fun p => by simp only [exactRawColumns, ht, ite_true]; rfl
  · exact other.of_enc_eq fun p => by simp only [exactRawColumns, ht, ite_false]; rfl

private theorem exactRawSelectorColumns_eq (F : def_pairing) (κ : ℕ) (s : SelectionInstructions) :
    exactRawSelectorColumns (SelectorPayloadLength F κ) s.raw = s.outputCount F κ := by
  unfold exactRawSelectorColumns
  rw [exactRawSelectorMass_eq]
  simp only [SelectionInstructions.outputCount,
    SelectionInstructions.raw, List.getD_cons_succ, List.getD_cons_zero, selectorKeyColumnCount, pow_two]
  ac_rfl

theorem exactRawColumns_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    exactRawColumns C ((I.security, I.messageWidth, I.functionCap), ins.raw) t.val =
      ins.columns (C := C) (I := I) t := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [exactRawColumns, InstructionList.columns, InstructionList.keyColumnCount, hI, pairingPublicWidths_eq,
    List.getD_cons_zero, List.getD_cons_succ, rawIncoming_eq_native, List.map_map, Function.comp_def]
  have eq := fun s => exactRawSelectorColumns_eq C.pairing (C.groupIndex I) s
  simp only [← eq]

def exactRawLevelSecretWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let dims := pairingPublicWidths C.implementation (C.groupIndex (instanceOfShape p.1))
  rawGroupMatrixLength (dims.getD 3 0) (exactRawColumns C p t) 3

theorem computable_exactRawLevelSecretWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => exactRawLevelSecretWidth C p t) instructionInputEncoding encNat := by
  have dims := (computable_keyGroupWidths C valid).comp (fst shapeEncoding rawInstructionsEncoding)
  have two := unary_to_binary.comp (listGetDWithInput dims (const 3) 0)
  exact binary_mul' (binary_mul' (computable_exactRawColumns C valid t) (const 3)) two

theorem exactRawLevelSecretWidth_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    exactRawLevelSecretWidth C ((I.security, I.messageWidth, I.functionCap), ins.raw) t.val =
      groupMatrixLength C.pairing (C.groupIndex I) .two (ins.columns (C := C) (I := I) t) 3 := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [exactRawLevelSecretWidth, hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ,
    exactRawColumns_eq_native]
  rfl

end Obfuscation.FE1.PublicWorkNetwork

end
