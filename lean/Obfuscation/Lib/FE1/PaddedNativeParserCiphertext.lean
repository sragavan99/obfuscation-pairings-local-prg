module

public import Obfuscation.Lib.FE1.PaddedNativeParserWidths
public import Obfuscation.Lib.FE1.PublicWorkPowerBPrinter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
Outside Lean: cslib-frontier's binary and unary arithmetic, option tests, and
list machines, and Lean's list enumeration, filtering, and indexing equations.
Checks exact ciphertext widths, including omissions, from arbitrary native instructions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime ExpGarbling

def exactRawEasyCount (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  exactRawSecondWidth C p t - ((rawLevelAt p.2 t).2.2.1.countP Option.isNone)

private theorem computable_countMissing :
    ComputableInPolyTime (fun l : List (Option RawProduct) => l.countP Option.isNone)
      (encList (encSilentOption rawProductEncoding)) encUnary := by
  have test := bool_toUnary.comp (optionIsNone (id' (encIn := encSilentOption rawProductEncoding)))
  have mapped := mapWith (test.comp (snd encBool (encSilentOption rawProductEncoding))) (const false) id'
  refine (unary_sum.comp mapped).of_enc_eq fun l => congrArg encUnary ?_
  change l.countP Option.isNone = (l.map (fun a => a.isNone.toNat)).sum
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [← ih, Nat.add_comm]

theorem computable_exactRawEasyCount (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => exactRawEasyCount C p t) instructionInputEncoding encNat := by
  have level := (computable_rawLevelAt t).comp (snd shapeEncoding rawInstructionsEncoding)
  have missing := unary_to_binary.comp (computable_countMissing.comp level.snd'.snd'.fst')
  exact binary_sub' (computable_exactRawSecondWidth C valid t) missing

private theorem countMissing_getElem? {α : Type} (l : List (Option α)) (v : ℕ) (fit : l.length ≤ v) :
    (List.ofFn (fun i : Fin v => (l[i.val]?).any Option.isNone)).countP id = l.countP Option.isNone := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [List.ofFn_add]
  have first : (List.ofFn fun i : Fin l.length => (l[i.val]?).any Option.isNone) = l.map Option.isNone := by
    rw [← List.ofFn_getElem_eq_map]
    congr 1
    funext i
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  have last : (List.ofFn fun i : Fin d => (l[l.length + i.val]?).any Option.isNone) = List.replicate d false := by
    rw [← List.ofFn_const]
    congr 1
    funext i
    rw [List.getElem?_eq_none (Nat.le_add_right ..)]
    rfl
  simp only [Fin.val_castLE, Fin.val_natAdd, first, last, List.countP_append,
    List.countP_map, Function.id_comp, List.countP_replicate, id, Bool.false_eq_true, ite_false, Nat.add_zero]

private theorem nativeEasyCount_eq (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    (PartialQuadWords.easyOrder (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t)).length =
      ins.secondWidth (C := C) (I := I) t - (ins.levels t).second.toList.countP Option.isNone := by
  let v := ins.secondWidth (C := C) (I := I) t
  let omitted (j : Fin v) := ins.isOmitted t j.val
  let list := (ins.levels t).second.toList
  have fit : list.length ≤ v := by
    simpa only [list, Array.length_toList, v, InstructionList.secondWidth, InstructionList.secondCount] using
      (Nat.le_add_right (ins.levels t).second.size _).trans (Nat.le_max_right 3 _)
  have hMissing : (List.finRange v).countP omitted = list.countP Option.isNone := by
    have hmap : (List.finRange v).map omitted = List.ofFn (fun j : Fin v => list[j.val]?.any Option.isNone) := by
      simp only [List.finRange, List.map_ofFn]
      congr 1
      funext j
      simp only [omitted, InstructionList.isOmitted, list, Array.getElem?_toList, Function.comp_apply]
      cases (ins.levels t).second[j.val]? with
      | none => rfl
      | some entry => cases entry <;> rfl
    rw [← countMissing_getElem? list v fit, ← hmap, List.countP_map]
    rfl
  let omissions := ins.omitted (F := C.pairing) (κ := C.groupIndex I) t
  have hTest (j : Fin v) :
      (if h : j ∉ omissions then some (⟨j, h⟩ : {i : Fin v // i ∉ omissions}) else none).isSome =
        !omitted j := by
    by_cases absent : j ∉ omissions
    · have clean : omitted j = false := by
        rw [Bool.eq_false_iff]
        exact fun h => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      simp [absent, clean]
    · have missing : omitted j = true := (Finset.mem_filter.mp (not_not.mp absent)).2
      simp [absent, missing]
  unfold PartialQuadWords.easyOrder
  rw [List.length_filterMap_eq_countP]
  change (List.finRange v).countP _ = v - list.countP Option.isNone
  rw [show (fun j : Fin v =>
    (if h : j ∉ omissions then some (⟨j, h⟩ : {i : Fin v // i ∉ omissions}) else none).isSome) =
    (fun j => !omitted j) from funext hTest]
  have hCount : v = (List.finRange v).countP omitted + (List.finRange v).countP (fun j => !omitted j) := by
    simpa using List.length_eq_countP_add_countP omitted (l := List.finRange v)
  change _ = v - _
  rw [← hMissing]
  omega

theorem exactRawEasyCount_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    exactRawEasyCount C ((I.security, I.messageWidth, I.functionCap), ins.raw) t.val =
      (PartialQuadWords.easyOrder (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t)).length := by
  simp only [exactRawEasyCount, exactRawSecondWidth_eq_native, rawLevelAt_eq, LevelInstructions.raw,
    List.countP_map, nativeEasyCount_eq, Function.comp_def, Option.isNone_map]

def exactRawCiphertextLevelWidth (C : Configuration) (p : InstructionInput) (t : ℕ) : ℕ :=
  let dims := pairingPublicWidths C.implementation (C.groupIndex (instanceOfShape p.1))
  let u := exactRawFirstWidth C p t
  let easy := exactRawEasyCount C p t
  (3 + u + 2 * easy + 2 * u) * dims.getD 2 0 + easy * dims.getD 3 0

theorem computable_exactRawCiphertextLevelWidth (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => exactRawCiphertextLevelWidth C p t) instructionInputEncoding encNat := by
  have dims := (computable_keyGroupWidths C valid).comp (fst shapeEncoding rawInstructionsEncoding)
  have elt (j : ℕ) := unary_to_binary.comp (listGetDWithInput dims (const j) 0)
  have u := computable_exactRawFirstWidth C valid t
  have easy := computable_exactRawEasyCount C valid t
  have first := binary_add' (binary_add' (binary_add' (const 3) u) (binary_mul' (const 2) easy)) (binary_mul' (const 2) u)
  exact binary_add' (binary_mul' first (elt 2)) (binary_mul' easy (elt 3))

theorem exactRawCiphertextLevelWidth_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) (t : Fin C.levels) :
    exactRawCiphertextLevelWidth C ((I.security, I.messageWidth, I.functionCap), ins.raw) t.val =
      PartialQuadWords.wordWidth C.pairing (C.groupIndex I) (ins.firstWidth (C := C) (I := I) t)
        (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [exactRawCiphertextLevelWidth, hI, pairingPublicWidths_eq, List.getD_cons_zero, List.getD_cons_succ,
    exactRawFirstWidth_eq_native, exactRawEasyCount_eq_native, PartialQuadWords.wordWidth]

def exactRawCiphertextWidth (C : Configuration) (p : InstructionInput) : ℕ :=
  rawPowerBWidth C p.1 + (List.ofFn fun t : Fin C.levels => exactRawCiphertextLevelWidth C p t.val).sum

theorem computable_exactRawCiphertextWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (exactRawCiphertextWidth C) instructionInputEncoding encNat := by
  have base := unary_to_binary.comp ((computable_rawPowerBWidth C valid).comp (fst shapeEncoding rawInstructionsEncoding))
  have fields : ComputableInPolyTime (fun p => List.ofFn fun t : Fin C.levels => exactRawCiphertextLevelWidth C p t.val)
      instructionInputEncoding (encList encNat) := by
    refine (mapConst (List.finRange C.levels) (fun t _ => computable_exactRawCiphertextLevelWidth C valid t.val)).of_enc_eq ?_
    intro p
    simp only [List.finRange, List.map_ofFn]
    rfl
  exact binary_add' base (binary_sum.comp fields)

theorem exactRawCiphertextWidth_eq_native (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels) :
    exactRawCiphertextWidth C ((I.security, I.messageWidth, I.functionCap), ins.raw) = Ciphertext.wordWidth C I ins := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  simp only [exactRawCiphertextWidth, rawPowerBWidth, hI, Fin.sum_univ_def,
    exactRawCiphertextLevelWidth_eq_native, Ciphertext.wordWidth, List.finRange, List.map_ofFn]
  rfl

end Obfuscation.FE1.PublicWorkNetwork

end
