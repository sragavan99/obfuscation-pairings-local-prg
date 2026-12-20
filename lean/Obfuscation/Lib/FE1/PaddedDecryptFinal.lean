module

public import Obfuscation.Lib.FE1.PaddedDecryptNativeParser
public import Obfuscation.Lib.FE1.PaddedDecryptOpenRoot
public import Obfuscation.Lib.FE1.PaddedDecryptGarbling

/-!
Outside Lean: cslib-frontier's polynomial-time product and lookup
composition, and Lean's `Array` and `List.ofFn` laws.
Checks the exact final evaluator on all arrays of root output words, with
native missing-column lookup and the requested arity truncation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork ExpGarbling Routing Turing.MultiTapeTM ComputableInPolyTime

def paddedDecryptCoreGroup (C : Configuration) (p : PaddedDecryptCoreInput) : PaddedDecryptGroup :=
  paddedDecryptLevelGroup C (p.1.1, p.2.1.1.2.2.getD 0 [])

theorem paddedDecryptCoreGroup_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptCoreGroup C) paddedDecryptCoreEncoding PaddedDecryptGroupEncoding := by
  let p := id' (encIn := paddedDecryptCoreEncoding)
  exact (paddedDecryptLevelGroup_polyTime C valid).comp
    (p.fst'.fst'.prod (listGetDWithInput p.snd'.fst'.fst'.snd'.snd' (const 0) []))

def paddedDecryptFinal (C : Configuration) (p : PaddedDecryptCoreInput) (columns : List (List Bool)) : List Bool :=
  let G := paddedDecryptCoreGroup C p
  let opened := paddedDecryptOpenRoot C (p.1.1, G, columns)
  paddedDecryptGarbling C (p.1, G, p.2.1.2.1, p.2.2.1, opened)

theorem paddedDecryptFinal_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p : PaddedDecryptCoreInput × List (List Bool) => paddedDecryptFinal C p.1 p.2)
      (encProd paddedDecryptCoreEncoding (encList encBits)) encBits := by
  let p := id' (encIn := encProd paddedDecryptCoreEncoding (encList encBits))
  have G := (paddedDecryptCoreGroup_polyTime C valid).comp p.fst'
  have opened := (paddedDecryptOpenRoot_polyTime C valid).comp (p.fst'.fst'.fst'.prod (G.prod p.snd'))
  exact (paddedDecryptGarbling_polyTime C valid).comp
    (p.fst'.fst'.prod (G.prod (p.fst'.snd'.fst'.snd'.fst'.prod (p.fst'.snd'.snd'.fst'.prod opened))))

private theorem paddedDecryptRootArray {C : Configuration} {I : Instance}
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Array (G.Word .target)) :
    paddedDecryptOpenRoot C ((I.security, I.messageWidth, I.functionCap), G.paddedDecryptGroup,
      columns.toList.map List.ofFn) =
      decryptGarblingTable (G := G) (openedPowers C I G (fun j => columns[j]?.getD (G.zero .target))) := by
  let typed := fun j : Fin columns.size => columns[j.val]
  have words : List.ofFn (fun j => List.ofFn (typed j)) = columns.toList.map List.ofFn := by
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_ofFn, List.length_map, Array.length_toList]
    · intro j hj hk
      simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList, typed]
  have lookups : paddedDecryptTypedRootColumn C I G typed = fun j => columns[j]?.getD (G.zero .target) := by
    funext j
    unfold paddedDecryptTypedRootColumn
    by_cases h : j < columns.size
    · simp only [h, dite_true, Array.getElem?_eq_getElem h, Option.getD_some, typed]
    · simp only [h, dite_false, Array.getElem?_eq_none (Nat.le_of_not_gt h), Option.getD_none]
  rw [← words, paddedDecryptOpenRoot_eq, lookups]
  rfl

theorem paddedDecryptFinal_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (hk : 0 < C.levels) (powerB : MatrixBWord C I)
    (fields : PaddedDecryptTypedCiphertextFields key)
    (columns : Array (FunctionalKey.TargetWord (C := C) (I := I))) :
    let G := (key.publicKey.quad ⟨0, hk⟩).group
    let powers := openedPowers C I G (fun j => columns[j]?.getD (G.zero .target))
    paddedDecryptFinal C (((I.security, I.messageWidth, I.functionCap), o), rawFunctionalKey key,
      List.ofFn powerB, List.ofFn fun t => List.ofFn (fields t)) (columns.toList.map List.ofFn) =
      List.ofFn (truncateOutputs (o := o) (evalOpenedWords G key.layout (readGroupMatrix powerB) powers)) := by
  intro G powers
  have group : paddedDecryptCoreGroup C (((I.security, I.messageWidth, I.functionCap), o), rawFunctionalKey key,
      List.ofFn powerB, List.ofFn fun t => List.ofFn (fields t)) = G.paddedDecryptGroup := by
    let t : Fin C.levels := ⟨0, hk⟩
    change paddedDecryptLevelGroup C ((I.security, I.messageWidth, I.functionCap),
      (List.ofFn fun s => List.ofFn (key.publicKey.levels s)).getD t.val []) = G.paddedDecryptGroup
    simp only [selector_getD_ofFn, t.isLt, dite_true]
    exact paddedDecryptLevelGroup_eq key.publicKey ⟨0, hk⟩
  rw [paddedDecryptFinal, group]
  dsimp only [rawFunctionalKey]
  rw [paddedDecryptRootArray (C := C) (I := I) G columns]
  exact paddedDecryptGarbling_eq C I o G key.layout powerB powers

end Obfuscation.FE1

end
