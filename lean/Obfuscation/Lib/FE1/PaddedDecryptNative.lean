module

public import Obfuscation.Lib.FE1.PaddedDecryptFinal
public import Obfuscation.Lib.FE1.PaddedDecryptRootTable
public import Obfuscation.Lib.FE1.PaddedRootAdviceColumn
import Obfuscation.Lib.OpenPower.FormulaBounds
import Obfuscation.Proofs.lem_formula_encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Outside Lean: cslib-frontier's polynomial-time list enumeration, bit-list
replication, option composition, and product composition. Lean's `Array`
and `List.ofFn` laws align serialized columns with finite-index lookup.
Checks deterministic polynomial-time decryption on arbitrary words, with
zero output on any native rejection and exact truncation at arity zero.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork WordParser ExpGarbling Routing Sharing OpenPower
open Turing.MultiTapeTM ComputableInPolyTime

private theorem paddedDecryptSharing_exists {C : Configuration} {I : Instance} {o : ℕ}
    (layout : Routing.Layout (C.gridLog I) I.messageWidth o) :
    ∃ data : PublicPlan.SharingData (C := C) (I := I), sharingForLayout (C.formulaBound I) layout = some data := by
  let h := C.sharingIndex I
  let width := C.scalarTapeWidth I
  let W := C.groupW I
  let S₀ := C.formulaBound I
  have share : h + 1 = I.shareCount C.generator C.compression C.constants :=
    I.sharingIndex_succ C.generator C.compression C.constants
  have cap : formulaSizeBound width W (h + 1) = S₀ := by rw [share]
  have sizes (cell : SharingCell (C.matrixSide I))
      (i : Fin (encodedBitCount (C.gridLog I) width W (h + 1))) :
      (cellBitFormula layout cell i).size ≤ S₀ := by
    rw [← cap]
    exact cellFormula_size_le _ _ _
  have fit (cell : SharingCell (C.matrixSide I))
      (i : Fin (encodedBitCount (C.gridLog I) width W (h + 1))) :
      (cellBitFormula layout cell i).size ≤ S₀ ∧
        (cellBitFormula layout cell i).vertexCount ≤ formulaPaddingIndex S₀ + 2 :=
    ⟨sizes cell i, (formulaPadding_fits _ S₀ (sizes cell i)).1⟩
  unfold sharingForLayout
  rw [dite_eq_left fit]
  exact ⟨_, rfl⟩

def paddedDecryptTables (C : Configuration) (hk : 0 < C.levels) (p : DecryptCoefficientInput) : PaddedDecryptTables :=
  List.ofFn fun t : Fin C.levels => if t.val = 0 then paddedDecryptRootTable C hk (rawRootColumnTerms C) p
    else paddedDecryptPositiveTable C t p

theorem paddedDecryptTables_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels) :
    ComputableInPolyTime (paddedDecryptTables C hk) decryptCoefficientInputEncoding PaddedDecryptTablesEncoding := by
  have time (t : Fin C.levels) : ComputableInPolyTime
      (fun p : DecryptCoefficientInput => if t.val = 0 then paddedDecryptRootTable C hk (rawRootColumnTerms C) p
        else paddedDecryptPositiveTable C t p) decryptCoefficientInputEncoding (encList PaddedDecryptCoefficientEncoding) := by
    by_cases root : t.val = 0
    · simp only [root, ite_true]
      exact paddedDecryptRootTable_polyTime C valid hk (computable_rawRootColumnTerms C)
    · simp only [root, ite_false]
      exact paddedDecryptPositiveTable_polyTime C valid t
  refine (mapConst (List.finRange C.levels) (fun t _ => time t)).of_enc_eq ?_
  intro p
  simp only [paddedDecryptTables, List.finRange, List.map_ofFn]
  rfl

theorem paddedDecryptTables_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (hk : 0 < C.levels)
    (data : PublicPlan.SharingData (C := C) (I := I))
    (sharing : sharingForLayout (C.formulaBound I) key.layout = some data) :
    paddedDecryptTables C hk ((I.security, I.messageWidth, I.functionCap), rawFunctionalKey key) =
      List.ofFn fun t => paddedDecryptTypedCoefficientTable key (publicPlan C I (C.rows I key.publicKey.wirings) hk) data t := by
  unfold paddedDecryptTables
  apply congrArg List.ofFn
  funext t
  by_cases rt : t.val = 0
  · rw [ite_eq_left rt]
    have ht : t = ⟨0, hk⟩ := Fin.ext rt
    subst t
    exact paddedDecryptRootTable_eq key hk data (fun column => rawRootColumnTerms_eq C I key.layout data sharing column)
  · rw [ite_eq_right rt]
    exact paddedDecryptPositiveTable_eq key hk data t (Nat.pos_of_ne_zero rt)

def paddedDecryptCore (C : Configuration) (p : PaddedDecryptCoreInput) : Option (List Bool) :=
  if hk : 0 < C.levels then
    (paddedDecryptDescent C ((p.1.1, p.2), paddedDecryptTables C hk (p.1.1, p.2.1))).map (paddedDecryptFinal C p)
  else none

theorem paddedDecryptCore_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptCore C) paddedDecryptCoreEncoding (encSilentOption encBits) := by
  let p := id' (encIn := paddedDecryptCoreEncoding)
  have tables := (paddedDecryptTables_polyTime C valid (C.levels_pos valid)).comp (p.fst'.fst'.prod p.snd'.fst')
  have descent := (paddedDecryptDescent_polyTime C valid).comp ((p.fst'.fst'.prod p.snd').prod tables)
  refine (optionMapWithInput (f := paddedDecryptFinal C) descent (paddedDecryptFinal_polyTime C valid)).of_enc_eq ?_
  intro q
  simp only [paddedDecryptCore, dite_eq_left (C.levels_pos valid), Function.comp_apply]

set_option maxHeartbeats 1000000 in
theorem paddedDecryptCore_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (powerB : MatrixBWord C I) (fields : PaddedDecryptTypedCiphertextFields key) :
    paddedDecryptCore C (((I.security, I.messageWidth, I.functionCap), o), rawFunctionalKey key,
      List.ofFn powerB, List.ofFn fun t => List.ofFn (fields t)) =
      (decryptKey key (paddedDecryptTypedCiphertext key powerB fields)).map List.ofFn := by
  unfold paddedDecryptCore decryptKey
  by_cases hk : 0 < C.levels
  · rw [dite_eq_left hk, dite_eq_left hk]
    obtain ⟨data, sharing⟩ := paddedDecryptSharing_exists key.layout
    rw [sharing]
    let P := publicPlan C I (C.rows I key.publicKey.wirings) hk
    let raw : PaddedDecryptCoreInput := (((I.security, I.messageWidth, I.functionCap), o), rawFunctionalKey key,
      List.ofFn powerB, List.ofFn fun t => List.ofFn (fields t))
    let ct := paddedDecryptTypedCiphertext key powerB fields
    change (paddedDecryptDescent C ((raw.1.1, raw.2), paddedDecryptTables C hk (raw.1.1, raw.2.1))).map
      (paddedDecryptFinal C raw) = (Option.bind (some data) _).map List.ofFn
    change (paddedDecryptDescent C ((raw.1.1, raw.2), paddedDecryptTables C hk
      ((I.security, I.messageWidth, I.functionCap), rawFunctionalKey key))).map (paddedDecryptFinal C raw) = _
    rw [paddedDecryptTables_eq key hk data sharing]
    change (paddedDecryptDescent C (paddedDecryptTypedDescentInput key powerB fields P data)).map
      (paddedDecryptFinal C raw) = _
    rw [paddedDecryptDescent_eq]
    simp only [Option.bind_some]
    cases h : key.rootOutputs P data ct with
    | none => rfl
    | some columns =>
      exact congrArg some (paddedDecryptFinal_eq key hk powerB fields columns)
  · simp only [dite_eq_right hk, Option.map_none]

def rawDecrypt (C : Configuration) (p : RawDecryptInput) : List Bool :=
  ((paddedDecryptParse C p).bind (paddedDecryptCore C)).getD (List.replicate p.1.2 false)

theorem rawDecrypt_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawDecrypt C) rawDecryptEncoding encBits := by
  have accepted := computable_bindOption (g := fun _ => paddedDecryptCore C)
    (paddedDecryptParse_polyTime C valid)
    ((paddedDecryptCore_polyTime C valid).comp (snd rawDecryptEncoding paddedDecryptCoreEncoding))
  let p := id' (encIn := rawDecryptEncoding)
  exact optionGetDWithInput accepted ((bitsReplicate false).comp p.fst'.snd')

set_option maxHeartbeats 800000 in
theorem rawDecrypt_eq (C : Configuration) (I : Instance) (o : ℕ) (key ct : List Bool) :
    rawDecrypt C (((I.security, I.messageWidth, I.functionCap), o), key, ct) =
      List.ofFn (decrypt C I o key ct) := by
  unfold rawDecrypt decrypt
  rw [paddedDecryptParse_eq]
  simp only [bind]
  cases readKey : FunctionalKey.read C I o key with
  | none => simp only [Option.bind_none, Option.getD_none, List.ofFn_const]
  | some result =>
    rcases result with ⟨sk, rest⟩
    cases rest with
    | cons bit rest =>
      simp only [Option.bind_some, List.isEmpty_cons, guard, Bool.false_eq_true, ite_false]
      exact (List.ofFn_const (n := o) false).symm
    | nil =>
      simp only [Option.bind_some, List.isEmpty_nil, guard, ite_true, Option.pure_def]
      rw [readCiphertext_eq_packed]
      cases parsed : readPackedDecryptCiphertext sk ct with
      | none => simp only [mapParsed, parsed, Option.map_none, Option.bind_none, Option.getD_none, List.ofFn_const]
      | some result =>
        rcases result with ⟨⟨powerB, fields⟩, rest⟩
        cases rest with
        | cons bit rest =>
          simp only [mapParsed, parsed, Option.map_some, Option.bind_some, List.isEmpty_cons,
            Bool.false_eq_true, ite_false]
          exact (List.ofFn_const (n := o) false).symm
        | nil =>
          simp only [mapParsed, parsed, Option.map_some, Option.bind_some, List.isEmpty_nil, ite_true]
          rw [paddedDecryptCore_eq]
          cases decryptKey sk (paddedDecryptTypedCiphertext sk powerB fields) <;>
            simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, List.ofFn_const]

end Obfuscation.FE1

end
