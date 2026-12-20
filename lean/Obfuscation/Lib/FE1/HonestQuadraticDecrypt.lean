module

public import Obfuscation.Lib.FE1.EncodedQuadraticDecrypt
public import Obfuscation.Defs.FE1.OrderHonest
import Obfuscation.Lib.FE1.OrderReshareLaw
import Obfuscation.Proofs.lem_quad_correct

/-!
Outside Lean: Mathlib's `Finset.mem_filter`, `Finset.mem_toList`, `Finset.mem_univ`,
`Fin.ext` and Lean's `List.all_eq_true`, `List.getElem?_finRange`, and array lookup equations.
Checks that completing the native fields with the honest omitted coordinates
produces the real quadratic ciphertext and all of its decrypted columns.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

abbrev SetupPlan.levelOmissions {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)
    (t : Fin C.levels) :=
  S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o} (H : OrderHonestState S)

/-- The full typed ciphertext at the native state's current lists and row coins. -/
def fullCiphertext (t : Fin C.levels) :
    QuadCiphertext C.pairing (C.groupIndex I) (S.groups t) (S.plan.firstWidth t) (S.plan.secondWidth t) :=
  let inputs := H.quadData t
  let master := S.quadMaster t H.setupTail
  (def_quad_scheme C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t)).encryptOnTape
    master.publicKey inputs.z₁ inputs.z₂ (H.fieldRows t)

/-- Keep the original ciphertext, indexed using the instructions of the issued key. -/
def issuedCiphertext : Ciphertext C I (S.issue H.setupTail).publicKey.instructions :=
  cast (congrArg (fun p : PublicKey C I => Ciphertext C I p.instructions) H.publicKey_eq) H.encryption.ciphertext

theorem issuedCiphertext_powerB : H.issuedCiphertext.1 = H.encryption.powerB := by
  obtain ⟨tail, ⟨pk, rawB, shares, seeds, tape⟩, eq⟩ := H
  dsimp only at eq
  subst pk
  rfl

private theorem secondList_some_of_easy (E : EncryptionState C I) (t : Fin C.levels)
    (j : EasyPosition (E.pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)) :
    ∃ z, E.secondList t (E.incoming t).2.toArray j.val = some z := by
  have easy : ¬ E.pk.instructions.isOmitted t j.val.val = true :=
    fun h => j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  unfold EncryptionState.secondList
  cases h : (E.pk.instructions.levels t).second[j.val.val]? with
  | none => exact ⟨_, rfl⟩
  | some opt =>
    cases opt with
    | none => exact (easy (by simp [InstructionList.isOmitted, h])).elim
    | some prod => exact ⟨_, rfl⟩

set_option maxHeartbeats 600000 in
theorem issuedCiphertext_level (t : Fin C.levels) :
    H.issuedCiphertext.2 t =
      PartialQuadWords.erase (quadSplitCiphertext (quadEncodeCiphertext (H.fullCiphertext t))) (S.levelOmissions t) := by
  obtain ⟨tail, ⟨pk, rawB, shares, seeds, tape⟩, eq⟩ := H
  dsimp only at eq
  subst pk
  let E : EncryptionState C I := ⟨(S.issue tail).publicKey, rawB, shares, seeds, tape⟩
  let H : OrderHonestState S := ⟨tail, E, rfl⟩
  let master := S.quadMaster t tail
  let omissions := S.levelOmissions t
  let onWire := fun j : EasyPosition omissions => (E.secondList t (E.incoming t).2.toArray j.val).getD 0
  have hpk : E.pk.quad t = quadPublicKeyWords master.publicKey :=
    quadSplitPublicKey_encode master.publicKey
  have same (j : EasyPosition omissions) :
      ((onWire j).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = (H.quadData t).z₂ j.val := by
    obtain ⟨z, hz⟩ := secondList_some_of_easy E t j
    have hcast (eqWidth : S.plan.secondWidth t = E.pk.instructions.secondWidth (C := C) (I := I) t) :
        Fin.cast eqWidth j.val = (j.val : Fin (E.pk.instructions.secondWidth (C := C) (I := I) t)) := by
      apply Fin.ext
      simp only [Fin.val_cast]
    dsimp only [onWire, quadData, H]
    rw [hcast, hz]
    rfl
  exact quadEncryptWords_encode_val master.publicKey (E.pk.quad t) hpk (E.rows t)
    (E.firstList t) (H.quadData t).z₂ omissions onWire same

/-- The predecessor's recovered triples agree with its honest omitted coordinates. -/
def RecoveryCorrect (t : Fin C.levels) (recovered : FunctionalKey.Recovered (C := C) (I := I)) : Prop :=
  ∀ j ∈ S.levelOmissions t,
    (recovered.find? fun prev => prev.1 == j.val).map Prod.snd =
      some (selectorEncodeOmitted (quadOmittedAt (H.fullCiphertext t) j))

/-- The native output columns are encodings of the numerical quadratic values. -/
def targetColumns (t : Fin C.levels) : Array (FunctionalKey.TargetWord (C := C) (I := I)) :=
  let q := H.quadData t
  let d := S.groups t
  let F := C.pairing
  let κ := C.groupIndex I
  ((List.finRange (S.plan.columns t)).map fun j => F.encode .target κ d
    (bracketElement F .target κ d (quadValue q.z₁ q.z₂ (q.forms j)))).toArray

theorem targetColumns_at (t : Fin C.levels) (j : Fin (S.plan.columns t)) :
    (H.targetColumns t)[j.val]? = some (C.pairing.encode .target (C.groupIndex I) (S.groups t)
      (bracketElement C.pairing .target (C.groupIndex I) (S.groups t)
        (quadValue (H.quadData t).z₁ (H.quadData t).z₂ ((H.quadData t).forms j)))) := by
  simp [targetColumns, j.isLt]

private theorem complete_erase_of_matches {F : def_pairing} {κ u v : ℕ} {d : F.Desc κ}
    (ct : QuadCiphertext F κ d u v) (omissions : Finset (Fin v))
    (recover : (j : Fin v) → j ∈ omissions → SelectorEncodedTriple F κ)
    (agrees : ∀ j hj, recover j hj = selectorEncodeOmitted (quadOmittedAt ct j)) :
    (PartialQuadWords.erase (quadSplitCiphertext (quadEncodeCiphertext ct)) omissions).complete recover =
      quadSplitCiphertext (quadEncodeCiphertext ct) := by
  rw [quadSplitCiphertext_encode]
  refine QuadEncodedCiphertext.mk.injEq .. |>.mpr ⟨rfl, rfl, ?_, ?_⟩
  · funext row
    rcases row with ⟨i, j⟩ | ⟨j, i⟩
    · by_cases om : j ∈ omissions
      · simp only [om, dite_true, agrees, quadOmittedAt,
          selectorEncodeOmitted, Function.comp_apply]
      · simp only [om, dite_false, PartialQuadWords.erase]
    · rfl
  · funext j
    by_cases om : j ∈ omissions
    · simp only [om, dite_true, agrees, quadOmittedAt, selectorEncodeOmitted,
        Function.comp_apply]
    · simp only [om, dite_false, PartialQuadWords.erase]

set_option maxHeartbeats 900000 in
theorem levelOutputs_eq_targetColumns (t : Fin C.levels) (recovered : FunctionalKey.Recovered (C := C) (I := I))
    (correct : H.RecoveryCorrect t recovered) :
    (S.issue H.setupTail).levelOutputs S.plan S.sharing t (H.issuedCiphertext.2 t) recovered =
      some (H.targetColumns t) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let K := (S.issue H.setupTail).publicKey.quad t
  let master := S.quadMaster t H.setupTail
  let omissions := S.levelOmissions t
  let fill (j : Fin (S.plan.secondWidth t)) := (recovered.find? fun prev => prev.1 == j.val).map Prod.snd
  let recover (j : Fin (S.plan.secondWidth t)) (_ : j ∈ omissions) :=
    (fill j).getD (K.group.zero .two, fun _ => K.group.zero .one)
  have ready : omissions.toList.all (fun j => (fill j).isSome) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    rw [show fill j = _ from correct j (Finset.mem_toList.mp hj)]
    rfl
  have complete : (H.issuedCiphertext.2 t).complete recover =
      quadSplitCiphertext (quadEncodeCiphertext (H.fullCiphertext t)) := by
    rw [H.issuedCiphertext_level t]
    apply complete_erase_of_matches
    intro j hj
    rw [show recover j hj = (fill j).getD _ from rfl, show fill j = _ from correct j hj]
    rfl
  have hKey : K = quadPublicKeyWords master.publicKey := quadSplitPublicKey_encode master.publicKey
  let f := S.plan.coefficient (C.rows I S.wirings) S.sharing t
  let extF : ℕ → QuadForm ℤ (S.plan.firstWidth t) (S.plan.secondWidth t) := fun j =>
    if h : j < S.plan.columns t then
      fun (a, b) => selectorExtendCoefficient (fun x y => f ⟨j, h⟩ (x, y)) a b
    else 0
  have hf (j : Fin (S.plan.columns t)) : extF j.val = f j := by
    funext p
    rcases p with ⟨a, b⟩
    simp only [extF, j.isLt, dite_true, Fin.eta, selectorExtendCoefficient, a.isLt, b.isLt, true_and]
  let keys : Matrix (Fin (S.plan.columns t)) (Fin 3) (def_bits (F.elementLength .two κ)) :=
    readGroupMatrix ((S.issue H.setupTail).keys t)
  let typedQuad := def_quad_scheme F κ (S.plan.firstWidth t) (S.plan.secondWidth t)
  have hRead (j : Fin (S.plan.columns t)) : keys j = fun i =>
      F.encode .two κ (S.groups t) (typedQuad.key master ((H.quadData t).forms j) i) := by
    funext i
    let matrix : Matrix (Fin (S.plan.columns t)) (Fin 3) (F.Carrier .two κ (S.groups t)) :=
      fun col => typedQuad.key master ((H.quadData t).forms col)
    change readGroupMatrix (encodeGroupMatrix F κ .two (S.groups t) matrix) j i =
      F.encode .two κ (S.groups t) (matrix j i)
    exact readGroupMatrix_encode_apply matrix j i
  change (do
    guard (omissions.toList.all (fun j => (fill j).isSome))
    pure (((List.finRange (S.plan.columns t)).map fun (j : Fin (S.plan.columns t)) =>
      quadDecryptWord K (extF j.val) (keys j) ((H.issuedCiphertext.2 t).complete recover)).toArray) :
      Option (Array (FunctionalKey.TargetWord (C := C) (I := I)))) = _
  simp only [ready, guard, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def, complete, hKey,
    hf, hRead, targetColumns]
  apply congrArg some
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j _
  refine (quadDecryptWord_encode master.publicKey (f j) (typedQuad.key master ((H.quadData t).forms j))
    (H.fullCiphertext t)).trans ?_
  exact congrArg (F.encode .target κ (S.groups t)) (lem_quad_correct F κ (S.plan.firstWidth t)
    (S.plan.secondWidth t) (S.groups t) (S.setupTape t H.setupTail) (H.fieldRows t)
    (H.quadData t).z₁ (H.quadData t).z₂ ((H.quadData t).forms j))

end OrderHonestState

end Obfuscation.FE1

end
