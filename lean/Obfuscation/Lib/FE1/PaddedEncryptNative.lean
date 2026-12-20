module

public import Obfuscation.Lib.FE1.PaddedEncryptIncoming
public import Obfuscation.Lib.FE1.PaddedEncryptLevelWord
public import Obfuscation.Lib.FE1.PaddedEncryptLists
public import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.PublicWorkPowerB
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.OfFn

/-!
Outside Lean: cslib-frontier's polynomial-time list filters and maps,
option elimination and bit concatenation, and Mathlib's `List.ofFn_mul`.
Checks the exact native ciphertext on arbitrary parsed keys, including
the omission ordering, the matrix B word, and every serialized level.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib ExpGarbling Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

def paddedEasyIndex (p : PaddedEncryptInput) (t j : ℕ) : Bool :=
  ((paddedCipherLevel p t).2.2.1[j]?).elim true Option.isSome

def paddedEasyIndices (C : Configuration) (p : PaddedEncryptInput) (t : ℕ) : List ℕ :=
  (List.range (paddedCipherQuad C p t).1.2.2).filter (paddedEasyIndex p t)

theorem computable_paddedEasyIndices (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => paddedEasyIndices C p t) paddedEncryptInputEncoding (encList encUnary) := by
  have columns := range.comp (computable_paddedCipherQuad C valid t).fst'.snd'.snd'
  let p := fst paddedEncryptInputEncoding encUnary
  let j := snd paddedEncryptInputEncoding encUnary
  let option := encSilentOption rawProductEncoding
  have base := ((computable_paddedCipherLevel t).comp p).snd'.snd'.fst'
  have entry := ComputableInPolyTime.getElem? (encA := option) base j
  have active := optionElimWithInput (body := fun _ r => r.isSome) entry (const true)
    (optionIsSome (snd (encProd paddedEncryptInputEncoding encUnary) option))
  exact filterWithInput (test := fun p j => paddedEasyIndex p t j) columns active

def paddedLevelWord (C : Configuration) (p : PaddedEncryptInput) (t : ℕ) : List Bool :=
  let quad := paddedCipherQuad C p t
  let first := paddedFirstValue C p t (paddedIncoming C true p t)
  let second := paddedSecondValue C p t (paddedIncoming C false p t)
  paddedQuadCipherWord C quad first second (paddedEasyIndices C p t)

theorem computable_paddedLevelWord (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (fun p => paddedLevelWord C p t) paddedEncryptInputEncoding encBits := by
  let p := fst paddedEncryptInputEncoding encUnary
  let j := snd paddedEncryptInputEncoding encUnary
  have first := computable_paddedFirstValue p C valid t ((computable_paddedIncoming C valid true t).comp p) j
  have second := computable_paddedSecondValue p C valid t ((computable_paddedIncoming C valid false t).comp p) j
  exact computable_paddedQuadCipherWord C valid (computable_paddedCipherQuad C valid t)
    first second (computable_paddedEasyIndices C valid t)

def paddedPowerB (C : Configuration) (p : PaddedEncryptInput) : List Bool :=
  let G := paddedQuadGroup C (paddedCipherQuad C p 0)
  let draw := C.scalarTapeWidth (paddedCipherInstance p)
  (List.range (2 * wB draw)).flatMap (paddedPowerBWord G draw (paddedCipherTape p))

theorem computable_paddedPowerB (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedPowerB C) paddedEncryptInputEncoding encBits := by
  let p := fst paddedEncryptInputEncoding encUnary
  let j := snd paddedEncryptInputEncoding encUnary
  have hQuad := (computable_paddedCipherQuad C valid 0).comp p
  have hκ := (computable_quadKeyIndex C).comp hQuad.fst'
  have hG := (computable_quadKeyDescription C valid).comp hQuad.fst'
  have draw := computable_drawBits C
  have span := unary_mul' (const (2 * (6 * 32))) (unary_add' (unary_mul' (const 2)
    (draw.comp (fst shapeEncoding (encProd rawPublicKeyEncoding (encProd encBits encBits))))) (const 1))
  have count := range.comp span
  have row := computable_paddedPowerBWord valid.2.1 hκ hG
    (draw.comp p.fst') p.snd'.snd'.snd' j
  have words := mapWithInput (f := fun p j => paddedPowerBWord
    (paddedQuadGroup C (paddedCipherQuad C p 0)) (C.scalarTapeWidth (paddedCipherInstance p))
      (paddedCipherTape p) j) count row
  refine (bitsFlatten words).of_enc_eq ?_
  intro p
  simp only [paddedPowerB, List.flatMap_def, Function.comp_apply, ExpGarbling.wB, ExpGarbling.ellM, Nat.mul_assoc]

def paddedCipherWord (C : Configuration) (p : PaddedEncryptInput) : List Bool :=
  paddedPowerB C p ++ (List.finRange C.levels).flatMap fun t => paddedLevelWord C p t.val

theorem computable_paddedCipherWord (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedCipherWord C) paddedEncryptInputEncoding encBits := by
  have levels := mapConst (List.finRange C.levels) (fun t _ => computable_paddedLevelWord C valid t.val)
  refine (ComputableInPolyTime.bitsAppend (computable_paddedPowerB C valid) (bitsFlatten levels)).of_enc_eq ?_
  intro p
  simp only [paddedCipherWord, List.flatMap_def]

private theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · simp

theorem paddedEasyIndex_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (t : Fin C.levels) (j : ℕ) :
    paddedEasyIndex (paddedCipherInputOf C I pk x tape) t.val j = !pk.instructions.isOmitted t j := by
  simp only [paddedEasyIndex, paddedCipherInput_level, LevelInstructions.raw, List.getElem?_map,
    Array.getElem?_toList, InstructionList.isOmitted]
  cases (pk.instructions.levels t).second[j]? with
  | none => rfl
  | some entry => cases entry <;> rfl

theorem paddedEasyIndices_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (t : Fin C.levels) :
    paddedEasyIndices C (paddedCipherInputOf C I pk x tape) t.val =
      (PartialQuadWords.easyOrder (pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)).map
        (fun e => e.val.val) := by
  rw [paddedEasyIndices, paddedCipherQuad_eq, range_eq_finRange]
  unfold PartialQuadWords.easyOrder
  generalize List.finRange (pk.instructions.secondWidth (C := C) (I := I) t) = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    have mem : j ∈ pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t ↔
        pk.instructions.isOmitted t j.val = true := by
      simp only [InstructionList.omitted, Finset.mem_filter, Finset.mem_univ, true_and]
    have eq := paddedEasyIndex_eq pk x tape t j.val
    simp only [List.map_cons, List.filter_cons, List.filterMap_cons, eq]
    by_cases h : pk.instructions.isOmitted t j.val = true
    · have hj := mem.mpr h
      simp only [h, hj, Bool.not_true, Bool.false_eq_true, ite_false, not_true_eq_false, dite_false, ih]
    · have hj := mem.not.mpr h
      have hfalse := Bool.eq_false_iff.mpr h
      simp only [hfalse, hj, Bool.not_false, ite_true, not_false_eq_true, dite_true, List.map_cons, ih]

set_option maxHeartbeats 1200000 in
theorem paddedLevelWord_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) (t : Fin C.levels) :
    paddedLevelWord C (paddedCipherInputOf C I pk x tape) t.val = (E.levelCiphertext t).word := by
  have key := paddedEncryptionState_pk hE
  subst pk
  have coins := paddedEncryptionState_tape hE
  let p := paddedCipherInputOf C I E.pk x tape
  let Q : PaddedQuadInput :=
    ((((I.security, I.messageWidth, I.functionCap), List.ofFn (E.pk.levels t)),
      E.pk.instructions.firstWidth (C := C) (I := I) t, E.pk.instructions.secondWidth (C := C) (I := I) t),
      (E.pk.instructions.levels t).rowStart, tape)
  let left := paddedIncoming C true p t.val
  let right := paddedIncoming C false p t.val
  let first := paddedFirstValue C p t.val left
  let second := paddedSecondValue C p t.val right
  let omitted := E.pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
  have parsed : paddedCipherQuad C p t.val = Q := paddedCipherQuad_eq C I E.pk x tape t
  have keyEq : quadKeyFromWord C Q.1 = E.pk.quad t := quadKeyFromWord_eq E.pk t
  have h := paddedQuadCipherWord_eq C Q first second omitted
  have agree (K : QuadEncodedPublicKey C.pairing (C.groupIndex I) Q.1.2.1 Q.1.2.2)
      (hK : quadKeyFromWord C Q.1 = K) :
      paddedQuadCipherWord C Q first second ((PartialQuadWords.easyOrder omitted).map (fun j => j.val.val)) =
      (quadEncryptWords K (quadDrawRows K.group (C.scalarTapeWidth I) (E.pk.instructions.levels t).rowStart tape)
        (fun j => (first j.val : K.group.Scalar)) omitted (fun j => (second j.val.val : K.group.Scalar))).word := by
    subst K
    exact h
  change paddedQuadCipherWord C (paddedCipherQuad C p t.val) first second (paddedEasyIndices C p t.val) = _
  rw [paddedEasyIndices_eq, parsed, agree (E.pk.quad t) keyEq]
  have firstEq (j : Fin Q.1.2.1) :
      (first j.val : (E.pk.quad t).group.Scalar) = E.firstList t (E.incoming t).1.toArray j := by
    have this := paddedFirstValue_eq E.pk x tape fit hE t (paddedIncoming C true p t.val) j
    rw [paddedIncoming_eq E.pk x tape hE t true] at this
    exact this
  have secondEq (j : Fin Q.1.2.2) :
      (second j.val : (E.pk.quad t).group.Scalar) = (E.secondList t (E.incoming t).2.toArray j).getD 0 := by
    have this := paddedSecondValue_eq E.pk x tape fit hE t (paddedIncoming C false p t.val) j
    rw [paddedIncoming_eq E.pk x tape hE t false] at this
    exact this
  unfold EncryptionState.levelCiphertext EncryptionState.rows
  simp only [coins, firstEq, secondEq]
  rfl

private theorem ofFn_finProd {r s : ℕ} (f : Fin (r * s) → Bool) :
    List.ofFn f = (List.finRange r).flatMap (fun i => List.ofFn (fun j : Fin s => f (finProdFinEquiv (i, j)))) := by
  rw [List.ofFn_mul (m := r) (n := s)]
  simp only [List.flatMap_def, List.finRange, List.map_ofFn]
  apply congrArg (List.flatten : List (List Bool) → List Bool)
  apply congrArg (List.ofFn : (Fin r → List Bool) → List (List Bool))
  funext i
  apply congrArg (List.ofFn : (Fin s → Bool) → List Bool)
  funext j
  apply congrArg f
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  ac_rfl

theorem paddedPowerB_eq (valid : C.Valid) (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) :
    paddedPowerB C (paddedCipherInputOf C I pk x tape) = List.ofFn E.powerB := by
  let root : Fin C.levels := ⟨0, C.levels_pos valid⟩
  let draw := C.scalarTapeWidth I
  let width := C.pairing.elementLength .two (C.groupIndex I)
  have group := paddedCipherQuad_group C I pk x tape root
  have key := paddedEncryptionState_pk hE
  have rawB := paddedEncryptionState_rawB hE
  have power : paddedPowerB C (paddedCipherInputOf C I pk x tape) =
      (List.range (2 * wB draw)).flatMap (paddedPowerBWord (pk.quad root).group draw tape) := by
    cases I
    unfold paddedPowerB
    change (List.range (2 * wB draw)).flatMap
      (paddedPowerBWord (paddedQuadGroup C (paddedCipherQuad C (paddedCipherInputOf C _ pk x tape) root.val))
        draw tape) = _
    rw [group]
    rfl
  rw [power, range_eq_finRange, List.flatMap_map, ofFn_finProd (r := 2 * wB draw) (s := width)]
  apply List.flatMap_congr
  intro entry _
  rw [paddedPowerBWord_eq]
  apply congrArg (List.ofFn : (Fin width → Bool) → List Bool)
  funext bit
  unfold EncryptionState.powerB
  simp only [dite_eq_left (C.levels_pos valid), rawB, Equiv.symm_apply_apply]
  rw [key]

theorem paddedCipherWord_eq (valid : C.Valid) (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) :
    paddedCipherWord C (paddedCipherInputOf C I pk x tape) = E.ciphertext.word := by
  simp only [paddedCipherWord, EncryptionState.ciphertext, Ciphertext.word, ciphertextWord, paddedPowerB_eq valid pk x tape hE]
  apply congrArg (fun word => List.ofFn E.powerB ++ word)
  apply List.flatMap_congr
  intro t _
  exact paddedLevelWord_eq pk x tape (C.seedFits I valid) hE t

end Obfuscation.FE1.PublicWorkNetwork

end
