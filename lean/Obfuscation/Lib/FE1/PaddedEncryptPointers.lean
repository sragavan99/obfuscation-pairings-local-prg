module

public import Obfuscation.Lib.FE1.PaddedEncryptInput
public import Obfuscation.Lib.FE1.PaddedEncryptPrefix
public import Obfuscation.Lib.FE1.PaddedEncryptSelectorWeights
public import Obfuscation.Lib.FE1.PublicWorkWeightAddresses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: cslib-frontier's polynomial-time option composition,
bounded unary conversion, list lookup, and list predicates.
Checks the native pointer fallbacks and bit products on an arbitrary
parsed key, message, and tape.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

theorem paddedEncryptionState_pk {pk : PublicKey C I} {x : def_bits I.messageWidth}
    {tape : List Bool} {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) : E.pk = pk := by
  by_cases fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I
  · simp only [encryptionState, dite_eq_left fit, Option.some.injEq] at hE
    exact congrArg EncryptionData.pk hE.symm
  · simp only [encryptionState, dite_eq_right fit, reduceCtorEq] at hE

theorem paddedEncryptionState_tape {pk : PublicKey C I} {x : def_bits I.messageWidth}
    {tape : List Bool} {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) : E.tape = tape := by
  by_cases fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I
  · simp only [encryptionState, dite_eq_left fit, Option.some.injEq] at hE
    exact congrArg EncryptionData.tape hE.symm
  · simp only [encryptionState, dite_eq_right fit, reduceCtorEq] at hE

theorem paddedEncryptionState_rawB {pk : PublicKey C I} {x : def_bits I.messageWidth}
    {tape : List Bool} {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) :
    E.rawB = tapeWord (C.padBits I) 0 tape := by
  by_cases fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I
  · simp only [encryptionState, dite_eq_left fit, Option.some.injEq] at hE
    exact congrArg EncryptionData.rawB hE.symm
  · simp only [encryptionState, dite_eq_right fit, reduceCtorEq] at hE

def paddedSeedPointer (C : Configuration) (p : PaddedEncryptInput) (share type column address : ℕ)
    (positive : Bool) : Bool :=
  let I := paddedCipherInstance p
  if share < C.shares I ∧ type < C.matrixTypes I ∧ column < C.matrixSide I ∧ address < C.nativeLength I then
    let u := min (C.shares I) share
    let a := min (C.matrixTypes I) type
    let j := min (C.matrixSide I) column
    let ordinal := (u * C.matrixTypes I + a) * C.matrixSide I + j
    let word := paddedSeedWord C I (paddedCipherWirings p) (paddedCipherTape p) ordinal
    word.getD (min word.length address) false == positive
  else false

def paddedPointerWeight (C : Configuration) (p : PaddedEncryptInput) (node invocation item bit : ℕ)
    (grid : Bool) : Bool :=
  let found := (rawSelectorAt C (p.1, p.2.1) node).getD (C.levels, ([], []))
  if found.1 + 1 < C.levels then
    paddedSelectorWeightBit C (paddedCipherQuadAt C p (min C.levels (found.1 + 1)), found.2) invocation item bit grid
  else false

def paddedReadPointer (C : Configuration) (p : PaddedEncryptInput) (ptr : RawPointer) : Bool :=
  let args := ptr.1
  let tag := args.getD 0 0
  let a := args.getD 1 0
  let b := args.getD 2 0
  let c := args.getD 3 0
  let d := args.getD 4 0
  if tag = 0 then paddedSeedPointer C p a b c d ptr.2
  else paddedPointerWeight C p a b c d (tag == 1)

def paddedBitProduct (C : Configuration) (p : PaddedEncryptInput) (product : RawProduct) : Bool :=
  product.1 && product.2.all (paddedReadPointer C p)

private theorem paddedSeedPointer_eq (pk : PublicKey C I) (x : def_bits I.messageWidth)
    (tape : List Bool) (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) (share type column address : ℕ)
    (positive : Bool) :
    paddedSeedPointer C (paddedCipherInputOf C I pk x tape) share type column address positive =
      E.readPointer (.seed share type column address positive) := by
  cases I
  unfold paddedSeedPointer EncryptionState.readPointer
  dsimp only [paddedCipherInstance, paddedCipherInputOf, instanceOfShape]
  split
  · rename_i h
    rcases h with ⟨hShare, hType, hCol, hAddr⟩
    rw [dite_eq_left hShare, dite_eq_left hType, dite_eq_left hCol, dite_eq_left hAddr,
      Nat.min_eq_right hShare.le, Nat.min_eq_right hType.le, Nat.min_eq_right hCol.le]
    let p : SeedLocation C _ := ((⟨share, hShare⟩, ⟨type, hType⟩), ⟨column, hCol⟩)
    have job := paddedSeedWord_eq pk x tape fit hE p
    rw [seedOrdinal_val] at job
    simp only [paddedCipherWirings, paddedCipherTape, rawPublicKey]
    rw [job]
    rw [List.length_ofFn, Nat.min_eq_right hAddr.le]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hAddr, Option.getD_some]
    rfl
  · rename_i h
    split
    · rename_i hs
      split
      · rename_i ht
        split
        · rename_i hc
          split
          · rename_i hb
            exact (h ⟨hs, ht, hc, hb⟩).elim
          · rfl
        · rfl
      · rfl
    · rfl

private theorem paddedPointerWeight_eq (pk : PublicKey C I) (x : def_bits I.messageWidth)
    (tape : List Bool) {E : EncryptionState C I} (hE : encryptionState pk x tape = some E)
    (node invocation item bit : ℕ) (grid : Bool) :
    paddedPointerWeight C (paddedCipherInputOf C I pk x tape) node invocation item bit grid =
      E.weight node invocation item bit grid := by
  have key := paddedEncryptionState_pk hE
  have coins := paddedEncryptionState_tape hE
  cases I
  unfold paddedPointerWeight EncryptionState.weight
  have hLoc : rawSelectorAt C (weightKeyInput pk) node =
      (E.selectorAt node).map (fun p => (p.1.val, p.2.raw)) := by
    rw [rawSelectorAt_eq]
    unfold selectorAtPublic EncryptionState.selectorAt
    rw [key]
  dsimp only [paddedCipherInputOf]
  rw [show rawSelectorAt C (_, rawPublicKey pk) node = (E.selectorAt node).map
    (fun p => (p.1.val, p.2.raw)) from hLoc]
  cases hS : E.selectorAt node with
  | none =>
    simp only [Option.map_none, Option.getD_none, Nat.not_lt.mpr (Nat.le_add_right ..), ite_false,
      bind, Option.bind_none, Option.getD_none]
  | some loc =>
    rcases loc with ⟨old, S⟩
    dsimp only [Option.map_some, Option.getD_some, bind, Option.bind_some]
    by_cases hNext : old.val + 1 < C.levels
    · simp only [hNext, ite_true, Nat.min_eq_right hNext.le]
      let next : Fin C.levels := ⟨old.val + 1, hNext⟩
      rw [paddedCipherQuadAt_eq C _ next]
      rw [paddedSelectorWeightBit_eq]
      have hG := paddedCipherQuad_group C _ pk x tape next
      simp only [coins, dite_true]
      rw [key]
      rw [show (pk.quad ⟨old.val + 1, hNext⟩).group =
        paddedQuadGroup C (paddedCipherQuad C (paddedCipherInputOf C _ pk x tape) next.val) from hG.symm]
      rfl
    · simp only [hNext, ite_false, dite_false, Option.getD_none]

theorem paddedReadPointer_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) (ptr : BitPointer) :
    paddedReadPointer C (paddedCipherInputOf C I pk x tape) ptr.raw = E.readPointer ptr := by
  cases ptr with
  | seed share type col address pos => exact paddedSeedPointer_eq pk x tape fit hE share type col address pos
  | gridWeight node invocation grid bit => exact paddedPointerWeight_eq pk x tape hE node invocation grid bit true
  | matchingWeight node invocation matching bit => exact paddedPointerWeight_eq pk x tape hE node invocation matching bit false

theorem paddedBitProduct_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) (product : BitProduct) :
    paddedBitProduct C (paddedCipherInputOf C I pk x tape) product.raw = product.value E.readPointer := by
  simp only [paddedBitProduct, BitProduct.raw, BitProduct.value, List.all_map]
  congr 2
  funext ptr
  exact paddedReadPointer_eq pk x tape fit hE ptr

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {p : α → PaddedEncryptInput}
  (hp : ComputableInPolyTime p enc paddedEncryptInputEncoding) (C : Configuration) (valid : C.Valid)

include hp valid

theorem computable_paddedSeedPointer {share type column address : α → ℕ} {positive : α → Bool}
    (hu : ComputableInPolyTime share enc encNat) (ha : ComputableInPolyTime type enc encNat)
    (hj : ComputableInPolyTime column enc encNat) (hb : ComputableInPolyTime address enc encNat)
    (hs : ComputableInPolyTime positive enc encBool) :
    ComputableInPolyTime (fun a => paddedSeedPointer C (p a) (share a) (type a) (column a) (address a) (positive a))
      enc encBool := by
  have shares := (computable_shares C).comp hp.fst'
  have types := (computable_matrixTypes C).comp hp.fst'
  have side := (computable_matrixSide C).comp hp.fst'
  have width := (computable_nativeLength C).comp hp.fst'
  have guardU := binary_lt' hu (unary_to_binary.comp shares)
  have guardA := binary_lt' ha (unary_to_binary.comp types)
  have guardJ := binary_lt' hj (unary_to_binary.comp side)
  have guardB := binary_lt' hb (unary_to_binary.comp width)
  have combine {b c : α → Bool} (h₁ : ComputableInPolyTime b enc encBool)
      (h₂ : ComputableInPolyTime c enc encBool) :=
    (of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 && p.2)).comp (h₁.prod h₂)
  have guard := combine guardU (combine guardA (combine guardJ guardB))
  have u := binary_min_unary' shares hu
  have a := binary_min_unary' types ha
  have j := binary_min_unary' side hj
  have ordinal := unary_add' (unary_mul' (unary_add' (unary_mul' u types) a) side) j
  have word := computable_paddedSeedWord C valid hp.fst' hp.snd'.fst'.fst' hp.snd'.snd'.snd' ordinal
  have b := bitsGetDWithInput word (binary_min_unary' (length_bits.comp word) hb) false
  refine (guard.ite (beq b hs) (const false)).of_enc_eq ?_
  intro a
  simp only [paddedSeedPointer, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]

theorem computable_paddedPointerWeight {node invocation item bit : α → ℕ} {grid : α → Bool}
    (hn : ComputableInPolyTime node enc encNat) (hv : ComputableInPolyTime invocation enc encNat)
    (hi : ComputableInPolyTime item enc encNat) (hb : ComputableInPolyTime bit enc encNat)
    (hg : ComputableInPolyTime grid enc encBool) :
    ComputableInPolyTime (fun a => paddedPointerWeight C (p a) (node a) (invocation a) (item a) (bit a) (grid a))
      enc encBool := by
  have found := optionGetDWithInput
    ((computable_rawSelectorAt C).comp ((hp.fst'.prod hp.snd'.fst').prod hn))
    (const (C.levels, ([], [])))
  have next := binary_add' found.fst' (const 1)
  have hQuad := computable_paddedCipherQuadAt C valid hp (binary_min_unary' (const C.levels) next)
  exact ite_decide (binary_lt' next (const C.levels))
    (computable_paddedSelectorWeightBit C valid (hQuad.prod found.snd') hv hi hb hg) (const false)

theorem computable_paddedReadPointer {ptr : α → RawPointer}
    (hr : ComputableInPolyTime ptr enc rawPointerEncoding) :
    ComputableInPolyTime (fun a => paddedReadPointer C (p a) (ptr a)) enc encBool := by
  have arg (j : ℕ) := listGetD_binary (encA := encNat) 0 hr.fst' (const j)
  exact ite_decide (decide_eq' (arg 0) (const 0))
    (computable_paddedSeedPointer hp C valid (arg 1) (arg 2) (arg 3) (arg 4) hr.snd')
    (computable_paddedPointerWeight hp C valid (arg 1) (arg 2) (arg 3) (arg 4) (beq (arg 0) (const 1)))

theorem computable_paddedBitProduct {product : α → RawProduct}
    (hr : ComputableInPolyTime product enc rawProductEncoding) :
    ComputableInPolyTime (fun a => paddedBitProduct C (p a) (product a)) enc encBool := by
  have rest := allWithInput (test := fun a ptr => paddedReadPointer C (p a) ptr) hr.snd' (computable_paddedReadPointer
    (hp.comp (fst enc rawPointerEncoding)) C valid (snd enc rawPointerEncoding))
  exact (of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 && p.2)).comp (hr.fst'.prod rest)

end Uniform

end Obfuscation.FE1.PublicWorkNetwork

end
