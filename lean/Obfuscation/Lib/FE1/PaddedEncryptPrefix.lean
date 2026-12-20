module

public import Obfuscation.Lib.FE1.PaddedEncryptGroups
public import Obfuscation.Lib.FE1.PublicWorkSeedPrinter
public import Obfuscation.Lib.FE1.PublicWorkInputShares
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.BitVec
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's Boolean circuit evaluator, list maps and
`BitString.bitEquiv_symm_foldl_xor`, and Mathlib's integer scalar casts,
`Fin.sum_univ_succ`, and `CharTwo.neg_eq`.
Checks the seed, share and matrix fields of encryption with an arbitrary
tape, using the native false extension of a short tape.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits ExpGarbling Sharing Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

def paddedSeedWord (C : Configuration) (I : Instance)
    (wirings : List (List Bool)) (tape : List Bool) (ordinal : ℕ) : List Bool :=
  let code := (seedRawJob C I wirings ordinal).2
  let width := (C.nativeGenerator I).seedSampler.coins
  let offset := C.padBits I + C.inputSplitWidth I + ordinal * C.seedTapeWidth I
  Complexity.evalCircuitOutputs code (terminalReadWord width offset tape)

theorem paddedSeedWord_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E) (p : SeedLocation C I) :
    paddedSeedWord C I (List.ofFn (List.ofFn ∘ pk.wirings)) tape (seedOrdinal C I p).val =
      List.ofFn (E.seeds p.1.1 p.1.2 p.2) := by
  let n := seedOrdinal C I p
  have code := congrArg Prod.snd (seedRawJob_eq pk fit (le_refl (C.encryptionPrefixWidth I)) n)
  change (seedRawJob C I (List.ofFn (List.ofFn ∘ pk.wirings)) n.val).2 =
    (seedCircuit pk ((seedOrdinal C I).symm n).1.1).code at code
  have location : (seedOrdinal C I).symm n = p := Equiv.symm_apply_apply _ _
  rw [location] at code
  unfold paddedSeedWord
  change Complexity.evalCircuitOutputs (seedRawJob C I _ n.val).2 (terminalReadWord _ _ tape) = _
  rw [code, terminalReadWord, Complexity.evalCircuitOutputs_code]
  have read : tapeWord (C.nativeGenerator I).seedSampler.coins (seedOffset C I n) tape =
      fun j => tapeWord (C.seedTapeWidth I) (seedOffset C I n) tape (Fin.castLE fit j) := by
    funext j
    rfl
  change List.ofFn (evalCircuit (seedCircuit pk p.1.1)
    (tapeWord _ (seedOffset C I n) tape)) = _
  rw [read, eval_seedCircuit pk _ fit]
  unfold encryptionState at hE
  simp only [dite_eq_left fit] at hE
  cases hE
  simp only [seedOffset, n, seedOrdinal_val]
  rfl

theorem computable_paddedSeedWord (C : Configuration) (valid : C.Valid)
    {α : Type} {enc : α ↪ List Bool} {shape : α → Shape} {wirings : α → List (List Bool)}
    {tape : α → List Bool} {ordinal : α → ℕ}
    (hs : ComputableInPolyTime shape enc shapeEncoding)
    (hw : ComputableInPolyTime wirings enc (encList encBits))
    (ht : ComputableInPolyTime tape enc encBits)
    (ho : ComputableInPolyTime ordinal enc encUnary) :
    ComputableInPolyTime (fun a => paddedSeedWord C (instanceOfShape (shape a)) (wirings a)
      (tape a) (ordinal a)) enc encBits := by
  have hNative := (computable_nativeLength C).comp hs
  have hShare := unary_div' (unary_div' ho ((computable_matrixSide C).comp hs))
    ((computable_matrixTypes C).comp hs)
  have hWiring := listGetDWithInput hw hShare []
  have hPrinter := valid.1.2.2.2.2.2.2.2
  have hCode := (computable_samplerCode C.generator hPrinter C.constants.tapeExponent).comp
    (hNative.prod hWiring)
  have hWidth := (computable_seedCoins hPrinter).comp hNative
  have hOffset := unary_add' (unary_add' ((computable_padBits C).comp hs)
    ((computable_inputSplitWidth C).comp hs)) (unary_mul' ho ((computable_seedTapeWidth C).comp hs))
  exact Complexity.computableInPolyTime_evalCircuitOutputs hCode
    (terminalReadWord_polyTime hWidth hOffset ht)

/-- A specified share reads a free bit or completes the parity of the column. -/
def paddedInputShare (C : Configuration) (I : Instance)
    (message tape : List Bool) (share bit : ℕ) : Bool :=
  let free := fun s => tape.getD (C.padBits I + s * C.extendedWidth I + bit) false
  if share < C.sharingIndex I then free share else
    let original := if bit < I.messageWidth then message.getD bit false
      else tape.getD (bit - I.messageWidth) false
    (original :: (List.range (C.sharingIndex I)).map free).foldl Bool.xor false

theorem paddedInputShare_eq (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {E : EncryptionState C I} (hE : encryptionState pk x tape = some E)
    (s : Fin (C.shares I)) (i : Fin (C.extendedWidth I)) :
    paddedInputShare C I (List.ofFn x) tape s.val i.val = decide (E.inputShares s i = 1) := by
  unfold encryptionState at hE
  simp only [dite_eq_left fit] at hE
  cases hE
  let free := fun (u : ℕ) (j : Fin (C.extendedWidth I)) =>
    tape.getD (C.padBits I + u * C.extendedWidth I + j.val) false
  let raw := tapeWord (C.padBits I) 0 tape
  have eqBit (b : Bool) : bitValue b = BitString.bitEquiv.symm b := by cases b <;> rfl
  have eqOne (b : Bool) : b = decide (bitValue b = 1) := by cases b <;> simp [bitValue]
  have original : (if i.val < I.messageWidth then (List.ofFn x).getD i.val false
      else tape.getD (i.val - I.messageWidth) false) = globalMessage x raw i := by
    refine Fin.addCases (m := I.messageWidth) (n := C.padBits I) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.val_castAdd, ite_eq_left j.isLt, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),
        List.getElem_ofFn]
      exact (Fin.append_left x raw j).symm
    · simp only [Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right ..), ite_false, Nat.add_sub_cancel_left,
        globalMessage, bitsAppend, Fin.append_right, raw, tapeWord, List.drop_zero, BitString.ofList]
  simp only [← List.getD_eq_getElem?_getD]
  change paddedInputShare C I (List.ofFn x) tape s.val i.val = decide
    (sharingInputSplit (globalMessage x raw) (fun u j => bitValue (free u.val j)) s i = 1)
  rw [paddedInputShare]
  simp only [sharingInputSplit, ProbComp.completeShares, Nat.add_sub_cancel]
  split
  · exact eqOne _
  · rw [original]
    suffices h : bitValue ((globalMessage x raw i :: (List.range (C.sharingIndex I)).map
        (fun s => free s i)).foldl Bool.xor false) =
        (bitValue ∘ globalMessage x raw - ∑ u : Fin (C.sharingIndex I), fun j => bitValue (free u.val j)) i from
      (eqOne _).trans (congrArg (fun z : ZMod 2 => decide (z = 1)) h)
    rw [eqBit, BitString.bitEquiv_symm_foldl_xor]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply,
      Pi.sub_apply, Finset.sum_apply, ← eqBit, CharTwo.sub_eq_add]
    congr 1
    have ranges : List.range (C.sharingIndex I) = List.ofFn (fun u : Fin (C.sharingIndex I) => u.val) :=
      by
        apply List.ext_getElem (by simp)
        intro n hn _
        simp
    rw [ranges, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, eqBit]

theorem computable_paddedInputShare (C : Configuration) {α : Type} {enc : α ↪ List Bool}
    {shape : α → Shape} {message tape : α → List Bool} {share bit : α → ℕ}
    (hs : ComputableInPolyTime shape enc shapeEncoding)
    (hx : ComputableInPolyTime message enc encBits) (ht : ComputableInPolyTime tape enc encBits)
    (hu : ComputableInPolyTime share enc encUnary) (hi : ComputableInPolyTime bit enc encUnary) :
    ComputableInPolyTime (fun a => paddedInputShare C (instanceOfShape (shape a)) (message a) (tape a)
      (share a) (bit a)) enc encBool := by
  let length := hs.snd'.fst'
  let width := (computable_extendedWidth C).comp hs
  let pad := (computable_padBits C).comp hs
  let free := fun a u => (tape a).getD (C.padBits (instanceOfShape (shape a)) +
    u * C.extendedWidth (instanceOfShape (shape a)) + bit a) false
  let hFree := bitsGetDWithInput ht (unary_add' (unary_add' pad (unary_mul' hu width)) hi) false
  let count := (computable_sharingIndex C).comp hs
  let hFreeList := mapWithInput (encIn := enc) (encB := encBool) (f := free)
    (range.comp count) (bitsGetDWithInput (ht.comp (fst enc encUnary))
      (unary_add' (unary_add' (pad.comp (fst enc encUnary))
        (unary_mul' (snd enc encUnary) (width.comp (fst enc encUnary))))
        (hi.comp (fst enc encUnary))) false)
  let hOriginal := (unary_lt' hi length).ite (bitsGetDWithInput hx hi false)
    (bitsGetDWithInput ht (unary_sub' hi length) false)
  let hRemainder := listToBits.comp ((cons encBool).comp (hOriginal.prod hFreeList))
  refine (ite_decide (unary_lt' hu count) hFree
    (bitsFoldlWithInput Bool.xor hRemainder (const false))).of_enc_eq ?_
  intro a
  dsimp only [Function.comp_apply, paddedInputShare, instanceOfShape, free]
  congr 2
  by_cases h : bit a < (shape a).2.1 <;> simp [h]

/-- Group word of the row-major matrix entry. -/
def paddedPowerBWord {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)
    (draw : ℕ) (tape : List Bool) (entry : ℕ) : List Bool :=
  let number := (BitString.equivFin draw (tapeWord draw (entry * draw) tape)).val
  List.ofFn (G.bracket .two (number : G.Scalar))

theorem computable_paddedPowerBWord {α : Type} {enc : α ↪ List Bool} {F : def_pairing}
    {P : Theorem.PairingImplementation F} {κ draw entry : α → ℕ}
    {G : ∀ x, EncodedGroup F (κ x)} {tape : α → List Bool}
    (valid : P.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hG : ComputableInPolyTime (fun a => List.ofFn (G a).description) enc encBits)
    (hd : ComputableInPolyTime draw enc encUnary) (ht : ComputableInPolyTime tape enc encBits)
    (he : ComputableInPolyTime entry enc encUnary) :
    ComputableInPolyTime (fun a => paddedPowerBWord (G a) (draw a) (tape a) (entry a)) enc encBits := by
  refine (EncodedGroup.computable_paddedBracket valid .two hκ hG
    (computable_paddedTapeDraw hd (unary_to_binary.comp (unary_mul' he hd)) ht)).of_enc_eq ?_
  intro a
  dsimp only [paddedPowerBWord, Function.comp_apply]
  rw [Int.cast_natCast]

theorem paddedPowerBWord_eq {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ) (draw : ℕ)
    (tape : List Bool) (entry : Fin (2 * wB draw)) :
    paddedPowerBWord G draw tape entry.val =
      List.ofFn (G.bracket .two (matrixB (tapeWord (NB draw) 0 tape)
        (finProdFinEquiv.symm entry).1 (finProdFinEquiv.symm entry).2)) := by
  dsimp only [paddedPowerBWord, matrixB, wordValue, wordVector]
  rw [BitString.toNat_equivBitVec_eq_equivFin]
  apply congrArg (fun bits : def_bits draw => List.ofFn
    (G.bracket .two ((BitString.equivFin draw bits).val : G.Scalar)))
  funext i
  simp only [rawBBitIndex, Prod.mk.eta, Equiv.apply_symm_apply, tapeWord, BitString.ofList,
    List.getD_eq_getElem?_getD, List.drop_zero, List.getElem?_drop, finProdFinEquiv_apply_val]
  rw [Nat.mul_comm, Nat.add_comm]

end Obfuscation.FE1.PublicWorkNetwork

end
