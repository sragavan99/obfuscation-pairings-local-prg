module

public import Obfuscation.Lib.FE1.OrderRootInput
import Obfuscation.Lib.FE1.OrderTapePacking

/-!
Outside Lean: cslib-frontier's `BitString.blocksEquiv` and `BitString.block_apply`,
Mathlib's `Equiv.curry`, `Equiv.arrowCongr`, `Fin.appendEquiv`,
`PMF.uniformOfFintype_prod` and `PMF.uniformOfFintype_map_equiv`,
`finProdFinEquiv_apply_val`, and Lean's list indexing equations.
Checks that the native encryption prefix reads independent padding, input-split
bits and seed tapes at the prescribed offsets in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling Sharing

variable {C : Configuration} {I : Instance}

private def flattenSeedTapes (C : Configuration) (I : Instance) :
    OrderSeedTapes C I ≃ (Fin (C.seedBlockCount I) → def_bits (C.seedTapeWidth I)) :=
  let out := def_bits (C.seedTapeWidth I)
  let access := Equiv.prodCongr
    (finProdFinEquiv : Fin (C.shares I) × Fin (C.matrixTypes I) ≃ Fin (C.shares I * C.matrixTypes I))
    (Equiv.refl (Fin (C.matrixSide I)))
  (Equiv.curry (Fin (C.shares I)) (Fin (C.matrixTypes I)) (Fin (C.matrixSide I) → out)).symm.trans
    ((Equiv.curry (Fin (C.shares I) × Fin (C.matrixTypes I)) (Fin (C.matrixSide I)) out).symm.trans
      ((Equiv.arrowCongr (access.trans finProdFinEquiv) (Equiv.refl out))))

abbrev OrderPrefixDraws (C : Configuration) (I : Instance) :=
  (def_bits (C.padBits I) × def_bits (C.inputSplitWidth I)) × OrderSeedTapes C I

private def packPrefixWords {a b c : ℕ} {Seeds : Type} (seed : Seeds ≃ def_bits c) :
    ((def_bits a × def_bits b) × Seeds) ≃ def_bits (a + b + c) :=
  ((Fin.appendEquiv (α := Bool) a b).prodCongr seed).trans (Fin.appendEquiv (α := Bool) (a + b) c)

private theorem packPrefixWords_list {a b c : ℕ} {Seeds : Type} (seed : Seeds ≃ def_bits c)
    (p : (def_bits a × def_bits b) × Seeds) (suffix : List Bool) :
    List.ofFn (packPrefixWords seed p) ++ suffix =
      List.ofFn p.1.1 ++ (List.ofFn p.1.2 ++ (List.ofFn (seed p.2) ++ suffix)) := by
  change List.ofFn (@Fin.append (a + b) c Bool (Fin.append p.1.1 p.1.2) (seed p.2)) ++ suffix = _
  simp only [List.ofFn_fin_append, List.append_assoc]

private def packSeedTapes (C : Configuration) (I : Instance) :
    OrderSeedTapes C I ≃ def_bits (C.seedBlockCount I * C.seedTapeWidth I) :=
  (flattenSeedTapes C I).trans Cslib.BitString.blocksEquiv.symm

/-- Pack the independent raw padding, split bits, and seed-sampler tapes. -/
def packEncryptionPrefix (C : Configuration) (I : Instance) :
    OrderPrefixDraws C I ≃ def_bits (C.encryptionPrefixWidth I) :=
  packPrefixWords (a := C.padBits I) (b := C.inputSplitWidth I) (packSeedTapes C I)

private theorem prefixList (p : OrderPrefixDraws C I) (suffix : List Bool) :
    List.ofFn (packEncryptionPrefix C I p) ++ suffix =
      List.ofFn p.1.1 ++ (List.ofFn p.1.2 ++
        (List.ofFn (Cslib.BitString.blocksEquiv.symm (flattenSeedTapes C I p.2)) ++ suffix)) :=
  packPrefixWords_list (a := C.padBits I) (b := C.inputSplitWidth I) (packSeedTapes C I) p suffix

private theorem seedTape_read (p : OrderPrefixDraws C I) (suffix : List Bool)
    (u : Fin (C.shares I)) (a : Fin (C.matrixTypes I)) (j : Fin (C.matrixSide I)) :
    let addr := (u.val * C.matrixTypes I + a.val) * C.matrixSide I + j.val
    tapeWord (C.seedTapeWidth I) (C.padBits I + C.inputSplitWidth I + addr * C.seedTapeWidth I)
      (List.ofFn (packEncryptionPrefix C I p) ++ suffix) = p.2 u a j := by
  intro addr
  let ix := finProdFinEquiv (finProdFinEquiv (u, a), j)
  have address : ix.val = addr := by
    simp only [ix, addr, finProdFinEquiv_apply_val]
    rw [Nat.mul_comm _ u.val, Nat.mul_comm (C.matrixSide I)]
    ac_rfl
  rw [prefixList, ← address]
  have prefixOffset : C.padBits I + C.inputSplitWidth I + ix.val * C.seedTapeWidth I =
      (List.ofFn p.1.1).length + ((List.ofFn p.1.2).length + ix.val * C.seedTapeWidth I) := by
    rw [List.length_ofFn, List.length_ofFn, Nat.add_assoc]
  rw [prefixOffset, tapeWord_after_prefix, tapeWord_after_prefix]
  let flat := flattenSeedTapes C I p.2
  have hfits : ix.val * C.seedTapeWidth I + C.seedTapeWidth I ≤
      (List.ofFn (Cslib.BitString.blocksEquiv.symm flat)).length := by
    rw [List.length_ofFn, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ ix.isLt
  rw [tapeWord_before_suffix _ _ hfits]
  have read : tapeWord (C.seedTapeWidth I) (ix.val * C.seedTapeWidth I)
      (List.ofFn (Cslib.BitString.blocksEquiv.symm flat)) = flat ix := by
    funext b
    let ixb := finProdFinEquiv (ix, b)
    have hval : ix.val * C.seedTapeWidth I + b.val = ixb.val := by
      change _ = _ + _
      ac_rfl
    have fits : ixb.val < C.seedBlockCount I * C.seedTapeWidth I := ixb.isLt
    simp only [tapeWord, Cslib.BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop,
      hval, List.getElem?_ofFn, dite_eq_left fits, Option.getD_some]
    exact congrFun (congrFun (Cslib.BitString.block_blocksEquiv_symm flat) ix) b
  rw [read]
  let e : ((Fin (C.shares I) × Fin (C.matrixTypes I)) × Fin (C.matrixSide I)) ≃ Fin (C.seedBlockCount I) :=
    ((finProdFinEquiv : Fin (C.shares I) × Fin (C.matrixTypes I) ≃ Fin (C.shares I * C.matrixTypes I)).prodCongr
      (Equiv.refl (Fin (C.matrixSide I)))).trans finProdFinEquiv
  change Function.uncurry (Function.uncurry p.2) (e.symm (e ((u, a), j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem splitTape_read (p : OrderPrefixDraws C I) (suffix : List Bool)
    (u : Fin (C.sharingIndex I)) (j : Fin (C.extendedWidth I)) :
    (List.ofFn (packEncryptionPrefix C I p) ++ suffix)[C.padBits I + u.val * C.extendedWidth I + j.val]?.getD false =
      p.1.2 (finProdFinEquiv (u, j)) := by
  let ix : Fin (C.inputSplitWidth I) := finProdFinEquiv (u, j)
  have address : C.padBits I + u.val * C.extendedWidth I + j.val = (List.ofFn p.1.1).length + ix.val := by
    simp only [ix, List.length_ofFn, finProdFinEquiv_apply_val]
    ac_rfl
  rw [prefixList, address, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [List.length_ofFn]; exact ix.isLt),
    List.getElem?_ofFn, dite_eq_left ix.isLt, Option.getD_some]
  rfl

private theorem padTape_read (p : OrderPrefixDraws C I) (suffix : List Bool) :
    tapeWord (C.padBits I) 0 (List.ofFn (packEncryptionPrefix C I p) ++ suffix) = p.1.1 := by
  rw [prefixList, tapeWord_before_suffix _ _ (by simp only [List.length_ofFn, Nat.zero_add]; rfl)]
  simp only [tapeWord, List.drop_zero, Cslib.BitString.ofList_ofFn]

theorem encryptionState_fromPrefix (pk : PublicKey C I) (x : def_bits I.messageWidth)
    (draws : OrderPrefixDraws C I) (suffix : List Bool)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I) :
    let tape := List.ofFn (packEncryptionPrefix C I draws) ++ suffix
    encryptionState pk x tape = some
      ⟨pk, draws.1.1,
        sharingInputSplit (globalMessage x draws.1.1) (fun u i => bitValue (draws.1.2 (finProdFinEquiv (u, i)))),
        OutputMatrix.columnSeedsFromFields (C.nativeGenerator I) fit
          (fun u => bitsLeft (n := SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (pk.wirings u)) draws.2,
        tape⟩ := by
  simp only [encryptionState, dite_eq_left fit, padTape_read, splitTape_read, seedTape_read]


namespace SetupPlan

open Cslib.Probability

variable {o : ℕ} (S : SetupPlan C I o)

abbrev EncryptionSuffixDraws := (t : Fin C.levels) → LevelTapeDraws S t

abbrev packEncryptionSuffix (coins : S.EncryptionSuffixDraws) : List Bool :=
  (List.ofFn fun t => packLevelTape S t (coins t)).flatten

private theorem ofFn_equivCast {a b : ℕ} (h : a = b) (bits : def_bits a) :
    List.ofFn (Equiv.cast (congrArg def_bits h) bits) = List.ofFn bits := by
  subst b
  rfl

theorem exactEncryptionTape_prefix (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I) :
    S.exactEncryptionTape = (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind fun leading =>
      (PMF.uniformOfFintype S.EncryptionSuffixDraws).map fun suffix =>
        List.ofFn (packEncryptionPrefix C I leading) ++ S.packEncryptionSuffix suffix := by
  let equiv := (packEncryptionPrefix C I).trans (Equiv.cast (congrArg def_bits prefixWidth.symm))
  rw [exactEncryptionTape_fromDraws]
  unfold EncryptionTapeDraws
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rw [← PMF.uniformOfFintype_map_equiv equiv, PMF.bind_map]
  simp only [Function.comp_def, Equiv.trans_apply, equiv]
  apply congrArg (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind
  funext leading
  apply congrArg (PMF.uniformOfFintype S.EncryptionSuffixDraws).map
  funext suffix
  exact congrArg (· ++ S.packEncryptionSuffix suffix)
    (ofFn_equivCast prefixWidth.symm (packEncryptionPrefix C I leading))

/-- The encryption state from an independently packed leading and suffix. -/
@[expose] def honestStateFromPrefix (x : def_bits I.messageWidth) (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (tail : List Bool) (leading : OrderPrefixDraws C I) (suffix : List Bool) : OrderHonestState S :=
  let pk := (S.issue tail).publicKey
  let tape := List.ofFn (packEncryptionPrefix C I leading) ++ suffix
  let shares := sharingInputSplit (globalMessage x leading.1.1)
    (fun u i => bitValue (leading.1.2 (finProdFinEquiv (u, i))))
  let seeds := OutputMatrix.columnSeedsFromFields (C.nativeGenerator I) fit
    (fun u => bitsLeft (n := SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (pk.wirings u)) leading.2
  ⟨tail, ⟨pk, leading.1.1, shares, seeds, tape⟩, rfl⟩

theorem orderState_exact_prefix (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I) :
    S.orderState x true = S.exactSetupTail.bind fun tail =>
      (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind fun leading =>
        (PMF.uniformOfFintype S.EncryptionSuffixDraws).map fun suffix =>
          some (S.honestStateFromPrefix x fit tail leading (S.packEncryptionSuffix suffix)) := by
  simp only [SetupPlan.orderState, ite_true, S.exactEncryptionTape_prefix prefixWidth, PMF.map_bind,
    PMF.map_comp, Function.comp_def, encryptionState_fromPrefix _ x _ _ fit, Option.map_some]
  rfl

end SetupPlan

end Obfuscation.FE1

end
