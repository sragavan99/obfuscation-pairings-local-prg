module

public import Obfuscation.Lib.FE1.PublicWorkPrefixPrinter
public import Obfuscation.Lib.FE1.PublicWorkLevelPrinterLaw
import Obfuscation.Lib.FE1.PublicWorkSeedPrinter

/-!
Checks that the raw prefix printer agrees with the typed encryption network
and that its first level reads the same registers and public key words.
Outside Lean: Lean's `List.getElem?_ofFn`, `List.map_ofFn`, and finite casts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Network SelectorNetwork

variable {C : Configuration} {I : Instance} {plan : PublicPlan C I}
  (correct : plan.InstructionsCorrect) (pk : PublicKey C I) (hIns : pk.instructions = plan.instructions)

private theorem rawPrefixInstance_eq : instanceOfShape (weightKeyInput pk).1 = I := by cases I; rfl

theorem rawPrefixWord_eq (t : Fin C.levels) :
    rawPrefixWord (weightKeyInput pk) t.val = List.ofFn (pk.levels t) := by
  simp only [rawPrefixWord, weightKeyInput, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    t.isLt, dite_true, Option.getD_some]

include correct hIns in
theorem rawPrefixTapeWidth_eq : rawPrefixTapeWidth C (weightKeyInput pk) = nativeTapeWidth pk := by
  change rawEncryptionTapeWidth C ((I.security, I.messageWidth, I.functionCap), pk.instructions.raw) =
    pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
  rw [hIns]
  exact rawEncryptionTapeWidth_eq_native correct

include correct hIns in
theorem rawPrefixInputs_eq : rawPrefixInputs C (weightKeyInput pk) = PrefixFits.inputs pk := by
  rw [rawPrefixInputs, rawPrefixTapeWidth_eq correct pk hIns]
  rfl

include correct hIns in
private theorem rawPrefixSeedWidth_eq : rawPrefixSeedWidth C (weightKeyInput pk) = PrefixFits.seedWidth pk := by
  simp only [rawPrefixSeedWidth, rawPrefixInputs_eq correct pk hIns, rawPrefixInstance_eq pk,
    PrefixFits.seedWidth, Network.batchWidth_eq]

include correct hIns in
private theorem rawPrefixConstWidth_eq : rawPrefixConstWidth C (weightKeyInput pk) = PrefixFits.constWidth pk := by
  simp only [rawPrefixConstWidth, rawPrefixSeedWidth_eq correct pk hIns, PrefixFits.constWidth,
    Network.batchWidth_eq, Nat.mul_one]

include correct hIns in
private theorem rawPrefixShareWidth_eq : rawPrefixShareWidth C (weightKeyInput pk) = PrefixFits.shareWidth pk := by
  simp only [rawPrefixShareWidth, rawPrefixConstWidth_eq correct pk hIns, rawPrefixInstance_eq pk,
    PrefixFits.shareWidth, Network.batchWidth_eq, Nat.mul_one]

include correct hIns in
private theorem rawPrefixPowerWidth_eq : rawPrefixPowerWidth C (weightKeyInput pk) = PrefixFits.powerWidth pk := by
  simp only [rawPrefixPowerWidth, rawPrefixShareWidth_eq correct pk hIns, PrefixFits.powerWidth,
    Network.batchWidth_eq, rawPowerBWidth, rawPrefixInstance_eq pk]

include correct hIns in
private theorem rawPrefixWeightInput_eq :
    rawPrefixWeightInput C (weightKeyInput pk) = (weightKeyInput pk, nativeTapeWidth pk, PrefixFits.seedWidth pk) := by
  rw [rawPrefixWeightInput, rawPrefixTapeWidth_eq correct pk hIns, rawPrefixSeedWidth_eq correct pk hIns]

include correct hIns in
theorem rawPrefixWidth_eq : rawPrefixWidth C (weightKeyInput pk) = PrefixFits.width pk := by
  rw [rawPrefixWidth, rawPrefixPowerWidth_eq correct pk hIns, rawWeightEnd_eq correct pk hIns]

private theorem prefix_off_val : (PrefixFits.off (pk := pk)).val = PrefixFits.seedWidth pk := by
  simp only [PrefixFits.off, PrefixFits.falsePower, Fin.val_castLE, constWire_val, Bool.toNat_false, Nat.add_zero]

private theorem prefix_on_val : (PrefixFits.on (pk := pk)).val = PrefixFits.seedWidth pk + 1 := by
  simp only [PrefixFits.on, Fin.val_castLE, constWire_val, Bool.toNat_true]

private theorem prefix_tapePower_val (j : ℕ) :
    (PrefixFits.tapePower (pk := pk) j).val = weightTapeAddress (weightKeyInput pk, nativeTapeWidth pk,
      PrefixFits.seedWidth pk) j := by
  let b : PrefixFits.inputs pk ≤ PrefixFits.powerWidth pk :=
    (le_batchWidth ..).trans ((le_batchWidth ..).trans ((le_batchWidth ..).trans (le_batchWidth ..)))
  have h := absTapeWire_val (I := I) (tapeWidth := nativeTapeWidth pk) (PrefixFits.base (pk := pk) b)
    (fun _ => rfl) (PrefixFits.falsePower (pk := pk)) j
  change (PrefixFits.tapePower (pk := pk) j).val = _ at h
  rw [h]
  simp only [weightTapeAddress, PrefixFits.falsePower, Fin.val_castLE, constWire_val, Bool.toNat_false,
    Nat.add_zero, weightKeyInput]

include correct hIns in
theorem rawPrefixSteps_eq (h : PrefixFits pk) (Q : InputParity) (P : LevelPrograms) :
    rawPrefixSteps C Q P (weightKeyInput pk) = (h.network Q P).rawSteps := by
  unfold PrefixFits.network
  rw [weightNetwork_rawSteps correct pk hIns _ (nativeTapeWidth pk) (PrefixFits.seedWidth pk) _ _
    (prefix_tapePower_val pk)]
  rw [show (h.power Q P.reduce).rawSteps = _ from
    rawPowerBSteps_eq P.reduce pk ⟨0, h.root⟩ (h.shares Q) h.padFits
      (PrefixFits.base (h.starts_shares Q).bound) (fun _ => rfl)]
  rw [show (h.shares Q).rawSteps = _ from
    rawSteps_shareBatch Q h.tape (PrefixFits.base h.starts_constants.bound) (fun _ => rfl) h.constants]
  unfold PrefixFits.constants PrefixFits.seeds
  rw [rawSteps_constantBatch, rawSteps_seedBatch, rawPrefixSteps, rawPrefixInstance_eq pk,
    rawPrefixWeightInput_eq correct pk hIns, rawPrefixWord_eq pk ⟨0, h.root⟩]
  rfl

include correct hIns in
theorem rawPrefixPowerWires_eq : rawPrefixPowerWires C (weightKeyInput pk) =
    (PrefixFits.powerWires (pk := pk)).map Fin.val := by
  rw [rawPrefixPowerWires, rawPrefixShareWidth_eq correct pk hIns, ← powerBOutput_range]
  rw [PrefixFits.powerWires, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rfl

include correct hIns in
theorem rawPrefixSource_matches (h : PrefixFits pk) :
    (rawPrefixSource C).Matches (weightKeyInput pk) pk h.levelInput := by
  refine ⟨rfl, rawPrefixWord_eq pk, rawPrefixWidth_eq correct pk hIns, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact (rawPrefixSeedWidth_eq correct pk hIns).trans (prefix_off_val pk).symm
  · change rawPrefixSeedWidth C (weightKeyInput pk) + 1 = (PrefixFits.on (pk := pk)).val
    rw [rawPrefixSeedWidth_eq correct pk hIns, prefix_on_val pk]
  · intro j
    change weightTapeAddress (rawPrefixWeightInput C (weightKeyInput pk)) j =
      (PrefixFits.tapePower (pk := pk) j).val
    rw [rawPrefixWeightInput_eq correct pk hIns, prefix_tapePower_val pk]
  · change rawInputShareWires C (instanceOfShape (weightKeyInput pk).1) (rawPrefixConstWidth C (weightKeyInput pk)) = _
    rw [rawPrefixInstance_eq pk, rawPrefixConstWidth_eq correct pk hIns]
    exact rawInputShareWires_eq h.levelInput.product h.tape (PrefixFits.base h.starts_constants.bound)
      (fun _ => rfl) (fun _ _ => rfl)
  · intro p
    have hWeight : rawPrefixWeightInput C (weightKeyInput pk) =
        (weightKeyInput pk, nativeTapeWidth pk, (PrefixFits.off (pk := pk)).val) :=
      (rawPrefixWeightInput_eq correct pk hIns).trans (by rw [prefix_off_val pk])
    cases p with
    | seed u a j b sign =>
      change rawSeedPointerWire C (rawPrefixWeightInput C (weightKeyInput pk)) (u, a, j, b) sign = _
      rw [hWeight]
      exact rawSeedPointerWire_eq pk PrefixFits.off PrefixFits.seed (fun _ _ => rfl) u a j b sign
    | gridWeight node i g b =>
      change (rawWeightAddress C (rawPrefixPointerInput C (weightKeyInput pk)) (node, i, g, b) true, true) = _
      rw [rawPrefixPointerInput, hWeight, rawPrefixPowerWidth_eq correct pk hIns,
        rawWeightAddress_eq correct pk hIns PrefixFits.off (nativeTapeWidth pk)]
      rfl
    | matchingWeight node i m b =>
      change (rawWeightAddress C (rawPrefixPointerInput C (weightKeyInput pk)) (node, i, m, b) false, true) = _
      rw [rawPrefixPointerInput, hWeight, rawPrefixPowerWidth_eq correct pk hIns,
        rawWeightAddress_eq correct pk hIns PrefixFits.off (nativeTapeWidth pk)]
      rfl

end Obfuscation.FE1.PublicWorkNetwork

end
