module

public import Obfuscation.Lib.FE1.PublicWorkPrefix
public import Obfuscation.Lib.FE1.PublicWorkLevelSelectors

/-!
Checks that the assembled prefix evaluates the public matrix words and provides
exact tape, seed, scalar weight, and input share registers to the root level.
Outside Lean: Lean's `List.map_ofFn`, finite casts and Boolean equality laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.PrefixFits

open Cslib SelectorNetwork Network

variable {C : Configuration} {I : Instance} {pk : PublicKey C I} (h : PrefixFits pk)
variable (Q : InputParity) (P : LevelPrograms)
variable (x : def_bits I.messageWidth) (r : def_bits (nativeTapeWidth pk))
variable {E : EncryptionState C I} (hE : encryptionState pk x (List.ofFn r) = some E)
include hE

theorem encryptionState_tape : E.tape = List.ofFn r := by
  by_cases fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I
  · simp only [encryptionState, dite_eq_left fit, Option.some.injEq] at hE
    exact congrArg _ hE.symm
  · simp only [encryptionState, dite_eq_right fit, reduceCtorEq] at hE

theorem encryptionState_publicKey : E.pk = pk := by
  by_cases fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I
  · simp only [encryptionState, dite_eq_left fit, Option.some.injEq] at hE
    exact congrArg _ hE.symm
  · simp only [encryptionState, dite_eq_right fit, reduceCtorEq] at hE

theorem registers_seed (loc : SeedLocation C I) (b : Fin (C.nativeLength I)) :
    (h.network Q P).registers (bitsAppend x r) (seed (pk := pk) loc b) = E.seeds loc.1.1 loc.1.2 loc.2 b := by
  have keep : h.seeds.Preserves (h.network Q P) :=
    (Network.Preserves.batch h.seeds _).trans (h.constants_network Q P)
  exact (keep.registers (bitsAppend x r) _).trans (registers_seedWire pk h.coins h.tape x r hE loc b)

theorem registers_share (s : Fin (C.shares I)) (b : Fin (C.extendedWidth I)) :
    (h.network Q P).registers (bitsAppend x r) (h.share s b) = decide (E.inputShares s b = 1) := by
  have keep := (h.shares_power Q P.reduce).trans (h.power_network Q P)
  exact (keep.registers (bitsAppend x r) _).trans
    (registers_inputShareWire Q pk h.coins h.tape _ h.constants x r hE
      (funext (h.starts_constants.start_registers (bitsAppend x r))) s b)

omit hE in
private theorem start_registers_comp {input n : ℕ} {N : Network input n}
    (kept : (Network.start : Network input input).Preserves N) (x : def_bits input) :
    N.registers x ∘ (fun i => i.castLE kept.bound) = x :=
  funext (kept.start_registers x)

set_option maxRecDepth 4096 in
theorem registers_powerWires (eval : P.Evaluates) :
    (powerWires (pk := pk)).map ((h.network Q P).registers (bitsAppend x r)) = List.ofFn E.powerB := by
  unfold powerWires
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply]
  rw [(h.power_network Q P).registers]
  let refs : Fin (inputs pk) → Fin (shareWidth pk) := base (h.starts_shares Q).bound
  have keep : (h.shares Q).registers (bitsAppend x r) ∘ refs = bitsAppend x r :=
    start_registers_comp (h.starts_shares Q) (bitsAppend x r)
  exact registers_powerBOutput P.reduce pk h.root h.coins h.padFits x r (h.shares Q) refs keep
    (eval_powerBReduction P.reduce eval.reduce (pk.quad ⟨0, h.root⟩).group) hE i

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem levelInput_reads (eval : P.Evaluates) (hpk : E.pk = pk)
    (positive : ∀ t, 0 < (E.pk.quad t).group.order) :
    h.levelInput.Reads ((h.network Q P).registers (bitsAppend x r)) E ⟨0, h.root⟩ := by
  have hTape := encryptionState_tape x r hE
  have hOff := h.registers_const Q P (bitsAppend x r) false
  have hOn := h.registers_const Q P (bitsAppend x r) true
  apply LevelInput.reads_root h.levelInput (h.network Q P) E _ (bitsAppend x r) rfl rfl rfl
  · intro j
    rw [hTape]
    exact h.registers_tape Q P x r j
  · refine ⟨hOff, hOn, ?_, h.registers_share Q P x r hE⟩
    have hWeight (node i j b : ℕ) (grid : Bool) :
        (h.network Q P).registers (bitsAppend x r) (weightPointerWire pk off node i j b grid) =
          E.weight node i j b grid := by
      subst pk
      exact weightPointerWire_read P.selectors eval.selectors E positive (h.power Q P.reduce) tapePower
        (bitsAppend x r) (fun j => (h.registers_tapePower Q P.reduce x r j).trans (by rw [hTape]))
        off hOff node i j b grid
    intro p
    cases p with
    | seed u a j b sign =>
      exact seedPointerWire_read _ E off seed hOff (h.registers_seed Q P x r hE) u a j b sign
    | gridWeight node i j b =>
      change ((h.network Q P).registers (bitsAppend x r) (weightPointerWire pk off node i j b true) == true) = _
      simpa only [beq_true, EncryptionState.readPointer] using hWeight node i j b true
    | matchingWeight node i j b =>
      change ((h.network Q P).registers (bitsAppend x r) (weightPointerWire pk off node i j b false) == true) = _
      simpa only [beq_true, EncryptionState.readPointer] using hWeight node i j b false

end Obfuscation.FE1.PublicWorkNetwork.PrefixFits

end
