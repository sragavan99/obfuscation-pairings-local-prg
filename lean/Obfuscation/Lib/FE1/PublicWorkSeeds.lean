module

public import Obfuscation.Lib.FE1.PublicWorkBatch
public import Obfuscation.Lib.FE1.PairingCircuitSpecialization
public import Obfuscation.Defs.FE1.Encrypt
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.PublicWorkMachine
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: Mathlib's `finProdFinEquiv`, `Fin.sum_univ` and natural
arithmetic, cslib-frontier's bit-string indexing and polynomial-time
composition laws.
Checks the seed-sampler jobs, their physical tape addresses and their
additive gate charge.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits SPRG Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

abbrev SeedLocation (C : Configuration) (I : Instance) :=
  (Fin (C.shares I) × Fin (C.matrixTypes I)) × Fin (C.matrixSide I)

def seedOrdinal (C : Configuration) (I : Instance) :
    SeedLocation C I ≃ Fin (C.seedBlockCount I) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem seedOrdinal_val (p : SeedLocation C I) :
    (seedOrdinal C I p).val = (p.1.1.val * C.matrixTypes I + p.1.2.val) * C.matrixSide I + p.2.val := by
  have general {u a m : ℕ} (p : (Fin u × Fin a) × Fin m) :
      (finProdFinEquiv (finProdFinEquiv p.1, p.2)).val =
        (p.1.1.val * a + p.1.2.val) * m + p.2.val := by
    simp only [finProdFinEquiv_apply_val]
    ac_rfl
  exact general p

def seedField (pk : PublicKey C I) (share : Fin (C.shares I)) :
    def_bits (framedWidth (C.nativeGenerator I).publicCapacity) :=
  frame (C.nativeGenerator I).publicCapacity
    (unframe (bitsLeft (n := publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (pk.wirings share)))

def seedCircuit (pk : PublicKey C I) (share : Fin (C.shares I)) :
    def_circuit (C.nativeGenerator I).seedSampler.coins (C.nativeLength I) :=
  fixCircuitPrefix (seedField pk share) (C.nativeGenerator I).seedSampler.circuit

theorem eval_seedCircuit (pk : PublicKey C I) (share : Fin (C.shares I))
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (tape : def_bits (C.seedTapeWidth I)) :
    evalCircuit (seedCircuit pk share) (fun j => tape (Fin.castLE fit j)) =
      (C.nativeGenerator I).seedFromField fit
        (bitsLeft (n := publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (pk.wirings share))
        tape := by
  rw [seedCircuit, eval_fixCircuitPrefix]
  rfl

def seedOffset (C : Configuration) (I : Instance) (i : Fin (C.seedBlockCount I)) : ℕ :=
  C.padBits I + C.inputSplitWidth I + i.val * C.seedTapeWidth I

theorem seedOffset_fits (i : Fin (C.seedBlockCount I)) :
    seedOffset C I i + C.seedTapeWidth I ≤ C.encryptionPrefixWidth I := by
  have bound := Nat.mul_le_mul_right (C.seedTapeWidth I) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at bound
  unfold seedOffset Configuration.encryptionPrefixWidth
  omega

def tapeInput (n : ℕ) {tapeWidth : ℕ} (offset : Fin tapeWidth) : Fin (n + tapeWidth) :=
  Fin.natAdd n offset

theorem tapeWord_ofFn_apply {width tapeWidth offset : ℕ} (r : def_bits tapeWidth)
    (fit : offset + width ≤ tapeWidth) (j : Fin width) :
    tapeWord width offset (List.ofFn r) j = r ⟨offset + j.val, by omega⟩ := by
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_ofFn, dite_eq_left (by omega : offset + j.val < tapeWidth), Option.getD_some]

def seedJob (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth) (i : Fin (C.seedBlockCount I)) :
    Step (I.messageWidth + tapeWidth) (C.nativeLength I) :=
  { inputs := (C.nativeGenerator I).seedSampler.coins
    wires := fun j => tapeInput I.messageWidth ⟨seedOffset C I i + j.val, by
      have h := (seedOffset_fits (C := C) (I := I) i).trans prefixFits
      omega⟩
    circuit := seedCircuit pk ((seedOrdinal C I).symm i).1.1 }

theorem eval_seedJob (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth) (i : Fin (C.seedBlockCount I))
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth) :
    let p := (seedOrdinal C I).symm i
    let job := seedJob pk fit prefixFits i
    evalCircuit job.circuit (bitsAppend x r ∘ job.wires) =
      (C.nativeGenerator I).seedFromField fit
        (bitsLeft (n := publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (pk.wirings p.1.1))
        (tapeWord (C.seedTapeWidth I) (seedOffset C I i) (List.ofFn r)) := by
  dsimp only [seedJob]
  rw [← eval_seedCircuit pk _ fit]
  congr 1
  funext j
  simp only [Function.comp_apply, tapeInput, bitsAppend, Fin.append_right]
  rw [tapeWord_ofFn_apply r ((seedOffset_fits (C := C) (I := I) i).trans prefixFits)]
  rfl

theorem gateCost_seedCircuit (pk : PublicKey C I) (valid : C.Valid) (i : Fin (C.shares I)) :
    circuitGateCost (seedCircuit pk i) ≤ C.seedTapeWidth I + 2 := by
  have costs := ((C.nativeGenerator I).tapeFits_of_seedCosts
    (valid.1.2.2.1 _ (C.nativeLength_pos I)).2.2 valid.2.2.2).2.2
  rw [seedCircuit, circuitGateCost_fixCircuitPrefix]
  exact Nat.add_le_add_right ((circuitGateCost_le_circuitSize _).trans costs) _

theorem encryptionState_seeds (pk : PublicKey C I) (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {tapeWidth : ℕ} (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth)
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth)
    {E : EncryptionState C I} (hE : encryptionState pk x (List.ofFn r) = some E) (p : SeedLocation C I) :
    let job := seedJob pk fit prefixFits (seedOrdinal C I p)
    evalCircuit job.circuit (bitsAppend x r ∘ job.wires) = E.seeds p.1.1 p.1.2 p.2 := by
  unfold encryptionState at hE
  simp only [dite_eq_left fit] at hE
  cases hE
  dsimp only
  rw [eval_seedJob]
  simp only [Equiv.symm_apply_apply, seedOffset, seedOrdinal_val]
  rfl

end Obfuscation.FE1.PublicWorkNetwork

end
