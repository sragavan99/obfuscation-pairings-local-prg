module

public import Obfuscation.Lib.FE1.PublicWorkLevel
public import Obfuscation.Lib.FE1.PublicWorkWeightPrinter
public import Obfuscation.Lib.FE1.PublicWorkPowerBPrinter
public import Obfuscation.Lib.FE1.PublicWorkInputShares
public import Obfuscation.Lib.FE1.PublicWorkTapeWidth
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Defs.FE1.PublicChoices

/-!
Checks the seed, constant, input-share, public matrix and early weight phases
of the encryption circuit, including preservation of the initial input ports.
Outside Lean: Lean's finite casts and list enumeration, and cslib-frontier's
polynomial-time list, product and natural arithmetic composition rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits SelectorNetwork Network Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

def nativeTapeWidth (pk : PublicKey C I) : ℕ :=
  pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)

structure PrefixFits (pk : PublicKey C I) : Prop where
  coins : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I
  tape : C.encryptionPrefixWidth I ≤ nativeTapeWidth pk
  root : 0 < C.levels

theorem prefixFits_of_correct {P : PublicPlan C I} (valid : C.Valid) (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) : PrefixFits pk where
  coins := C.seedFits I valid
  tape := by
    rw [nativeTapeWidth, hIns, InstructionList.tapeWidth, correct.1]
    exact Nat.le_add_right ..
  root := C.levels_pos valid

namespace PrefixFits

variable {pk : PublicKey C I} (h : PrefixFits pk)

abbrev inputs (pk : PublicKey C I) : ℕ := I.messageWidth + nativeTapeWidth pk
abbrev seedWidth (pk : PublicKey C I) : ℕ := batchWidth (inputs pk) (C.nativeLength I) (C.seedBlockCount I)
abbrev constWidth (pk : PublicKey C I) : ℕ := batchWidth (seedWidth pk) 1 2
abbrev shareWidth (pk : PublicKey C I) : ℕ := batchWidth (constWidth pk) 1 (C.extendedWidth I)
abbrev powerWidth (pk : PublicKey C I) : ℕ := batchWidth (shareWidth pk)
  (C.pairing.elementLength .two (C.groupIndex I)) (2 * ExpGarbling.wB (C.scalarTapeWidth I))
abbrev width (pk : PublicKey C I) : ℕ := weightsEnd I (weightLocations pk) (powerWidth pk)

def seeds : Network (inputs pk) (seedWidth pk) := seedBatch pk h.coins h.tape

def constants : Network (inputs pk) (constWidth pk) := constantBatch h.seeds

theorem starts_constants : (Network.start : Network (inputs pk) (inputs pk)).Preserves h.constants :=
  (Network.Preserves.batch _ _).trans (Network.Preserves.batch _ _)

def base {n : ℕ} (b : inputs pk ≤ n) : Fin (inputs pk) → Fin n := fun i => i.castLE b

theorem padFits (h : PrefixFits pk) : C.padBits I ≤ nativeTapeWidth pk :=
  (show C.padBits I ≤ C.encryptionPrefixWidth I by
    unfold Configuration.encryptionPrefixWidth
    omega).trans h.tape

def shares (Q : InputParity) : Network (inputs pk) (shareWidth pk) :=
  shareBatch Q h.tape (base h.starts_constants.bound) h.constants

theorem constants_shares (Q : InputParity) : h.constants.Preserves (h.shares Q) :=
  Network.Preserves.batch _ _

theorem starts_shares (Q : InputParity) : (Network.start : Network (inputs pk) (inputs pk)).Preserves (h.shares Q) :=
  h.starts_constants.trans (h.constants_shares Q)

def power (Q : InputParity) (R : ScalarFamily) : Network (inputs pk) (powerWidth pk) :=
  powerBBatch (h.shares Q) R (pk.quad ⟨0, h.root⟩).group h.padFits (base (h.starts_shares Q).bound)

theorem shares_power (Q : InputParity) (R : ScalarFamily) : (h.shares Q).Preserves (h.power Q R) :=
  Network.Preserves.batch _ _

def falsePower : Fin (powerWidth pk) :=
  (constWire (n := seedWidth pk) false).castLE ((le_batchWidth ..).trans (le_batchWidth ..))

def tapePower (j : ℕ) : Fin (powerWidth pk) :=
  absTapeWire (I := I) (tapeWidth := nativeTapeWidth pk)
    (base ((le_batchWidth ..).trans ((le_batchWidth ..).trans ((le_batchWidth ..).trans (le_batchWidth ..)))))
    (falsePower (pk := pk)) j

def network (Q : InputParity) (P : LevelPrograms) : Network (inputs pk) (width pk) :=
  weightNetwork P.selectors pk (weightLocations pk) (h.power Q P.reduce) tapePower

theorem power_network (Q : InputParity) (P : LevelPrograms) :
    (h.power Q P.reduce).Preserves (h.network Q P) :=
  weightNetwork_preserves ..

theorem constants_network (Q : InputParity) (P : LevelPrograms) : h.constants.Preserves (h.network Q P) :=
  (h.constants_shares Q).trans ((h.shares_power Q P.reduce).trans (h.power_network Q P))

def powerWires : List (Fin (width pk)) :=
  List.ofFn fun i => (powerBOutput C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (shareWidth pk) i).castLE
    (le_weightsEnd (weightLocations pk) _)

def off : Fin (width pk) := (falsePower (pk := pk)).castLE (le_weightsEnd (weightLocations pk) _)

def on : Fin (width pk) := (constWire (n := seedWidth pk) true).castLE
  ((le_batchWidth ..).trans ((le_batchWidth ..).trans (le_weightsEnd (weightLocations pk) _)))

def seed (loc : SeedLocation C I) (b : Fin (C.nativeLength I)) : Fin (width pk) :=
  (seedWire C I (tapeWidth := nativeTapeWidth pk) loc b).castLE
    ((le_batchWidth ..).trans ((le_batchWidth ..).trans ((le_batchWidth ..).trans (le_weightsEnd (weightLocations pk) _))))

def share (s : Fin (C.shares I)) (b : Fin (C.extendedWidth I)) : Fin (width pk) :=
  (inputShareWire h.tape (base h.starts_constants.bound) s b).castLE
    ((le_batchWidth ..).trans (le_weightsEnd (weightLocations pk) _))

def tapeWire (j : ℕ) : Fin (width pk) := (tapePower (pk := pk) j).castLE
  (le_weightsEnd (weightLocations pk) _)

def pointer : BitPointer → PointerWire (width pk)
  | .seed u a j b sign => seedPointerWire (off (pk := pk)) seed u a j b sign
  | .gridWeight node i g b => (weightPointerWire pk off node i g b true, true)
  | .matchingWeight node i m b => (weightPointerWire pk off node i m b false, true)

def levelInput : LevelInput C I (width pk) where
  tape := tapeWire
  product := ⟨off, on, pointer, h.share⟩
  first := []
  second := []

theorem registers_const (Q : InputParity) (P : LevelPrograms) (x : def_bits (inputs pk)) (b : Bool) :
    (h.network Q P).registers x ((constWire (n := seedWidth pk) b).castLE (h.constants_network Q P).bound) = b :=
  ((h.constants_network Q P).registers x _).trans (registers_constWire h.seeds x b)

theorem registers_tapePower (Q : InputParity) (R : ScalarFamily)
    (x : def_bits I.messageWidth) (r : def_bits (nativeTapeWidth pk)) (j : ℕ) :
    (h.power Q R).registers (bitsAppend x r) (tapePower (pk := pk) j) = (List.ofFn r)[j]?.getD false := by
  have keep := (h.starts_shares Q).trans (h.shares_power Q R)
  have keepConst := (h.constants_shares Q).trans (h.shares_power Q R)
  exact absTapeWire_registers (N := h.power Q R) (base keep.bound) _ x r
    (funext (keep.start_registers (bitsAppend x r)))
    ((keepConst.registers (bitsAppend x r) _).trans (registers_constWire h.seeds _ false)) j

theorem registers_tape (Q : InputParity) (P : LevelPrograms)
    (x : def_bits I.messageWidth) (r : def_bits (nativeTapeWidth pk)) (j : ℕ) :
    (h.network Q P).registers (bitsAppend x r) (tapeWire (pk := pk) j) = (List.ofFn r)[j]?.getD false :=
  ((h.power_network Q P).registers _ _).trans (h.registers_tapePower Q P.reduce x r j)

end PrefixFits

end Obfuscation.FE1.PublicWorkNetwork

end
