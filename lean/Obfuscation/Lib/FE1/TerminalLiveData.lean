module

public import Obfuscation.Lib.FE1.TerminalShareAssembly
public import Obfuscation.Lib.FE1.TerminalPlanAddresses
import Obfuscation.Proofs.def_instruction_list

/-!
Checks the native instruction correctness, valid group descriptions, and fair tape
prefix for every supported live wiring and every array of slot bits.
Outside Lean: Mathlib's probability support equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- Only the wiring is supplied by the index sampler. The slots are arbitrary. -/
abbrev TerminalLiveData (C : Configuration) (I : Instance) :=
  { data : TerminalWiringData C I // C.TerminalWiringSupported I data.1 }

namespace SetupPlan

variable (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk)

abbrev terminalPlanOn (data : TerminalLiveData C I) : SetupPlan C I o :=
  seed.terminalPlanFor data.val.1 coin.1

theorem terminalLiveInstructionsCorrect (valid : C.Valid) (shape : C.ValidInstance I)
    (data : TerminalLiveData C I) : (seed.terminalPlanOn coin data).plan.InstructionsCorrect :=
  (def_instruction_list C I valid shape seed.hk data.val.1).1

theorem terminalTapeOnFits (data : TerminalLiveData C I) :
    (seed.terminalPlanOn coin data).terminalTapeCodec.width ≤ C.terminalPaddedWidth I seed.hk := by
  obtain ⟨indices, hIndex, hWiring⟩ := data.property
  have hChoice := C.planChoice_mem I seed.hk indices hIndex data.val.1 hWiring
  let actual := seed.terminalPlanOn coin data
  exact actual.terminalTapeCodec_width_le.trans (Nat.mul_le_mul_left _
    (actual.orderTerminalDraws_le_fieldOperationBound (C.securityCounts I seed.hk) hChoice))

abbrev terminalTapeOn (data : TerminalLiveData C I) : (seed.terminalPlanOn coin data).orderTerminalTape :=
  (seed.terminalPlanOn coin data).terminalTapeCodec.readPrefix (seed.terminalTapeOnFits coin data) coin.2.2.2

abbrev terminalPowersOn (x : def_bits I.messageWidth) (data : TerminalLiveData C I) :
    RootPowerView C I ((seed.terminalPlanOn coin data).groups (seed.terminalPlanOn coin data).rootLevel) :=
  (seed.terminalPlanOn coin data).terminalPowersOnCoins x data.val.2 coin.2.1 coin.2.2.1

theorem terminalPaddedView_eq_live {w : ℕ} (x : def_bits I.messageWidth) (data : TerminalLiveData C I) :
    seed.terminalPaddedView (n := w) x data.val.1 data.val.2 coin =
      (seed.terminalPlanOn coin data).orderTerminalOnTape (seed.terminalPowersOn coin x data)
        (seed.terminalTapeOn coin data) := by
  unfold terminalPaddedView
  rw [dite_eq_left (seed.terminalTapeOnFits coin data)]

end SetupPlan

theorem terminalPaddedCoin_groupSupport {hk : 0 < C.levels} (coin : TerminalPaddedCoin C I hk)
    (hCoin : coin ∈ (terminalPaddedCoinLaw C I hk).support) :
    ∀ t, coin.1 t ∈ (C.pairing.setup (C.groupIndex I)).support := by
  unfold terminalPaddedCoinLaw at hCoin
  obtain ⟨d, hd, hCoin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hCoin
  obtain ⟨_, _, hCoin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hCoin
  obtain ⟨_, _, hCoin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hCoin
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hCoin
  let _ : Finite (C.pairing.Desc (C.groupIndex I)) :=
    Finite.of_injective (C.pairing.encodeDesc (C.groupIndex I)) (C.pairing.format (C.groupIndex I)).encodeDesc_injective
  exact (PMF.mem_support_pi_iff _ _).mp hd

end Obfuscation.FE1

end
