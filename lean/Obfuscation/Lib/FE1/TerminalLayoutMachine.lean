module

public import Obfuscation.Lib.FE1.TerminalLevelOffsets
public import Obfuscation.Lib.FE1.TerminalAddressMachine
import Obfuscation.Lib.FE1.TerminalPaddedLaw

/-!
Checks the layout computed in polynomial time from wired public addresses,
forest nodes, and fixed instance advice.
Outside Lean: cslib-frontier's `ComputableInPolyTime` composition, constant-list
mapping and Boolean branching laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Bilinear Turing.MultiTapeTM ComputableInPolyTime

/-- Fixed root counts, address modulus and ports, and round parameters. -/
abbrev TerminalLayoutForestAdvice := (ℕ × ℕ × ℕ) × ℕ × TerminalAddressWires × TerminalRoundTable
abbrev TerminalLayoutForestAdviceEncoding := encProd (encProd encUnary (encProd encUnary encUnary))
  (encProd encUnary (encProd TerminalAddressWiresEncoding TerminalRoundTableEncoding))

/-- Fixed selector sizes, layout counters, direct-case data and recipe round parameters. -/
abbrev TerminalLayoutHeaderAdvice := TerminalOffsetParameters × (ℕ × ℕ × ℕ) × (ℕ × Bool × ℕ) × List (ℕ × ℕ)
abbrev TerminalLayoutHeaderAdviceEncoding := encProd TerminalOffsetParametersEncoding
  (encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd (encProd encUnary (encProd encBool encUnary)) (encList (encProd encUnary encUnary))))

abbrev TerminalLayoutAdvice := TerminalLayoutForestAdvice × TerminalLayoutHeaderAdvice
abbrev TerminalLayoutAdviceEncoding := encProd TerminalLayoutForestAdviceEncoding TerminalLayoutHeaderAdviceEncoding

private abbrev TerminalLayoutHeaderInput := (Bool × ℕ) × TerminalLevelInput
private abbrev TerminalLayoutHeaderInputEncoding := encProd (encProd encBool encUnary) TerminalLevelInputEncoding

private theorem terminalLiveLevelHeader_withAdvice_polyTime (levels : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutHeaderInput => terminalLiveLevelHeader levels p.1.1 p.1.2 p.2)
      TerminalLayoutHeaderInputEncoding TerminalLevelHeaderEncoding := by
  let h := id' (encIn := TerminalLayoutHeaderInputEncoding)
  let level := h.snd'
  let left := (length_list TerminalKeyEncoding).comp (terminalLevelFirstKeys_polyTime.comp level)
  let right := (length_list TerminalKeyEncoding).comp ((terminalLevelSecondKeys_polyTime levels).comp level)
  let test := decide_eq' level.fst'.fst' (const 0)
  let direct := test.ite ((const 1 (encOut := encUnary)).prod h.fst'.snd')
    (const (0, 0) (encOut := encProd encUnary encUnary))
  let ordinary := left.prod right
  refine ((h.fst'.fst'.ite direct ordinary).prod ((terminalSelectorHeaders_polyTime levels).comp level)).of_enc_eq ?_
  intro p
  cases p.1.1 <;> simp only [terminalLiveLevelHeader, ite_true, ite_false, Bool.false_eq_true,
    decide_eq_true_eq]
  · rfl
  · by_cases ht : p.2.1.1 = 0 <;> simp [ht]

/-- The layout needs only the live compiled wirings. The full slot array may follow them. -/
def terminalLayoutMachine (levels : ℕ) (p : TerminalLayoutAdvice × List Bool) : TerminalLayoutInput :=
  let (head, config) := p.1
  let addr := terminalDecodeAddresses (head.2.1, p.2, head.2.2.1)
  let nodes := if config.2.2.1.2.1 then [] else terminalRawForest levels (head.1, head.2.2.2, addr)
  (config.1, config.2.1, (List.range levels).map fun t =>
    terminalLiveLevelHeader levels config.2.2.1.2.1 config.2.2.1.2.2
      ((t, config.2.2.1.1), (config.2.2.2, addr), nodes))

theorem terminalLayoutMachine_polyTime (levels : ℕ) :
    ComputableInPolyTime (terminalLayoutMachine levels)
      (encProd TerminalLayoutAdviceEncoding encBits) TerminalLayoutInputEncoding := by
  let h := id' (encIn := encProd TerminalLayoutAdviceEncoding encBits)
  let head := h.fst'.fst'
  let config := h.fst'.snd'
  let addr := terminalDecodeAddresses_polyTime.comp (head.snd'.fst'.prod (h.snd'.prod head.snd'.snd'.fst'))
  let forest := (terminalRawForest_polyTime levels).comp (head.fst'.prod (head.snd'.snd'.snd'.prod addr))
  let nodes := config.snd'.snd'.fst'.snd'.fst'.ite (const []) forest
  refine config.fst'.prod (config.snd'.fst'.prod ?_)
  apply mapConst (List.range levels)
  intro t _
  exact (terminalLiveLevelHeader_withAdvice_polyTime levels).comp
    (config.snd'.snd'.fst'.snd'.prod (((const t (encOut := encUnary)).prod config.snd'.snd'.fst'.fst').prod
      ((config.snd'.snd'.snd'.prod addr).prod nodes)))

section Native

variable {C : Configuration} {I : Instance}

/-- Only the schedule and fixed dimensions of the plan enter the advice. -/
def terminalLayoutAdvice (C : Configuration) (I : Instance) (hk : 0 < C.levels) : TerminalLayoutAdvice := by
  classical
  let M := C.matrixSide I
  let m := C.nativeLength I
  let schedule := constructionSchedule hk C.alpha_pos
  let a := C.pairing.elementLength .one (C.groupIndex I)
  let b := C.pairing.elementLength .two (C.groupIndex I)
  let roots := rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity
  exact (((roots, M, M ⌈/⌉ schedule.B M (firstRound hk)), m - 1, terminalRootWireTable C I,
      terminalRoundTable (M := M) (m := m) schedule a b (C.orderBits I)),
    (SelectorPayloadLength C.pairing (C.groupIndex I), SelectorPayWidth C.pairing (C.groupIndex I), C.scalarTapeWidth I),
    (C.encryptionPrefixWidth I, C.rootBlocks I, C.rootColumns I),
    (m, decide (Direct M hk C.alpha_pos), roots * M ^ 2), terminalRecipeRoundTable (M := M) schedule)

set_option maxHeartbeats 850000 in
/-- The layout machine on the ordinary wired input gives the native plan's instructions. -/
theorem terminalLayoutMachine_eq_native (hk : 0 < C.levels) (data : TerminalWiringData C I) :
    let plan := publicPlan C I (C.rows I data.1) hk
    terminalLayoutMachine C.levels (terminalLayoutAdvice C I hk, List.ofFn (terminalWiringSource data)) =
      terminalLayoutOf C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (C.rootBlocks I) (C.rootColumns I)
        plan.instructions := by
  classical
  intro plan
  let D := C.descentPlan I (C.rows I data.1) hk
  let F := C.pairing
  let κ := C.groupIndex I
  let a := F.elementLength .one κ
  let b := F.elementLength .two κ
  let ell := C.scalarTapeWidth I
  let M := C.matrixSide I
  let m := C.nativeLength I
  let roots := rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity
  have hAddr := terminalDecodeAddresses_eq data
  change terminalDecodeAddresses (m - 1, List.ofFn (terminalWiringSource data), terminalRootWireTable C I) =
    terminalAddressTable D.addresses at hAddr
  have hDirect : decide (Direct M hk C.alpha_pos) = D.direct := rfl
  have hForest : (if D.direct then [] else terminalRawForest C.levels
      ((roots, M, M ⌈/⌉ D.schedule.B M (firstRound hk)),
        terminalRoundTable (M := M) (m := m) D.schedule a b (C.orderBits I), terminalAddressTable D.addresses)) =
      D.forestShapes.map terminalRawNode := by
    unfold DescentPlan.forestShapes descentForestShape forestPublicShape
    by_cases h : D.direct
    · simp only [h, ite_true, List.map_nil]
    · simp only [h, Bool.false_eq_true, ite_false, List.map_map, Function.comp_def]
      exact terminalRawForest_eq D.schedule D.addresses a b _ D.roundsPos D.rowsPos D.admissible _
  unfold terminalLayoutMachine terminalLayoutAdvice
  dsimp only
  rw [hAddr]
  change ((SelectorPayloadLength F κ, SelectorPayWidth F κ, ell),
    (C.encryptionPrefixWidth I, C.rootBlocks I, C.rootColumns I), (List.range C.levels).map (fun t =>
      terminalLiveLevelHeader C.levels (decide (Direct M hk C.alpha_pos)) (roots * M ^ 2)
        ((t, m), (terminalRecipeRoundTable (M := M) D.schedule, terminalAddressTable D.addresses),
          if decide (Direct M hk C.alpha_pos) then [] else
            terminalRawForest C.levels ((roots, M, M ⌈/⌉ D.schedule.B M (firstRound hk)),
              terminalRoundTable (M := M) (m := m) D.schedule a b (C.orderBits I), terminalAddressTable D.addresses)))) = _
  rw [hDirect, hForest, range_eq_finRange, ← List.ofFn_eq_map]
  simp only [List.map_ofFn]
  exact terminalLiveLayout_eq D F κ ell (C.encryptionPrefixWidth I) (C.rootBlocks I) (C.rootColumns I) _ _

end Native

end Obfuscation.FE1

end
