module

public import Obfuscation.Lib.FE1.TerminalAddressMachine
public import Obfuscation.Lib.FE1.TerminalLevelKeys
import Obfuscation.Lib.Bilinear.ForestStateLaw

/-!
Outside Lean: cslib-frontier's polynomial-time product, constant,
and conditional composition; Lean's list map composition.
Checks the live terminal forest and its level inputs directly from the
compiled wiring, with schedule parameters fixed before the wiring arrives.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalLiveForestAdvice := (ℕ × TerminalAddressWires) ×
  ((ℕ × ℕ × ℕ) × TerminalRoundTable) × Bool
abbrev TerminalLiveForestAdviceEncoding := encProd (encProd encUnary TerminalAddressWiresEncoding)
  (encProd (encProd (encProd encUnary (encProd encUnary encUnary)) TerminalRoundTableEncoding) encBool)

abbrev TerminalLiveLevelAdvice := TerminalLiveForestAdvice × List (ℕ × ℕ)
abbrev TerminalLiveLevelAdviceEncoding := encProd TerminalLiveForestAdviceEncoding
  (encList (encProd encUnary encUnary))

abbrev TerminalLiveForestInput := TerminalLiveForestAdvice × List Bool
abbrev TerminalLiveForestInputEncoding := encProd TerminalLiveForestAdviceEncoding Turing.MultiTapeTM.encBits

abbrev TerminalLiveLevelInput := TerminalLiveLevelAdvice × List Bool
abbrev TerminalLiveLevelInputEncoding := encProd TerminalLiveLevelAdviceEncoding Turing.MultiTapeTM.encBits

def terminalLiveAddresses (p : TerminalLiveForestInput) : TerminalAddressTable :=
  terminalDecodeAddresses (p.1.1.1, p.2, p.1.1.2)

theorem terminalLiveAddresses_polyTime :
    ComputableInPolyTime terminalLiveAddresses TerminalLiveForestInputEncoding TerminalAddressTableEncoding := by
  let p := ComputableInPolyTime.id' (encIn := TerminalLiveForestInputEncoding)
  exact terminalDecodeAddresses_polyTime.comp (p.fst'.fst'.fst'.prod (p.snd'.prod p.fst'.fst'.snd'))

def terminalLiveForest (k : ℕ) (p : TerminalLiveForestInput) : List TerminalRawNode :=
  if p.1.2.2 then [] else
    terminalRawForest k (p.1.2.1.1, p.1.2.1.2, terminalLiveAddresses p)

theorem terminalLiveForest_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLiveForest k) TerminalLiveForestInputEncoding
      (encList TerminalRawNodeEncoding) := by
  let p := ComputableInPolyTime.id' (encIn := TerminalLiveForestInputEncoding)
  let args := p.fst'.snd'.fst'
  exact p.fst'.snd'.snd'.ite' (ComputableInPolyTime.const [])
    ((terminalRawForest_polyTime k).comp (args.fst'.prod (args.snd'.prod terminalLiveAddresses_polyTime)))

def terminalLiveLevelInput (k t : ℕ) (p : TerminalLiveLevelInput) : TerminalLevelInput :=
  let raw : TerminalLiveForestInput := (p.1.1, p.2)
  ((t, p.1.1.1.1 + 1), (p.1.2, terminalLiveAddresses raw), terminalLiveForest k raw)

theorem terminalLiveLevelInput_polyTime (k t : ℕ) :
    ComputableInPolyTime (terminalLiveLevelInput k t) TerminalLiveLevelInputEncoding TerminalLevelInputEncoding := by
  let p := ComputableInPolyTime.id' (encIn := TerminalLiveLevelInputEncoding)
  let raw := p.fst'.fst'.prod p.snd'
  let m := ComputableInPolyTime.unary_add' p.fst'.fst'.fst'.fst' (ComputableInPolyTime.const 1)
  exact ((ComputableInPolyTime.const t).prod m).prod
    ((p.fst'.snd'.prod (terminalLiveAddresses_polyTime.comp raw)).prod ((terminalLiveForest_polyTime k).comp raw))

variable {C : Configuration} {I : Instance}

/-- The forest advice depends only on public dimensions and the construction schedule. -/
def terminalLiveForestAdvice (C : Configuration) (I : Instance) (hk : 0 < C.levels) : TerminalLiveForestAdvice :=
  letI := Classical.propDecidable
  let s := constructionSchedule hk C.alpha_pos
  let M := C.matrixSide I
  let ell₁ := C.pairing.elementLength .one (C.groupIndex I)
  let ell₂ := C.pairing.elementLength .two (C.groupIndex I)
  let roots := Fintype.card (TerminalRoot C I)
  ((C.nativeLength I - 1, terminalRootWireTable C I),
    ((roots, M, M ⌈/⌉ s.B M (firstRound hk)),
      terminalRoundTable (M := M) (m := C.nativeLength I) s ell₁ ell₂ (C.orderBits I)),
    decide (Bilinear.Direct M hk C.alpha_pos))

def terminalLiveLevelAdvice (C : Configuration) (I : Instance) (hk : 0 < C.levels) : TerminalLiveLevelAdvice :=
  (terminalLiveForestAdvice C I hk, terminalRecipeRoundTable (M := C.matrixSide I)
    (constructionSchedule hk C.alpha_pos))

theorem terminalLiveAddresses_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) :
    terminalLiveAddresses (terminalLiveForestAdvice C I hk, List.ofFn (terminalWiringSource data)) =
      terminalAddressTable (C.descentPlan I (C.rows I data.1) hk).addresses :=
  terminalDecodeAddresses_eq data

set_option maxHeartbeats 800000 in
theorem terminalLiveForest_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) :
    terminalLiveForest C.levels (terminalLiveForestAdvice C I hk, List.ofFn (terminalWiringSource data)) =
      (C.descentPlan I (C.rows I data.1) hk).forestShapes.map terminalRawNode := by
  let D := C.descentPlan I (C.rows I data.1) hk
  let ell₁ := C.pairing.elementLength .one (C.groupIndex I)
  let ell₂ := C.pairing.elementLength .two (C.groupIndex I)
  let roots := rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I) C.generator.arity
  let M := C.matrixSide I
  let X : Fin roots → Arrays C.levels M (C.nativeLength I) := fun _ _ _ _ => 0
  let W : D.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
  have hAdvice : (terminalLiveForestAdvice C I hk).2.2 = D.direct := rfl
  unfold terminalLiveForest DescentPlan.forestShapes
  change (if (terminalLiveForestAdvice C I hk).2.2 then [] else
      terminalRawForest C.levels ((terminalLiveForestAdvice C I hk).2.1.1,
        (terminalLiveForestAdvice C I hk).2.1.2,
        terminalLiveAddresses (terminalLiveForestAdvice C I hk, List.ofFn (terminalWiringSource data)))) =
    (if D.direct then [] else descentForestShape D.schedule D.addresses D.rule (C.orderBits I)
      D.roundsPos D.rowsPos D.admissible).map terminalRawNode
  rw [hAdvice, terminalLiveAddresses_eq]
  by_cases hd : D.direct = true
  · simp only [hd, ite_true, List.map_nil]
  · simp only [hd, Bool.false_eq_true, ite_false]
    have hDims : (terminalLiveForestAdvice C I hk).2.1.1 =
        (roots, M, M ⌈/⌉ D.schedule.B M (firstRound hk)) := by
      simp only [terminalLiveForestAdvice, TerminalRoot, Fintype.card_fin, roots, M]
      rfl
    rw [hDims]
    have hs : forestPublicShape (D.numericalForest W X) = descentForestShape D.schedule D.addresses D.rule
        (C.orderBits I) D.roundsPos D.rowsPos D.admissible :=
      descentForest_shape_eq D.addresses D.rule W D.roundsPos D.rowsPos D.admissible X
    rw [← hs, forestPublicShape, List.map_map]
    exact terminalRawForest_eq D.schedule D.addresses ell₁ ell₂ W hk D.rowsPos D.admissible X

theorem terminalLiveLevelInput_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) (t : ℕ) :
    let D := C.descentPlan I (C.rows I data.1) hk
    terminalLiveLevelInput C.levels t (terminalLiveLevelAdvice C I hk, List.ofFn (terminalWiringSource data)) =
      terminalLevelInput D.schedule D.addresses D.forestShapes t := by
  simp only [terminalLiveLevelInput, terminalLiveLevelAdvice]
  rw [terminalLiveAddresses_eq, terminalLiveForest_eq]
  simp only [terminalLevelInput, terminalLiveForestAdvice, Nat.sub_add_cancel (C.nativeLength_pos I)]
  rfl

end Obfuscation.FE1

end
