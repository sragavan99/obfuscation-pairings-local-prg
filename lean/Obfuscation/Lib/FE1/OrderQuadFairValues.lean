module

public import Obfuscation.Lib.FE1.OrderQuadFairState
public import Obfuscation.Lib.FE1.SelectorHonestIncoming

/-!
Checks that the typed quadratic rows and earlier selector advice read only
their own group description and the specified native fair words.
Outside Lean: none.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- The level's native row words interpreted in its given description. -/
def orderRowsOnRaw (j : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) (tape : List Bool) :
    QuadEncTape (C.pairing.Scalar (C.groupIndex I) d) :=
  let read (r : ℕ) (i : Fin 2) := modPDraw (tapeWord (C.scalarTapeWidth I)
    ((S.plan.instructions.levels j).rowStart + (2 * r + i.val) * C.scalarTapeWidth I) tape)
  ⟨read 0, read 1, read 2⟩

/-- The dependence of a master key on the single receiving description is explicit. -/
abbrev orderMasterAt (j : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) (tail : List Bool) :=
  ({S with groups := fun _ => d} : SetupPlan C I o).quadMaster j tail

/-- All selector advice at an incoming source position uses that source's description. -/
def orderHonestAdviceAt (old : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) (tail tape : List Bool)
    (node : SelectionInstructions) : SelectorHonestAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node :=
  let row := S.orderRowsOnRaw old d tape
  let pk := (S.orderMasterAt old d tail).publicKey
  ⟨d, node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) tape, fun pair =>
    if h : node.position pair.1 pair.2 < S.plan.secondWidth old then
      quadOmittedBase pk row ⟨node.position pair.1 pair.2, h⟩ else ⟨0, fun _ => 0⟩, row.r₁⟩

/-- The native complete level word with its two operands left as variables. -/
def orderCompleteAt (j : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) (tail tape : List Bool)
    (left : Fin (S.plan.firstWidth j) → C.pairing.Scalar (C.groupIndex I) d)
    (right : Fin (S.plan.secondWidth j) → C.pairing.Scalar (C.groupIndex I) d) : S.plan.CompleteLevelWord j :=
  let quad := def_quad_scheme C.pairing (C.groupIndex I) (S.plan.firstWidth j) (S.plan.secondWidth j)
  let master := S.orderMasterAt j d tail
  let forms := S.plan.orderForms (C.rows I S.wirings) S.sharing d j
  quadEncodeView master.publicKey (quad.key master ∘ forms)
    (quad.encryptOnTape master.publicKey left right (S.orderRowsOnRaw j d tape))

theorem orderCompleteAt_cast (j : Fin C.levels) {d e : C.pairing.Desc (C.groupIndex I)} (same : d = e)
    (tail tape : List Bool) (left : Fin (S.plan.firstWidth j) → C.pairing.Scalar (C.groupIndex I) d)
    (right : Fin (S.plan.secondWidth j) → C.pairing.Scalar (C.groupIndex I) d) :
    S.orderCompleteAt j d tail tape left right = S.orderCompleteAt j e tail tape
      (fun i => cast (congrArg (C.pairing.Scalar (C.groupIndex I)) same) (left i))
      (fun i => cast (congrArg (C.pairing.Scalar (C.groupIndex I)) same) (right i)) := by
  cases same
  rfl

end SetupPlan

namespace OrderHonestState

variable {S : SetupPlan C I o} (H : OrderHonestState S)

theorem fieldRows_onRaw (j : Fin C.levels) :
    H.fieldRows j = S.orderRowsOnRaw j (S.groups j) H.encryption.tape := by
  have hStart : (H.encryption.pk.instructions.levels j).rowStart = (S.plan.instructions.levels j).rowStart :=
    congrArg (fun pk : PublicKey C I => (pk.instructions.levels j).rowStart) H.publicKey_eq
  have hDraw (r : ℕ) (i : Fin 2) :
      (((H.encryption.pk.quad j).group.draw (tapeWord (C.scalarTapeWidth I)
        ((H.encryption.pk.instructions.levels j).rowStart + (2 * r + i.val) * C.scalarTapeWidth I)
        H.encryption.tape)).val : C.pairing.Scalar (C.groupIndex I) (S.groups j)) =
      modPDraw (tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels j).rowStart +
        (2 * r + i.val) * C.scalarTapeWidth I) H.encryption.tape) := by
    rw [hStart, H.encodedGroup_eq j]
    exact (EncodedGroup.scalarEquiv_valCast _).trans (EncodedGroup.ofDescription_draw _)
  dsimp only [fieldRows, EncryptionState.rows, quadDrawRows, SetupPlan.orderRowsOnRaw]
  exact (QuadEncTape.mk.injEq ..).mpr ⟨funext (hDraw 0), funext (hDraw 1), funext (hDraw 2)⟩

theorem selectorHonestAdvice_onRaw (old t : Fin C.levels) (node : SelectionInstructions) :
    H.selectorHonestAdvice old t node =
      S.orderHonestAdviceAt old (S.groups old) H.setupTail H.encryption.tape node := by
  unfold selectorHonestAdvice selectorData SetupPlan.orderHonestAdviceAt
  dsimp only
  rw [H.fieldRows_onRaw old]
  rfl

theorem completeLevel_onRaw (j : Fin C.levels) :
    H.completeLevel j = S.orderCompleteAt j (S.groups j) H.setupTail H.encryption.tape
      (H.quadData j).z₁ (H.quadData j).z₂ := by
  unfold completeLevel SetupPlan.orderCompleteAt
  dsimp only
  rw [H.fieldRows_onRaw j]
  rfl

end OrderHonestState

end Obfuscation.FE1
