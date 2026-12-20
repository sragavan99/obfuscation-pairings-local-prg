module

public import Obfuscation.Defs.FE1.OrderHonest

/-!
Provenance: new-here — `lem:order` and `lem:selector`.

At the active level the earlier instances are honest and every later one
is generated from the omissions of its predecessor. The active level's
public and functional keys are replaced together with its full ciphertext.
The positive-level phases first move through the nodes' row comparisons,
then through the individual payload identities. All these laws take the
public indices as advice and draw the level descriptions independently.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace OrderHonestState

variable {S : SetupPlan C I o} (H : OrderHonestState S)

def finishOrderLevel (t : Fin C.levels) (result : Option (S.plan.CompleteLevelWord t)) : BitLaw n :=
  match result with
  | none => PMF.pure fun _ => false
  | some word =>
    let complete := Function.update H.completeLevel t word
    (S.plan.simulateOrderSuffix S.groups (C.rows I S.wirings) S.sharing (t.val + 1) complete).map
      (S.packOrderView H.encryption.powerB)

def finishOrderSelection (t : Fin C.levels)
    (selection : PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t)))) : BitLaw n :=
  selection.bind fun powers =>
    let forms := S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t
    (quadOrderFromPowers forms (fun j => powers[j.val]?.getD 0)).bind (H.finishOrderLevel t)

/-- Walk the active node through its local laws, keeping prior nodes at uniform placement. -/
def selectorColumns (old t : Fin C.levels) (active : ℕ) (phase : SelectorOrderPhase) :
    PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t))) :=
  let nodes := S.plan.instructions.incoming t
  ((List.finRange nodes.length).mapM fun i =>
    let node := nodes.get i
    let data := H.selectorData old t node
    let powers := if i.val < active then selectorOrderPowers node (S.groups t) data .placed
      else if i.val = active then selectorOrderPowers node (S.groups t) data phase
      else PMF.pure (selectorPowersOnTape (S.groups t) data (H.selectorTape old t node))
    powers.map node.columnPowers).map List.flatten

/-- After all row replacements, reshare the first `shared` omissions in public order. -/
def resharedColumns (old t : Fin C.levels) (shared : ℕ) :
    PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t))) :=
  let nodes := S.plan.instructions.incoming t
  let ct := (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext
  ((List.finRange nodes.length).mapM fun i =>
    let node := nodes.get i
    let passed := ((nodes.take i.val).map SelectionInstructions.triples).sum
    let data := H.selectorData old t node
    let omitted := node.encodedOmissions (u := S.plan.firstWidth old) (S.groups old) ct
    (selectorResharedPowers node (S.groups old) (S.groups t) (shared - passed)
      data.correctPayloads omitted).map node.columnPowers).map List.flatten

end OrderHonestState

variable (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
  (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)

def orderQuadViewGiven (t : Fin C.levels) (phase : QuadOrderPhase) : BitLaw n :=
  orderWithHonestState f x hasRoot indices true fun _ H =>
    (quadOrderGivenGroup (H.quadData t) phase).bind (H.finishOrderLevel t)

def orderSelectorViewGiven (t : Fin C.levels) (active : ℕ) (phase : SelectorOrderPhase) : BitLaw n :=
  orderWithHonestState f x hasRoot indices true fun _ H =>
    match InstructionList.previousLevel t with
    | none => PMF.pure fun _ => false
    | some old => H.finishOrderSelection t (H.selectorColumns old t active phase)

def orderReshareViewGiven (t : Fin C.levels) (shared : ℕ) : BitLaw n :=
  orderWithHonestState f x hasRoot indices true fun _ H =>
    match InstructionList.previousLevel t with
    | none => PMF.pure fun _ => false
    | some old => H.finishOrderSelection t (H.resharedColumns old t shared)

/-- The ordered links, including the identities that join consecutive stages or levels. -/
def PublicPlan.OrderChain (P : PublicPlan C I) (width : ℕ) : Prop :=
  let quad := orderQuadViewGiven (n := width) f x hasRoot indices
  let select := orderSelectorViewGiven (n := width) f x hasRoot indices
  let reshare := orderReshareViewGiven (n := width) f x hasRoot indices
  let deepest : Fin C.levels := ⟨C.levels - 1, Nat.sub_lt hasRoot (by decide)⟩
  let exact := orderExactViewGiven (n := width) f x hasRoot indices
  dist (orderBoundedViewGiven f x hasRoot indices) exact ≤
    (P.orderFieldDrawCount : ℝ) / (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) ∧
  exact = quad deepest .honest ∧
  (∀ t, QuadOrderLinks C.pairing (C.groupIndex I) (P.firstWidth t) (P.secondWidth t) (P.columns t)
    (quad t)) ∧
  (∀ t old, InstructionList.previousLevel t = some old →
    let nodes := P.instructions.incoming t
    let omissions := (nodes.map SelectionInstructions.triples).sum
    quad t .uniformSecondRow = select t 0 .repaired ∧
    (∀ i : Fin nodes.length,
      SelectorOrderLinks C.pairing (C.groupIndex I) (nodes.get i) (select t i.val) ∧
      select t i.val .placed = select t (i.val + 1) .repaired) ∧
    select t nodes.length .repaired = reshare t 0 ∧
    (∀ i : Fin omissions, reshare t i.val = reshare t (i.val + 1)) ∧
    reshare t omissions = quad old .honest) ∧
  quad ⟨0, hasRoot⟩ .uniformSecondRow = orderTerminalViewGiven f x hasRoot indices

end Obfuscation.FE1

end
