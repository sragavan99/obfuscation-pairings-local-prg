module

public import Obfuscation.Lib.FE1.OrderRefreshTape
public import Obfuscation.Lib.FE1.OrderSelectorAuxiliary
public import Obfuscation.Lib.FE1.OrderSelectorCoinRead
import CslibFrontier.Probability.Product

/-!
Outside Lean: cslib-frontier's `PMF.pi_bind`, `PMF.pi_uniformOfFintype`,
`PMF.uniformOfFintype_map_equiv` and `PMF.uniformOfFintype_prod`, and
Mathlib's PMF map and bind equations.
Checks the independent selector blocks used to move between consecutive
selector and reshare phases in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

abbrev SelectorShiftDraws (t : Fin C.levels) :=
  (i : Fin (S.plan.instructions.levels t).selectors.length) →
    def_bits ((S.plan.instructions.levels t).selectors.get i).shiftWidth

abbrev SelectorMaskDraws (t : Fin C.levels) :=
  (i : Fin (S.plan.instructions.levels t).selectors.length) →
    Fin (3 * ((S.plan.instructions.levels t).selectors.get i).triples) →
      C.pairing.Scalar (C.groupIndex I) (S.groups t)

abbrev SelectorWeightDraws (t : Fin C.levels) :=
  (i : Fin (S.plan.instructions.levels t).selectors.length) →
    Fin (((S.plan.instructions.levels t).selectors.get i).weightCount C.pairing (C.groupIndex I)) →
      C.pairing.Scalar (C.groupIndex I) (S.nextDescription t)

private def splitSelectorLevel (t : Fin C.levels) :
    S.SelectorLevelDraws t ≃ S.SelectorShiftDraws t × S.SelectorMaskDraws t × S.SelectorWeightDraws t where
  toFun p := (fun j => (p j).1, fun j => (p j).2.1, fun j => (p j).2.2)
  invFun p j := (p.1 j, p.2.1 j, p.2.2 j)
  left_inv p := funext fun j => Prod.ext rfl (Prod.eta (p j).2)
  right_inv p := Prod.ext rfl (Prod.eta p.2)

theorem uniformSelectorLevel_split (t : Fin C.levels) :
    PMF.uniformOfFintype (S.SelectorLevelDraws t) =
      (PMF.uniformOfFintype (S.SelectorShiftDraws t)).bind fun shifts =>
      (PMF.uniformOfFintype (S.SelectorMaskDraws t)).bind fun masks =>
      (PMF.uniformOfFintype (S.SelectorWeightDraws t)).map fun weights j =>
        (shifts j, masks j, weights j) := by
  rw [← PMF.uniformOfFintype_map_equiv (S.splitSelectorLevel t).symm, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  apply congrArg (PMF.uniformOfFintype (S.SelectorShiftDraws t)).bind
  funext shifts
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_bind, PMF.map_comp]
  rfl

theorem nextDescription_eq (old next : Fin C.levels)
    (hprev : InstructionList.previousLevel next = some old) :
    S.nextDescription old = S.groups next := by
  have step := InstructionList.previousLevel_succ hprev
  unfold SetupPlan.nextDescription
  have fits : old.val + 1 < C.levels := step.symm ▸ next.isLt
  rw [dite_eq_left fits]
  exact congrArg S.groups (Fin.ext step)

private theorem packSelectorTape_cast {F : def_pairing} {κ : ℕ} {old next next' : F.Desc κ}
    {node : SelectionInstructions} (h : next = next') (width : ℕ)
    (draws : SelectorTapeDraws F κ old next node) :
    packSelectorTape width draws =
      packSelectorTape width (show SelectorTapeDraws F κ old next' node from
        (draws.1, draws.2.1, h ▸ draws.2.2)) := by
  subst next'
  rfl

theorem selectorTapeOnDraws (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (fieldFit : ∀ t, C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I)
    (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws)
    (old next : Fin C.levels) (hprev : InstructionList.previousLevel next = some old)
    (i : Fin (S.plan.instructions.levels old).selectors.length) :
    let node := (S.plan.instructions.levels old).selectors.get i
    let h := S.nextDescription_eq old next hprev
    let localDraws : SelectorTapeDraws C.pairing (C.groupIndex I) (S.groups old) (S.groups next) node :=
      ((selectors old i).1, (selectors old i).2.1, h ▸ (selectors old i).2.2)
    (S.honestStateOnDraws x fit setup leading rows selectors).selectorTape old next node =
      node.selectorCoinsOfPacked localDraws := by
  intro node h localDraws
  unfold OrderHonestState.selectorTape
  rw [S.honestStateOnDraws_selectorWords x fit hPlan setup leading rows selectors old i]
  have packedBefore : packSelectorTape (C.scalarTapeWidth I) (selectors old i) =
      packSelectorTape (C.scalarTapeWidth I) localDraws :=
    packSelectorTape_cast h _ (selectors old i)
  rw [packedBefore]
  exact node.selectorCoinsOfPacked_eq localDraws (fieldFit old) (fieldFit next)

end SetupPlan

theorem bind_mapM_finRange {m : ℕ} {A E : Fin m → Type} {B : Type}
    [∀ i, Finite (A i)] [∀ i, Finite (E i)]
    (p : ∀ i, PMF (A i)) (run : (i : Fin m) → A i → PMF (E i))
    (read : (i : Fin m) → E i → B) :
    (PMF.pi p).bind (fun a => (List.finRange m).mapM (fun i => (run i (a i)).map (read i))) =
      (List.finRange m).mapM (fun i => ((p i).bind (run i)).map (read i)) := by
  simp only [mapM_finRange_independent, ← PMF.map_bind, PMF.pi_bind]

theorem bind_mapM_finRange₂ {m : ℕ} {A B E : Fin m → Type} {R : Type}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)] [∀ i, Finite (E i)]
    (p : ∀ i, PMF (A i)) (q : ∀ i, PMF (B i))
    (run : (i : Fin m) → A i → B i → PMF (E i)) (read : (i : Fin m) → E i → R) :
    (PMF.pi p).bind (fun a => (PMF.pi q).bind (fun b =>
      (List.finRange m).mapM (fun i => (run i (a i) (b i)).map (read i)))) =
      (List.finRange m).mapM (fun i => ((p i).bind (fun a => (q i).bind (run i a))).map (read i)) := by
  simp only [bind_mapM_finRange]
  exact bind_mapM_finRange p (fun i a => (q i).bind (run i a)) read

end Obfuscation.FE1

end

