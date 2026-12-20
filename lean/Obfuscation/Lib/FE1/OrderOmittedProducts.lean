module

public import Obfuscation.Lib.FE1.InstructionLevel
public import Obfuscation.Lib.FE1.OrderSelectorSums
import Obfuscation.Lib.FE1.DescentLayoutLaw
import Obfuscation.Lib.Bilinear.PartitionStructure

/-!
Checks a bounded sum of Boolean products for a native omitted-coordinate value.
Outside Lean: Lean's `List.filter_map`, `List.getElem_map`, and `Sigma.mk.inj_iff`,
and Mathlib's `Finset.sum_attach`, `Fintype.card_coe`, and finite product laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ}

/-- A sum of at most `terms` Boolean products, each with at most `degree` pointers. -/
def ProbeSum (candidates : List BitPointer) (terms degree : ℕ) (f : PointerRead → ℤ) : Prop :=
  ∃ (ι : Type) (inst : Fintype ι), letI := inst
    Fintype.card ι ≤ terms ∧
      ∃ p : ι → BitProduct,
        (∀ i q, q ∈ (p i).pointers → q ∈ candidates) ∧
        (∀ i, (p i).pointers.length ≤ degree) ∧
        ∀ read, f read = ∑ i, if (p i).value read then 1 else 0

namespace ProbeSum

variable {candidates : List BitPointer} {terms degree : ℕ} {f : PointerRead → ℤ}

theorem of_product (positive : 1 ≤ terms) (h : ProbeProduct candidates degree f) :
    ProbeSum candidates terms degree f := by
  obtain ⟨p, mem, len, value⟩ := h
  refine ⟨Fin 1, inferInstance, by simpa using positive, fun _ => p, fun _ => mem, fun _ => len, ?_⟩
  intro read
  simpa only [Fin.sum_univ_one] using value read

theorem of_finset {ι : Type} (indices : Finset ι) (f : ι → PointerRead → ℤ)
    (size : indices.card ≤ terms) (remainder : ∀ i ∈ indices, ProbeProduct candidates degree (f i)) :
    ProbeSum candidates terms degree (fun read => ∑ i ∈ indices, f i read) := by
  classical
  choose p hp hl he using fun (i : ↥indices) => remainder i.val i.property
  refine ⟨↥indices, inferInstance, by simpa using size, p, hp, hl, ?_⟩
  intro read
  change (∑ i ∈ indices, f i read) = _
  calc
    (∑ i ∈ indices, f i read) = ∑ i : ↥indices, f i.val read := by
      exact (Finset.sum_attach indices (fun i => f i read)).symm
    _ = _ := Finset.sum_congr rfl fun i _ => he i read

end ProbeSum

namespace ProbeState

private def withShape {round : Fin k} {w : ℕ} (S : ProbeState k M m round w)
    (shape : Shape M) (same : S.shape = shape) : ProbeState k M m round w where
  shape := shape
  width_pos := S.width_pos
  multiplier := by rw [← same]; exact S.multiplier
  table := by rw [← same]; exact S.table

private theorem withShape_eq {round : Fin k} {w : ℕ} (S : ProbeState k M m round w)
    (shape : Shape M) (same : S.shape = shape) : S.withShape shape same = S := by
  subst shape
  cases S
  rfl

end ProbeState

namespace DescentPlan

variable (D : DescentPlan k M m roots pBits)

private def probeLevel (literals : RootLiterals k M m roots) (t : ℕ) : List (ProbeNode D) :=
  (D.probeForest literals).filter fun node => decide (node.address.level = t)

private theorem probeLevel_eval (literals : RootLiterals k M m roots) (t : ℕ) (read : PointerRead) :
    (D.probeLevel literals t).map (fun node => node.eval read) =
      levelNodes (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t := by
  simp only [probeLevel, levelNodes, ← D.map_eval_probeForest literals read, List.filter_map,
    Function.comp_def, ForestNode.level, ProbeNode.eval]
  rfl

private theorem probeLevel_shape (literals : RootLiterals k M m roots) (t : ℕ) (hd : D.direct = false) :
    (D.probeLevel literals t).map ProbeNode.publicShape = descentLevelShapes D.forestShapes t := by
  simp only [probeLevel, descentLevelShapes, ← D.map_publicShape_probeForest literals hd,
    List.filter_map, Function.comp_def, ProbeNode.publicShape]
  rfl

-- This is the shape alignment from InstructionLevel.layout_probeState, also needed for
-- the private sum recipes excluded from that module's numericalSecond_product.
private theorem layout_probeState (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (seeds : List BitPointer) (hLiterals : ∀ i q a j, literals i q a j ∈ seeds)
    (t : ℕ) (i : Fin (D.levelLayout t).count) :
    let L := D.levelLayout t
    ∃ S : ProbeState k M m (L.round i) (L.width i),
      S.shape = L.shape i ∧ S.Products (seeds ++ D.weightPointers) ∧
      ∀ read, S.eval read = L.state
        (D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))) i := by
  let L := D.levelLayout t
  let nodes := D.probeLevel literals t
  have hShape := D.probeLevel_shape literals t hd
  have hLen : nodes.length = L.count := by
    exact (List.length_map _).symm.trans (congrArg List.length hShape)
  let j := Fin.cast hLen.symm i
  let node := nodes.get j
  have hNodeMem : node ∈ D.probeForest literals := (List.mem_filter.mp (List.get_mem nodes j)).1
  have hNodeShape : node.publicShape = (descentLevelShapes D.forestShapes t).get i := by
    have h := congrArg (fun ss : List (ForestNodeShape k M roots pBits) => ss[i.val]?) hShape
    have hi : i.val < (descentLevelShapes D.forestShapes t).length := i.isLt
    have hj : i.val < nodes.length := j.isLt
    simp only [List.getElem?_map] at h
    change Option.map ProbeNode.publicShape nodes[i.val]? =
      (descentLevelShapes D.forestShapes t)[i.val]? at h
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi, Option.map_some] at h
    exact Option.some.inj h
  have hRead (read : PointerRead) :
      descentLevelNode (D.numericalForest_shape_eq (weights := D.probeWeights read) (arrays := probeArrays literals read) hd) t i = node.eval read := by
    let f := fun node : ProbeNode D => node.eval read
    let actual := descentLevelNode (D.numericalForest_shape_eq (weights := D.probeWeights read) (arrays := probeArrays literals read) hd) t i
    have h := congrArg (fun ns : List (ForestNode D.schedule M m roots pBits) => ns[i.val]?)
      (D.probeLevel_eval literals t read)
    have hj : i.val < nodes.length := j.isLt
    have hi : i.val < (levelNodes (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t).length :=
      (Fin.cast (descentLevelLength (D.numericalForest_shape_eq (weights := D.probeWeights read) (arrays := probeArrays literals read) hd) t).symm i).isLt
    have hEq : some (f node) = some actual := by
      simp only [List.getElem?_map] at h
      change Option.map f nodes[i.val]? =
        (levelNodes (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t)[i.val]? at h
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi, Option.map_some] at h
      exact h
    exact (Option.some.inj hEq).symm
  have hRound : node.round = L.round i := congrArg (·.round) hNodeShape
  have hSameShape : node.state.shape = L.shape i := congrArg (·.shape) hNodeShape
  have hGood := D.probeForest_products literals hd seeds hLiterals node hNodeMem
  let S : ProbeState k M m (L.round i) (L.width i) :=
    Eq.rec (motive := fun r _ => ProbeState k M m r (D.schedule.B M r)) node.state hRound
  have hTransport {r r' : Fin k} (T : ProbeState k M m r (D.schedule.B M r)) (hr : r = r') :
      let V := Eq.rec (motive := fun s _ => ProbeState k M m s (D.schedule.B M s)) T hr
      V.shape = T.shape ∧
      (T.Products (seeds ++ D.weightPointers) → V.Products (seeds ++ D.weightPointers)) ∧
      ∀ read, RealisationLayout.packState (V.eval read) = RealisationLayout.packState (T.eval read) := by
    cases hr
    exact ⟨rfl, id, fun _ => rfl⟩
  have hS := hTransport node.state hRound
  refine ⟨S, hS.1.trans hSameShape, hS.2.1 hGood, fun read => ?_⟩
  let forest := D.numericalForest (D.probeWeights read) (probeArrays literals read)
  have hSame := D.numericalForest_shape_eq (weights := D.probeWeights read) (arrays := probeArrays literals read) hd
  have hState : D.statesAt t forest = descentLevelStates forest D.forestShapes hSame t := by
    unfold statesAt
    exact dite_eq_left hSame
  have hPack := (descentLevelState_pack hSame t i).trans
    (congrArg (fun n : ForestNode D.schedule M m roots pBits => RealisationLayout.packState n.state)
      (hRead read))
  have hPacked : RealisationLayout.packState (S.eval read) =
      RealisationLayout.packState (L.state (D.statesAt t forest) i) :=
    (hS.2.2 read).trans (hPack.symm.trans (congrArg (fun E => RealisationLayout.packState (L.state E i)) hState.symm))
  unfold RealisationLayout.packState at hPacked
  exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hPacked).2)).2

private theorem remainderProduct {round : Fin k} {w : ℕ}
    (S : ProbeState k M m round w) {candidates : List BitPointer} (hS : S.Products candidates)
    (ν : Step k) (hr : round = ν.round) (a : Addresses k M m)
    (g : Grid S.shape (a ν.round) w) (c : GridCell w) :
    ProbeProduct candidates (4 * (k + 1) ^ 2) (fun read =>
      remainder (RealisationLayout.alignRound (S.eval read) hr) a g c.1 c.2) := by
  let row := g.group.row c.1
  let factor (q : Remaining ν.next) := S.table ⟨q.val, hr.symm ▸ (ν.remaining q).property⟩ g.bucket c.2 (a q.val row.val)
  have hProd := ProbeProduct.prod Finset.univ factor (fun _ => round.val + 1)
    (fun q _ => hS.2 ⟨q.val, hr.symm ▸ (ν.remaining q).property⟩ g.bucket c.2 (a q.val row.val))
  apply ((hS.1 g.bucket row).mul hProd).mono
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  have hCount : Fintype.card (Remaining ν.next) ≤ k := by
    simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective
      (fun q : Remaining ν.next => q.val) Subtype.val_injective)
  have hRound : round.val + 1 ≤ k := round.isLt
  have hMu := Nat.mul_le_mul round.isLt.le hRound
  have hT := Nat.mul_le_mul hCount hRound
  nlinarith

private theorem layout_privateSum (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (seeds : List BitPointer) (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (t : ℕ)
    (i : Fin (D.levelLayout t).count) (ν : Step k) (hr : (D.levelLayout t).round i = ν.round)
    (g : Grid ((D.levelLayout t).shape i) (D.levelAddresses t i ν.round) ((D.levelLayout t).width i))
    (matching : ↥(partition ((D.levelLayout t).width i) (D.schedule.r M ν)).matchings) {terms : ℕ}
    (bound : D.schedule.r M ν ≤ terms) :
    ProbeSum (seeds ++ D.weightPointers) terms (4 * (k + 1) ^ 2) (fun read =>
      let L := D.levelLayout t
      let states := D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))
      privateSum (RealisationLayout.alignRound (L.state states i) hr) (D.levelAddresses t i) g matching.val) := by
  let L := D.levelLayout t
  obtain ⟨S, hShape, hProducts, hEval⟩ := D.layout_probeState literals hd seeds hLiterals t i
  let T := S.withShape (L.shape i) hShape
  have hT : T.Products (seeds ++ D.weightPointers) := by
    unfold T
    rw [ProbeState.withShape_eq]
    exact hProducts
  have he (read) : T.eval read = L.state
      (D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))) i :=
    calc
      T.eval read = S.eval read := congrArg (fun V : ProbeState k M m (L.round i) (L.width i) => V.eval read)
        (ProbeState.withShape_eq S (L.shape i) hShape)
      _ = _ := hEval read
  have lifted (read : PointerRead) :
      privateSum (RealisationLayout.alignRound (T.eval read) hr) (D.levelAddresses t i) g matching.val =
      privateSum (RealisationLayout.alignRound (L.state
        (D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))) i) hr)
        (D.levelAddresses t i) g matching.val := by
    have h := he read
    let run (A : State M m (L.round i) (L.width i)) (sh : A.shape = L.shape i) :=
      let fixed : State M m (L.round i) (L.width i) := ⟨L.shape i, A.width_pos,
        by rw [← sh]; exact A.multiplier, by rw [← sh]; exact A.table⟩
      privateSum (RealisationLayout.alignRound fixed hr) (D.levelAddresses t i) g matching.val
    have hh (X Y : State M m (L.round i) (L.width i)) (hXY : X = Y)
        (hx : X.shape = L.shape i) (hy : Y.shape = L.shape i) : run X hx = run Y hy := by
      subst Y
      rfl
    exact hh _ _ h rfl rfl
  have hLifted := funext lifted
  rw [← hLifted]
  unfold privateSum
  exact ProbeSum.of_finset matching.val
    (fun c read => remainder (RealisationLayout.alignRound (T.eval read) hr) (D.levelAddresses t i) g c.1 c.2)
    ((partition_matching_card_le (D.schedule.r_pos M ν) matching.property).trans bound)
    (fun c _ => remainderProduct T hT ν hr (D.levelAddresses t i) g c)

/-- Each private-sum slot in the native numerical second list is a sum of bounded Boolean products. -/
theorem numericalSecond_probeSum (literals : RootLiterals k M m roots) (seeds : List BitPointer)
    (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (t : ℕ) (j : Fin (D.rawSecondCount t)) (terms : ℕ)
    (positive : 1 ≤ terms) (size : ∀ ν : Step k, D.schedule.r M ν ≤ terms) :
    ProbeSum (seeds ++ D.weightPointers) terms (4 * (k + 1) ^ 2) (fun read =>
      D.numericalSecond (probeArrays literals read)
        (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t true j) := by
  by_cases hEasy : omissionKey (D.secondKey t j) = false
  · apply ProbeSum.of_product positive
    have val := D.numericalSecond_product literals seeds hLiterals t j hEasy
    by_cases hd : D.direct = true
    · simpa only [numericalSecond, dite_eq_left hd] using val
    · simpa only [numericalSecond, dite_eq_right hd, hEasy, Bool.not_false, Bool.or_true, Bool.true_or, ite_true] using val
  have hd : D.direct ≠ true := by
    intro h
    apply hEasy
    simp [secondKey, h, omissionKey]
  let L := D.levelLayout t
  let addresses := D.levelAddresses t
  have hWidth : D.rawSecondCount t = L.secondCount D.schedule addresses := ite_eq_right hd
  let index := Fin.cast hWidth j
  let recipe := (L.secondRecipes D.schedule addresses).get index
  let states := fun read => D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))
  have hv : (fun read => D.numericalSecond (probeArrays literals read)
      (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t true j) =
      fun read => recipe.2 (states read) := by
    funext read
    simp only [numericalSecond, dite_eq_right hd, Bool.true_or, ite_true]
    rfl
  have hKey : D.secondKey t j = recipe.1 := by
    simp only [secondKey, dite_eq_right hd]
    rfl
  have hRecipe : recipe ∈ L.secondRecipes D.schedule addresses := List.get_mem ..
  rw [hv]
  unfold RealisationLayout.secondRecipes at hRecipe
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hRecipe
  rcases List.mem_cons.mp hi with he | he
  · rw [hKey, he] at hEasy
    exact (hEasy rfl).elim
  · split at he
    next hr =>
      rw [List.mem_append] at he
      rcases he with hDir | hSum
      · obtain ⟨cell, _, he⟩ := List.mem_map.mp hDir
        rw [hKey, ← he] at hEasy
        exact (hEasy rfl).elim
      · obtain ⟨g, _, he⟩ := List.mem_flatMap.mp hSum
        obtain ⟨matching, hMem, he⟩ := List.mem_map.mp he
        rw [← he]
        exact D.layout_privateSum literals (Bool.eq_false_of_not_eq_true hd) seeds hLiterals t i
          (RealisationLayout.asStep (L.round i) hr) (RealisationLayout.asStep_round (L.round i) hr).symm
          g ⟨matching, (List.mem_toFinset.mpr hMem)⟩ (size _)
    next hr =>
      obtain ⟨item, _, he⟩ := List.mem_map.mp he
      rw [hKey, ← he] at hEasy
      exact (hEasy rfl).elim

end DescentPlan

end Obfuscation.FE1

end
