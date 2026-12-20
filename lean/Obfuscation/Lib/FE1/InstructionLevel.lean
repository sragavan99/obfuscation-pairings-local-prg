module

public import Obfuscation.Lib.FE1.InstructionForest
import Obfuscation.Lib.FE1.DescentLayoutLaw

/-!
Checks that each easy recipe of def:instruction-list reads a bounded
product from the shape-aligned level states.
Outside Lean: Lean's List.filter_map, List.getElem_map, Sigma.mk.inj_iff, and
Mathlib's finite sum of a constant.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ}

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

private theorem numericalForest_shape (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (read : PointerRead) :
    forestPublicShape (D.numericalForest (D.probeWeights read) (probeArrays literals read)) = D.forestShapes := by
  rw [← D.map_eval_probeForest literals read, forestPublicShape, List.map_map,
    ← D.map_publicShape_probeForest literals hd]
  rfl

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
      descentLevelNode (D.numericalForest_shape literals hd read) t i = node.eval read := by
    let f := fun node : ProbeNode D => node.eval read
    let actual := descentLevelNode (D.numericalForest_shape literals hd read) t i
    have h := congrArg (fun ns : List (ForestNode D.schedule M m roots pBits) => ns[i.val]?)
      (D.probeLevel_eval literals t read)
    have hj : i.val < nodes.length := j.isLt
    have hi : i.val < (levelNodes (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t).length :=
      (Fin.cast (descentLevelLength (D.numericalForest_shape literals hd read) t).symm i).isLt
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
  have hSame := D.numericalForest_shape literals hd read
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

private def stateOnShape {round : Fin k} {w : ℕ} (S : State M m round w)
    (shape : Shape M) (hs : S.shape = shape) : State M m round w where
  shape := shape
  width_pos := S.width_pos
  multiplier := by rw [← hs]; exact S.multiplier
  table := by rw [← hs]; exact S.table

private theorem stateOnShape_observations {round : Fin k} {w : ℕ} {X Y : State M m round w}
    (eq : X = Y) (shape : Shape M) (hx : X.shape = shape) (hy : Y.shape = shape) :
    (∀ q b y a, (stateOnShape X shape hx).table q b y a = (stateOnShape Y shape hy).table q b y a) ∧
    (∀ b row, (stateOnShape X shape hx).multiplier b row = (stateOnShape Y shape hy).multiplier b row) ∧
    (∀ a c, (stateOnShape X shape hx).value a c = (stateOnShape Y shape hy).value a c) := by
  subst Y
  exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem layout_recipe_products (literals : RootLiterals k M m roots) (hd : D.direct = false)
    (seeds : List BitPointer) (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (t : ℕ)
    (i : Fin (D.levelLayout t).count) :
    let L := D.levelLayout t
    let C := fun read => L.state
      (D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))) i
    let bound := 4 * (k + 1) ^ 2
    (∀ q (b : (L.shape i).Bucket) y a, ProbeProduct (seeds ++ D.weightPointers) bound
      (fun read => (C read).table q b y a)) ∧
    (∀ (b : (L.shape i).Bucket) (row : (L.shape i).Row b.1), ProbeProduct (seeds ++ D.weightPointers) bound
      (fun read => (C read).multiplier b row)) ∧
    (∀ (cell : (L.shape i).Cell (L.width i)), ProbeProduct (seeds ++ D.weightPointers) bound
      (fun read => (C read).value (D.levelAddresses t i) cell)) := by
  let L := D.levelLayout t
  let C := fun read => L.state
    (D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))) i
  obtain ⟨S, hShape, hProducts, hEval⟩ := D.layout_probeState literals hd seeds hLiterals t i
  let T := S.withShape (L.shape i) hShape
  have hT : T.Products (seeds ++ D.weightPointers) := by
    unfold T
    rw [ProbeState.withShape_eq]
    exact hProducts
  have he (read) : T.eval read = C read := calc
    _ = S.eval read := congrArg (fun V => V.eval read) (ProbeState.withShape_eq _ _ _)
    _ = _ := hEval read
  have hRead (read) := stateOnShape_observations (he read).symm (L.shape i) rfl rfl
  have hTables : ∀ q (b : (L.shape i).Bucket) y a, ProbeProduct (seeds ++ D.weightPointers)
      ((L.round i).val + 1) (fun read => (C read).table q b y a) := by
    intro q b y a
    have h : (fun read => (C read).table q b y a) = T.table q b y a :=
      funext (fun read => (hRead read).1 q b y a)
    rw [h]
    exact hT.2 q b y a
  refine ⟨fun q b y a => (hTables q b y a).mono (by have := (L.round i).isLt; nlinarith), ?_, ?_⟩
  · intro b row
    have h : (fun read => (C read).multiplier b row) = T.multiplier b row :=
      funext (fun read => (hRead read).2.1 b row)
    rw [h]
    exact (hT.1 b row).mono (by
      have hRound := (L.round i).isLt
      have h := Nat.mul_le_mul hRound.le (show (L.round i).val + 1 ≤ k + 1 by omega)
      nlinarith)
  · intro cell
    have h : (fun read => (C read).value (D.levelAddresses t i) cell) =
        (fun read => (T.eval read).value (D.levelAddresses t i) cell) :=
      funext (fun read => (hRead read).2.2 (D.levelAddresses t i) cell)
    rw [h]
    exact T.products_value hT (D.levelAddresses t i) cell

theorem numericalFirst_product (literals : RootLiterals k M m roots) (seeds : List BitPointer)
    (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (t : ℕ) (j : Fin (D.rawFirstCount t)) :
    ProbeProduct (seeds ++ D.weightPointers) (4 * (k + 1) ^ 2) (fun read =>
      D.numericalFirst (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t j) := by
  by_cases hd : D.direct = true
  · simp only [numericalFirst, dite_eq_left hd]
    exact ProbeProduct.one
  · let L := D.levelLayout t
    have hWidth : D.rawFirstCount t = L.firstCount m := ite_eq_right hd
    let index := Fin.cast hWidth j
    let recipe := (L.firstRecipes m).get index
    let states := fun read => D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))
    have hFn : (fun read => D.numericalFirst
        (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t j) =
        fun read => recipe.2 (states read) := by
      funext read
      simp only [numericalFirst, dite_eq_right hd]
      rfl
    rw [hFn]
    have hRecipe : recipe ∈ L.firstRecipes m := List.get_mem ..
    unfold RealisationLayout.firstRecipes at hRecipe
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hRecipe
    rcases List.mem_cons.mp hi with he | he
    · rw [he]
      exact ProbeProduct.one
    · obtain ⟨h, _, he⟩ := List.mem_flatMap.mp he
      obtain ⟨b, _, he⟩ := List.mem_flatMap.mp he
      obtain ⟨y, _, he⟩ := List.mem_flatMap.mp he
      obtain ⟨a, _, he⟩ := List.mem_map.mp he
      rw [← he]
      exact (D.layout_recipe_products literals (Bool.eq_false_of_not_eq_true hd) seeds hLiterals t i).1
        ⟨L.round i, le_rfl⟩ ⟨h, b⟩ y a

theorem numericalSecond_product (literals : RootLiterals k M m roots) (seeds : List BitPointer)
    (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (t : ℕ) (j : Fin (D.rawSecondCount t))
    (hEasy : omissionKey (D.secondKey t j) = false) :
    ProbeProduct (seeds ++ D.weightPointers) (4 * (k + 1) ^ 2) (fun read =>
      D.numericalSecond (probeArrays literals read)
        (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t false j) := by
  by_cases hd : D.direct = true
  · by_cases hRoot : t = 0
    · let rootIndex : Fin (roots * (M * M)) := Fin.cast (by simp [rawSecondCount, hd, hRoot, pow_two]) j
      let rootCell := (finProdFinEquiv (m := roots) (n := M * M)).symm rootIndex
      let coord := (finProdFinEquiv (m := M) (n := M)).symm rootCell.2
      have hFn : (fun read => D.numericalSecond (probeArrays literals read)
          (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t false j) =
          fun read => arrayProduct (D.addresses rootCell.1)
            (probeArrays literals read rootCell.1) coord.1 coord.2 := by
        funext read
        simp only [numericalSecond, dite_eq_left hd, dite_eq_left hRoot]
        rfl
      rw [hFn]
      apply (ProbeProduct.prod Finset.univ _ (fun _ => 1) (fun q _ =>
        ProbeProduct.bit (List.mem_append_left _ (hLiterals rootCell.1 q
          (D.addresses rootCell.1 q coord.1) coord.2)))).mono
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
      nlinarith
    · simp only [numericalSecond, dite_eq_left hd, dite_eq_right hRoot]
      exact ProbeProduct.zero
  · let L := D.levelLayout t
    let addresses := D.levelAddresses t
    have hWidth : D.rawSecondCount t = L.secondCount D.schedule addresses := ite_eq_right hd
    let index := Fin.cast hWidth j
    let recipe := (L.secondRecipes D.schedule addresses).get index
    let states := fun read => D.statesAt t (D.numericalForest (D.probeWeights read) (probeArrays literals read))
    have hFn : (fun read => D.numericalSecond (probeArrays literals read)
        (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t false j) =
        fun read => recipe.2 (states read) := by
      funext read
      simp only [numericalSecond, dite_eq_right hd, Bool.false_or, hEasy, Bool.not_false, ite_true]
      rfl
    rw [hFn]
    have hKey : D.secondKey t j = recipe.1 := by
      simp only [secondKey, dite_eq_right hd]
      rfl
    have hRecipe : recipe ∈ L.secondRecipes D.schedule addresses := List.get_mem ..
    unfold RealisationLayout.secondRecipes at hRecipe
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hRecipe
    rcases List.mem_cons.mp hi with he | he
    · rw [he]
      exact ProbeProduct.one
    · split at he
      · rw [List.mem_append] at he
        rcases he with hDir | hSum
        · obtain ⟨cell, _, he⟩ := List.mem_map.mp hDir
          rw [← he]
          exact (D.layout_recipe_products literals (Bool.eq_false_of_not_eq_true hd) seeds hLiterals t i).2.2 cell
        · obtain ⟨g, _, he⟩ := List.mem_flatMap.mp hSum
          obtain ⟨c, _, he⟩ := List.mem_map.mp he
          rw [hKey, ← he] at hEasy
          simp [omissionKey, RealisationLayout.sumKey] at hEasy
      · obtain ⟨item, _, he⟩ := List.mem_map.mp he
        rw [← he]
        exact (D.layout_recipe_products literals (Bool.eq_false_of_not_eq_true hd) seeds hLiterals t i).2.1
          item.1 item.2


end DescentPlan

end Obfuscation.FE1

end
