module

public import Obfuscation.Statements.lem_formula_encoding
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.Nodup

/-!
Outside Lean: `Mathlib.Algebra.CharP.Two` (`CharTwo.add_self_eq_zero`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_add_distrib`),
`Mathlib.Algebra.BigOperators.Fin` (`Fin.sum_univ_castSucc`),
`Mathlib.Data.List.Nodup` (`List.Nodup.map_on`), and `Mathlib.Data.Matrix.Mul`
(`Matrix.mulVec` and `dotProduct`) support the inherited path-sum and
back-substitution proofs.
-/

@[expose] public section

namespace Obfuscation

open scoped BigOperators Matrix

private theorem formulaSolveAux_stable {n : ℕ} (H : FormulaSystem n) (a b : ℕ)
    (i : Fin (n + 1)) (ha : n + 1 ≤ i.val + a) (hb : n + 1 ≤ i.val + b) :
    formulaSolveAux H i a = formulaSolveAux H i b := by
  induction a generalizing b i with
  | zero => have := i.isLt; omega
  | succ a ih =>
    cases b with
    | zero => have := i.isLt; omega
    | succ b =>
      simp only [formulaSolveAux]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · have hval : i.val < j.val := hij
        simp only [hij, ite_true]
        rw [ih b j (by omega) (by omega)]
      · simp only [hij, ite_false]

private theorem formulaSolve_rec {n : ℕ} (H : FormulaSystem n) (i : Fin (n + 1)) :
    formulaSolve H i = formulaSystemRight H i +
      ∑ j : Fin (n + 1), if i < j then formulaSystemLeft H i j * formulaSolve H j else 0 := by
  change formulaSolveAux H i (n + 1) = _
  rw [formulaSolveAux]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · have hval : i.val < j.val := hij
    simp only [hij, ite_true]
    rw [formulaSolve, formulaSolveAux_stable H n (n + 1) j (by omega) (by omega)]
  · simp only [hij, ite_false]

private theorem formulaSolveAux_of_rec {n : ℕ} (H : FormulaSystem n) (r : FormulaVector n)
    (hrec : ∀ i, r i = formulaSystemRight H i +
      ∑ j : Fin (n + 1), if i < j then formulaSystemLeft H i j * r j else 0)
    (fuel : ℕ) (i : Fin (n + 1)) (h : n + 1 ≤ i.val + fuel) :
    formulaSolveAux H i fuel = r i := by
  induction fuel generalizing i with
  | zero => have := i.isLt; omega
  | succ fuel ih =>
    rw [formulaSolveAux, hrec i]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · have hval : i.val < j.val := hij
      simp only [hij, ite_true]
      rw [ih j (by omega)]
    · simp only [hij, ite_false]

private theorem upperUnitriangular_mulVec_apply {n : ℕ} (Λ : FormulaSquare n)
    (h : FormulaUpperUnitriangular Λ) (r : FormulaVector n) (i : Fin (n + 1)) :
    (Λ *ᵥ r) i = r i + ∑ j : Fin (n + 1), if i < j then Λ i j * r j else 0 := by
  change (∑ j : Fin (n + 1), Λ i j * r j) = _
  calc
    _ = ∑ j : Fin (n + 1), ((if i = j then r i else 0) + (if i < j then Λ i j * r j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne]
      · simp [h.1]
      · simp [h.2 hji, hji.ne.symm, hji.not_gt]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Back substitution gives the unique solution of the augmented unitriangular system. -/
theorem formulaSolve_unique {n : ℕ} (H : FormulaSystem n)
    (h : FormulaUpperUnitriangular (formulaSystemLeft H)) (r : FormulaVector n) :
    formulaSystemLeft H *ᵥ r = formulaSystemRight H ↔ r = formulaSolve H := by
  constructor
  · intro heq
    have hrec (i : Fin (n + 1)) := congrFun heq i
    simp only [upperUnitriangular_mulVec_apply _ h] at hrec
    have step (i : Fin (n + 1)) : r i = formulaSystemRight H i +
        ∑ j : Fin (n + 1), if i < j then formulaSystemLeft H i j * r j else 0 := by
      rw [← hrec i, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    funext i
    exact (formulaSolveAux_of_rec H r step (n + 1) i (by omega)).symm
  · rintro rfl
    funext i
    rw [upperUnitriangular_mulVec_apply _ h, formulaSolve_rec H i, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]

/-- The descriptors put one on the diagonal and zero below it, regardless of the input. -/
theorem formulaSystem_upperUnitriangular {N : ℕ} (φ : def_formula N) (n : ℕ)
    (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2) :
    FormulaUpperUnitriangular (formulaSystemLeft (def_formula_system φ n fits X)) := by
  constructor
  · intro i
    simp [formulaSystemLeft, def_formula_system, evalFormulaSystem, formulaSystemDesc,
      FormulaAtom.eval]
  · intro i j hij
    have hval : j.val < i.val := hij
    simp [formulaSystemLeft, def_formula_system, evalFormulaSystem, formulaSystemDesc,
      FormulaAtom.eval, hval.ne.symm, hval.not_gt]

private def OrderedFormulaGraph {N : ℕ} (G : FormulaGraph N) : Prop :=
  2 ≤ G.vertexCount ∧ ∀ e ∈ G.edges, e.source < e.target ∧ e.target < G.vertexCount

private theorem formula_size_bound {N : ℕ} (φ : def_formula N) :
    φ.size < 2 ^ (φ.depth + 1) := by
  induction φ with
  | leaf =>
    change 1 < 2 ^ (0 + 1)
    decide
  | and p q hp hq =>
    change p.size + q.size + 1 < 2 ^ (max p.depth q.depth + 1 + 1)
    rw [pow_succ]
    have hp' : 2 ^ (p.depth + 1) ≤ 2 ^ (max p.depth q.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hq' : 2 ^ (q.depth + 1) ≤ 2 ^ (max p.depth q.depth + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | not p hp =>
    change p.size + 1 < 2 ^ (p.depth + 1 + 1)
    rw [pow_succ]
    omega

private theorem formulaGraph_vertex_bound {N : ℕ} (φ : def_formula N) :
    φ.vertexCount ≤ 2 * φ.size := by
  induction φ with
  | leaf =>
    change 2 ≤ 2 * 1
    decide
  | and p q hp hq =>
    change p.vertexCount + q.vertexCount ≤ 2 * (p.size + q.size + 1)
    omega
  | not p hp =>
    change p.vertexCount + 2 ≤ 2 * (p.size + 1)
    omega

private theorem formulaGraph_ordered {N : ℕ} (φ : def_formula N) :
    OrderedFormulaGraph (def_formula_graph φ) := by
  induction φ with
  | leaf a => simp [OrderedFormulaGraph, def_formula_graph]
  | and p q hL hR =>
    let L := def_formula_graph p
    let R := def_formula_graph q
    let bridge : FormulaEdge N := ⟨L.sink, L.vertexCount, .constant 1⟩
    have hLsize : 2 ≤ L.vertexCount := hL.1
    have hRsize : 2 ≤ R.vertexCount := hR.1
    change OrderedFormulaGraph ⟨L.vertexCount + R.vertexCount,
      L.edges ++ bridge :: R.edges.map (FormulaEdge.offset L.vertexCount)⟩
    refine ⟨by change 2 ≤ L.vertexCount + R.vertexCount; omega, ?_⟩
    intro e he
    simp only [List.mem_append, List.mem_cons, List.mem_map] at he
    rcases he with he | rfl | ⟨a, ha, rfl⟩
    · obtain ⟨hlt, htarget⟩ := hL.2 e he
      change e.target < L.vertexCount at htarget
      exact ⟨hlt, by change e.target < L.vertexCount + R.vertexCount; omega⟩
    · change L.sink < L.vertexCount ∧ L.vertexCount < L.vertexCount + R.vertexCount
      unfold FormulaGraph.sink
      omega
    · obtain ⟨hlt, htarget⟩ := hR.2 a ha
      change a.target < R.vertexCount at htarget
      change L.vertexCount + a.source < L.vertexCount + a.target ∧
        L.vertexCount + a.target < L.vertexCount + R.vertexCount
      omega
  | not p hP =>
    let P := def_formula_graph p
    let enter : FormulaEdge N := ⟨0, 1, .constant 1⟩
    let leave : FormulaEdge N := ⟨P.vertexCount, P.vertexCount + 1, .constant 1⟩
    let direct : FormulaEdge N := ⟨0, P.vertexCount + 1, .constant 1⟩
    change OrderedFormulaGraph ⟨P.vertexCount + 2,
      enter :: (P.edges.map (FormulaEdge.offset 1) ++ [leave, direct])⟩
    refine ⟨by change 2 ≤ P.vertexCount + 2; omega, ?_⟩
    intro e he
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at he
    rcases he with rfl | ⟨a, ha, rfl⟩ | rfl | rfl
    · change 0 < 1 ∧ 1 < P.vertexCount + 2
      omega
    · obtain ⟨hlt, htarget⟩ := hP.2 a ha
      change a.target < P.vertexCount at htarget
      change 1 + a.source < 1 + a.target ∧ 1 + a.target < P.vertexCount + 2
      omega
    · change P.vertexCount < P.vertexCount + 1 ∧ P.vertexCount + 1 < P.vertexCount + 2
      omega
    · change 0 < P.vertexCount + 1 ∧ P.vertexCount + 1 < P.vertexCount + 2
      omega

private theorem endpoints_ordered {N : ℕ} {G : FormulaGraph N} (hG : OrderedFormulaGraph G)
    {a : ℕ × ℕ} (ha : a ∈ G.edges.map FormulaEdge.endpoints) :
    a.1 < a.2 ∧ a.2 < G.vertexCount := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact hG.2 e he

private theorem endpoints_offset_ordered {N : ℕ} {G : FormulaGraph N} (hG : OrderedFormulaGraph G)
    {k : ℕ} {a : ℕ × ℕ} (ha : a ∈ (G.edges.map (FormulaEdge.offset k)).map FormulaEdge.endpoints) :
    k ≤ a.1 ∧ a.1 < a.2 ∧ a.2 < k + G.vertexCount := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hlt, htarget⟩ := hG.2 e he
  change k ≤ k + e.source ∧ k + e.source < k + e.target ∧ k + e.target < k + G.vertexCount
  omega

private theorem endpoints_renumber_nodup {N : ℕ} {G : FormulaGraph N}
    (hG : OrderedFormulaGraph G) (hn : (G.edges.map FormulaEdge.endpoints).Nodup)
    (m : ℕ → ℕ) (hm : ∀ u < G.vertexCount, ∀ v < G.vertexCount, m u = m v → u = v) :
    ((G.edges.map fun e => (⟨m e.source, m e.target, e.label⟩ : FormulaEdge N)).map
      FormulaEdge.endpoints).Nodup := by
  let mapPair := fun a : ℕ × ℕ => (m a.1, m a.2)
  rw [List.map_map]
  change (G.edges.map (mapPair ∘ FormulaEdge.endpoints)).Nodup
  rw [← List.map_map]
  apply List.Nodup.map_on ?_ hn
  intro a ha b hb hab
  have hA := endpoints_ordered hG ha
  have hB := endpoints_ordered hG hb
  refine Prod.ext (hm a.1 (by omega) b.1 (by omega) (congrArg Prod.fst hab))
    (hm a.2 hA.2 b.2 hB.2 (congrArg Prod.snd hab))

private theorem endpoints_offset_nodup {N : ℕ} {G : FormulaGraph N}
    (hG : OrderedFormulaGraph G) (hn : (G.edges.map FormulaEdge.endpoints).Nodup) (k : ℕ) :
    ((G.edges.map (FormulaEdge.offset k)).map FormulaEdge.endpoints).Nodup :=
  endpoints_renumber_nodup hG hn (k + ·) (fun _ _ _ _ h => Nat.add_left_cancel h)

private theorem formulaGraph_noParallel {N : ℕ} (φ : def_formula N) :
    ((def_formula_graph φ).edges.map FormulaEdge.endpoints).Nodup := by
  induction φ with
  | leaf a => simp [def_formula_graph]
  | and p q hp hq =>
    let L := def_formula_graph p
    let R := def_formula_graph q
    let bridge : ℕ × ℕ := (L.sink, L.vertexCount)
    let left := L.edges.map FormulaEdge.endpoints
    let right := (R.edges.map (FormulaEdge.offset L.vertexCount)).map FormulaEdge.endpoints
    have hL := formulaGraph_ordered p
    have hR := formulaGraph_ordered q
    have hLsize : 2 ≤ L.vertexCount := hL.1
    simp only [def_formula_graph, List.map_append, List.map_cons]
    change (left ++ bridge :: right).Nodup
    rw [List.nodup_append, List.nodup_cons]
    refine ⟨hp, ⟨?_, endpoints_offset_nodup hR hq _⟩, ?_⟩
    · intro he
      have hc := (endpoints_offset_ordered hR he).1
      change L.vertexCount ≤ L.sink at hc
      unfold FormulaGraph.sink at hc
      omega
    · intro a ha b hb hab
      have ha' : a.2 < L.vertexCount := (endpoints_ordered hL ha).2
      rcases List.mem_cons.mp hb with rfl | hb
      · have he := congrArg Prod.snd hab
        change a.2 = L.vertexCount at he
        omega
      · have hb' := (endpoints_offset_ordered hR hb).1
        have he := congrArg Prod.fst hab
        change a.1 = b.1 at he
        have := (endpoints_ordered hL ha).1
        omega
  | not p hp =>
    let P := def_formula_graph p
    let enter : ℕ × ℕ := (0, 1)
    let leave : ℕ × ℕ := (P.vertexCount, P.vertexCount + 1)
    let direct : ℕ × ℕ := (0, P.vertexCount + 1)
    let inner := (P.edges.map (FormulaEdge.offset 1)).map FormulaEdge.endpoints
    have hP := formulaGraph_ordered p
    have hPsize : 2 ≤ P.vertexCount := hP.1
    simp only [def_formula_graph, List.map_append, List.map_cons, List.map_nil]
    change (enter :: (inner ++ [leave, direct])).Nodup
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, endpoints_offset_nodup hP hp _, ?_, ?_⟩
    · intro he
      rcases List.mem_append.mp he with he | he
      · have hf := (endpoints_offset_ordered hP he).1
        change 1 ≤ 0 at hf
        omega
      · simp [enter, leave, direct] at he
        omega
    · simp [leave, direct]
      omega
    · intro a ha b hb hab
      obtain ⟨haf, _, has⟩ := endpoints_offset_ordered hP ha
      change a.2 < 1 + P.vertexCount at has
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · have he := congrArg Prod.snd hab
        change a.2 = P.vertexCount + 1 at he
        omega
      · have he := congrArg Prod.fst hab
        change a.1 = 0 at he
        omega

private theorem orderedFormulaGraph_acyclic {N : ℕ} {G : FormulaGraph N}
    (hG : OrderedFormulaGraph G) : G.Acyclic := by
  intro i hc
  have forward {a b : ℕ} (h : Relation.TransGen G.HasEdge a b) : a < b := by
    induction h with
    | single h => exact (endpoints_ordered hG h).1
    | tail _ h ih => exact ih.trans (endpoints_ordered hG h).1
  exact (Nat.lt_irrefl i) (forward hc)

private def pathWeights {N : ℕ} (X : Fin N → ZMod 2)
    (paths : List (List (FormulaEdge N))) : ZMod 2 :=
  (paths.map fun path => (path.map fun e => e.label.eval X).prod).sum

private def outgoingWeight {N : ℕ} (X : Fin N → ZMod 2) (r : ℕ → ZMod 2)
    (edges : List (FormulaEdge N)) (i : ℕ) : ZMod 2 :=
  (edges.map fun e => if e.source = i then e.label.eval X * r e.target else 0).sum

private theorem outgoingWeight_congr {N : ℕ} (X : Fin N → ZMod 2) (r s : ℕ → ZMod 2)
    (edges : List (FormulaEdge N)) (i : ℕ)
    (h : ∀ e ∈ edges, e.source = i → r e.target = s e.target) :
    outgoingWeight X r edges i = outgoingWeight X s edges i := by
  unfold outgoingWeight
  congr 1
  apply List.map_congr_left
  intro e he
  by_cases hi : e.source = i
  · simp only [hi, ite_true, h e he hi]
  · simp only [hi, ite_false]

private theorem outgoingWeight_append {N : ℕ} (X : Fin N → ZMod 2) (r : ℕ → ZMod 2)
    (edges other : List (FormulaEdge N)) (i : ℕ) :
    outgoingWeight X r (edges ++ other) i = outgoingWeight X r edges i +
      outgoingWeight X r other i := by
  simp only [outgoingWeight, List.map_append, List.sum_append]

private theorem outgoingWeight_eq_zero {N : ℕ} (X : Fin N → ZMod 2) (r : ℕ → ZMod 2)
    (edges : List (FormulaEdge N)) (i : ℕ) (h : ∀ e ∈ edges, e.source ≠ i) :
    outgoingWeight X r edges i = 0 := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have hi := h e List.mem_cons_self
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simpa only [outgoingWeight, List.map_cons, List.sum_cons, hi, ite_false, zero_add] using ht

private theorem pathWeights_advance {N : ℕ} (X : Fin N → ZMod 2) (i : ℕ)
    (edges : List (FormulaEdge N)) (tails : ℕ → List (List (FormulaEdge N))) :
    pathWeights X ((edges.filter fun e => e.source == i).flatMap fun e =>
      (tails e.target).map (List.cons e)) =
    outgoingWeight X (fun j => pathWeights X (tails j)) edges i := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    by_cases hs : e.source = i
    · have hp : pathWeights X ((tails e.target).map (List.cons e)) =
          e.label.eval X * pathWeights X (tails e.target) := by
        unfold pathWeights
        rw [List.map_map]
        change ((tails e.target).map fun path => e.label.eval X *
          (path.map fun e => e.label.eval X).prod).sum = _
        rw [List.sum_map_mul_left]
      have hf : (e.source == i) = true := by simp [hs]
      simp only [List.filter_cons, hf, ite_true, List.flatMap_cons]
      unfold pathWeights at hp ih ⊢
      rw [List.map_append, List.sum_append, hp, ih]
      simp only [outgoingWeight, List.map_cons, List.sum_cons, hs, ite_true]
    · have hf : (e.source == i) = false := by simp [hs]
      simp only [List.filter_cons, hf, Bool.false_eq_true, ite_false, ih]
      simp only [outgoingWeight, List.map_cons, List.sum_cons, hs, ite_false, zero_add]

private def pathWeightFuel {N : ℕ} (G : FormulaGraph N) (X : Fin N → ZMod 2) (i fuel : ℕ) :
    ZMod 2 := pathWeights X (G.pathsFrom i fuel)

private theorem pathWeightFuel_sink {N : ℕ} (G : FormulaGraph N) (X : Fin N → ZMod 2)
    (fuel : ℕ) : pathWeightFuel G X G.sink fuel = 1 := by
  cases fuel <;> simp [pathWeightFuel, pathWeights, FormulaGraph.pathsFrom]

private theorem pathWeightFuel_succ {N : ℕ} (G : FormulaGraph N) (X : Fin N → ZMod 2)
    (i fuel : ℕ) (hi : i ≠ G.sink) :
    pathWeightFuel G X i (fuel + 1) =
      outgoingWeight X (fun j => pathWeightFuel G X j fuel) G.edges i := by
  simp only [pathWeightFuel, FormulaGraph.pathsFrom, hi, ite_false]
  exact pathWeights_advance X i G.edges (fun j => G.pathsFrom j fuel)

private theorem pathWeightFuel_stable {N : ℕ} {G : FormulaGraph N} (hG : OrderedFormulaGraph G)
    (X : Fin N → ZMod 2) (a b i : ℕ) (hi : i ≤ G.sink)
    (ha : G.sink ≤ i + a) (hb : G.sink ≤ i + b) :
    pathWeightFuel G X i a = pathWeightFuel G X i b := by
  induction a generalizing b i with
  | zero =>
    have ei : i = G.sink := by omega
    simp only [ei, pathWeightFuel_sink]
  | succ a ih =>
    cases b with
    | zero =>
      have ei : i = G.sink := by omega
      simp only [ei, pathWeightFuel_sink]
    | succ b =>
      by_cases ei : i = G.sink
      · simp only [ei, pathWeightFuel_sink]
      · rw [pathWeightFuel_succ G X i a ei, pathWeightFuel_succ G X i b ei]
        apply outgoingWeight_congr
        intro e he hs
        obtain ⟨hlt, htarget⟩ := hG.2 e he
        have ht : e.target ≤ G.sink := by unfold FormulaGraph.sink; omega
        exact ih b e.target ht (by omega) (by omega)

private def GraphPathEquations {N : ℕ} (G : FormulaGraph N) (X : Fin N → ZMod 2)
    (r : ℕ → ZMod 2) : Prop :=
  r G.sink = 1 ∧ ∀ i < G.sink, r i = outgoingWeight X r G.edges i

private theorem pathSum_satisfies {N : ℕ} {G : FormulaGraph N} (hG : OrderedFormulaGraph G)
    (X : Fin N → ZMod 2) : GraphPathEquations G X (G.pathSum X) := by
  refine ⟨pathWeightFuel_sink G X _, ?_⟩
  intro i hi
  have he : G.vertexCount = G.sink + 1 := by
    unfold FormulaGraph.sink
    have := hG.1
    omega
  calc
    G.pathSum X i = pathWeightFuel G X i (G.sink + 1) := by
      change pathWeightFuel G X i G.vertexCount = _
      rw [he]
    _ = outgoingWeight X (fun j => pathWeightFuel G X j G.sink) G.edges i :=
      pathWeightFuel_succ G X i _ hi.ne
    _ = outgoingWeight X (G.pathSum X) G.edges i := by
      apply outgoingWeight_congr
      intro e hedge hs
      have ht : e.target ≤ G.sink := by
        have := (hG.2 e hedge).2
        omega
      exact pathWeightFuel_stable hG X _ _ e.target ht (by omega) (by omega)

private theorem pathWeightFuel_eq_of_equations {N : ℕ} {G : FormulaGraph N}
    (hG : OrderedFormulaGraph G) (X : Fin N → ZMod 2) (r : ℕ → ZMod 2)
    (hr : GraphPathEquations G X r) (fuel i : ℕ) (hi : i ≤ G.sink) (h : G.sink ≤ i + fuel) :
    pathWeightFuel G X i fuel = r i := by
  induction fuel generalizing i with
  | zero =>
    have ei : i = G.sink := by omega
    simp only [ei, pathWeightFuel_sink, hr.1]
  | succ fuel ih =>
    by_cases ei : i = G.sink
    · simp only [ei, pathWeightFuel_sink, hr.1]
    · rw [pathWeightFuel_succ G X i fuel ei, hr.2 i (by omega)]
      apply outgoingWeight_congr
      intro e he hs
      obtain ⟨hlt, htarget⟩ := hG.2 e he
      have ht : e.target ≤ G.sink := by unfold FormulaGraph.sink; omega
      exact ih e.target ht (by omega)

private theorem pathSum_eq_of_equations {N : ℕ} {G : FormulaGraph N} (hG : OrderedFormulaGraph G)
    (X : Fin N → ZMod 2) (r : ℕ → ZMod 2) (hr : GraphPathEquations G X r)
    (i : ℕ) (hi : i ≤ G.sink) : G.pathSum X i = r i :=
  pathWeightFuel_eq_of_equations hG X r hr _ _ hi (by unfold FormulaGraph.sink; omega)

private theorem outgoingWeight_cons {N : ℕ} (X : Fin N → ZMod 2) (r : ℕ → ZMod 2)
    (e : FormulaEdge N) (edges : List (FormulaEdge N)) (i : ℕ) :
    outgoingWeight X r (e :: edges) i =
      (if e.source = i then e.label.eval X * r e.target else 0) +
        outgoingWeight X r edges i := rfl

private theorem outgoingWeight_renumber {N : ℕ} (X : Fin N → ZMod 2)
    (r s : ℕ → ZMod 2) (edges : List (FormulaEdge N)) (m : ℕ → ℕ) (i j : ℕ)
    (hsource : ∀ e ∈ edges, m e.source = j ↔ e.source = i)
    (htarget : ∀ e ∈ edges, e.source = i → s (m e.target) = r e.target) :
    outgoingWeight X s (edges.map fun e => ⟨m e.source, m e.target, e.label⟩) j =
      outgoingWeight X r edges i := by
  unfold outgoingWeight
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  change (if m e.source = j then e.label.eval X * s (m e.target) else 0) = _
  by_cases hi : e.source = i
  · simp only [(hsource e he).mpr hi, ite_true]
    simp only [hi, ite_true, htarget e he hi]
  · have hn : m e.source ≠ j := fun hj => hi ((hsource e he).mp hj)
    simp only [hn, hi, ite_false]

private theorem outgoingWeight_scale {N : ℕ} (X : Fin N → ZMod 2) (r : ℕ → ZMod 2)
    (edges : List (FormulaEdge N)) (i : ℕ) (a : ZMod 2) :
    outgoingWeight X (fun j => r j * a) edges i = outgoingWeight X r edges i * a := by
  unfold outgoingWeight
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases hi : e.source = i
  · simp [hi, mul_assoc]
  · simp [hi]

private theorem formulaGraph_and_pathSum {N : ℕ} (p q : def_formula N) (X : Fin N → ZMod 2) :
    (def_formula_graph (.and p q)).pathSum X 0 =
      (def_formula_graph p).pathSum X 0 * (def_formula_graph q).pathSum X 0 := by
  let L := def_formula_graph p
  let R := def_formula_graph q
  let G := def_formula_graph (.and p q)
  have hL : OrderedFormulaGraph L := formulaGraph_ordered p
  have hR : OrderedFormulaGraph R := formulaGraph_ordered q
  have hLsize := hL.1
  have hRsize := hR.1
  have leftEq := pathSum_satisfies hL X
  have rightEq := pathSum_satisfies hR X
  let candidate := fun i => if i < L.vertexCount then L.pathSum X i * R.pathSum X 0
    else R.pathSum X (i - L.vertexCount)
  have hLsink : L.sink + 1 = L.vertexCount := by unfold FormulaGraph.sink; omega
  have hRsink : R.sink + 1 = R.vertexCount := by unfold FormulaGraph.sink; omega
  have hGsink : G.sink = L.vertexCount + R.sink := by
    change L.vertexCount + R.vertexCount - 1 = _
    omega
  let bridge : FormulaEdge N := ⟨L.sink, L.vertexCount, .constant 1⟩
  have hRule : GraphPathEquations G X candidate := by
    constructor
    · have hRight : ¬ G.sink < L.vertexCount := by omega
      have hShift : G.sink - L.vertexCount = R.sink := by omega
      simp [candidate, hRight, hShift, rightEq.1]
    · intro i hi
      change candidate i = outgoingWeight X candidate
        (L.edges ++ bridge :: R.edges.map (FormulaEdge.offset L.vertexCount)) i
      rw [outgoingWeight_append, outgoingWeight_cons]
      by_cases hLeft : i < L.vertexCount
      · have hRightZero : outgoingWeight X candidate
            (R.edges.map (FormulaEdge.offset L.vertexCount)) i = 0 := by
          apply outgoingWeight_eq_zero
          intro e he
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
          change L.vertexCount + r.source ≠ i
          omega
        rw [hRightZero, add_zero]
        by_cases hs : i = L.sink
        · have hLeftZero : outgoingWeight X candidate L.edges i = 0 := by
            apply outgoingWeight_eq_zero
            intro e he
            obtain ⟨hlt, htarget⟩ := hL.2 e he
            omega
          rw [hLeftZero]
          simp [bridge, hs, candidate, leftEq.1, FormulaAtom.eval,
            show L.sink < L.vertexCount by omega]
        · have hInterior : i < L.sink := by omega
          have hNoBridge : bridge.source ≠ i := fun h => hs h.symm
          have hWeighted : outgoingWeight X candidate L.edges i =
              outgoingWeight X (fun j => L.pathSum X j * R.pathSum X 0) L.edges i := by
            apply outgoingWeight_congr
            intro e he _
            simp [candidate, (hL.2 e he).2]
          simp only [hNoBridge, ite_false, add_zero]
          rw [hWeighted, outgoingWeight_scale, ← leftEq.2 i hInterior]
          simp only [candidate, hLeft, ite_true]
      · have hNoBridge : bridge.source ≠ i := by change L.sink ≠ i; omega
        have hLeftZero : outgoingWeight X candidate L.edges i = 0 := by
          apply outgoingWeight_eq_zero
          intro e he
          obtain ⟨hlt, htarget⟩ := hL.2 e he
          omega
        have hRightInterior : i - L.vertexCount < R.sink := by omega
        have hTransport : outgoingWeight X candidate
            (R.edges.map (FormulaEdge.offset L.vertexCount)) i =
            outgoingWeight X (R.pathSum X) R.edges (i - L.vertexCount) := by
          apply outgoingWeight_renumber X (R.pathSum X) candidate R.edges
            (L.vertexCount + ·) (i - L.vertexCount) i
          · intro e _
            omega
          · intro e _ _
            have hIndex : L.vertexCount + e.target - L.vertexCount = e.target := by omega
            simp [candidate, hIndex]
        simp only [hLeftZero, hNoBridge, ite_false, zero_add, hTransport,
          ← rightEq.2 _ hRightInterior, candidate, hLeft]
  have hG := formulaGraph_ordered (.and p q)
  rw [pathSum_eq_of_equations hG X candidate hRule 0 (Nat.zero_le _)]
  change candidate 0 = L.pathSum X 0 * R.pathSum X 0
  simp [candidate, show 0 < L.vertexCount by omega]

private theorem formulaGraph_not_pathSum {N : ℕ} (p : def_formula N) (X : Fin N → ZMod 2) :
    (def_formula_graph (.not p)).pathSum X 0 = 1 + (def_formula_graph p).pathSum X 0 := by
  let P := def_formula_graph p
  let G := def_formula_graph (.not p)
  have hP : OrderedFormulaGraph P := formulaGraph_ordered p
  have hPsize := hP.1
  have oldEq := pathSum_satisfies hP X
  have hPsink : P.sink + 1 = P.vertexCount := by unfold FormulaGraph.sink; omega
  have hGsink : G.sink = P.vertexCount + 1 := by change P.vertexCount + 2 - 1 = _; omega
  let candidate := fun i => if i = 0 then 1 + P.pathSum X 0
    else if i = G.sink then 1 else P.pathSum X (i - 1)
  have sinkValue : candidate G.sink = 1 := by
    simp [candidate, show G.sink ≠ 0 by omega]
  have innerValue (j : ℕ) (hj : j < P.vertexCount) :
      candidate (1 + j) = P.pathSum X j := by
    have hn : 1 + j ≠ G.sink := by omega
    have hs : 1 + j - 1 = j := by omega
    simp [candidate, hn, hs]
  let enter : FormulaEdge N := ⟨0, 1, .constant 1⟩
  let leave : FormulaEdge N := ⟨P.vertexCount, G.sink, .constant 1⟩
  let direct : FormulaEdge N := ⟨0, G.sink, .constant 1⟩
  have hRule : GraphPathEquations G X candidate := by
    refine ⟨sinkValue, ?_⟩
    intro i hi
    change candidate i = outgoingWeight X candidate
      (enter :: (P.edges.map (FormulaEdge.offset 1) ++ [leave, direct])) i
    rw [outgoingWeight_cons, outgoingWeight_append]
    simp only [outgoingWeight_cons, show outgoingWeight X candidate [] i = 0 by rfl,
      add_zero, enter, leave, direct, FormulaAtom.eval, one_mul, sinkValue]
    by_cases hZero : i = 0
    · subst i
      have hEmpty : outgoingWeight X candidate (P.edges.map (FormulaEdge.offset 1)) 0 = 0 := by
        apply outgoingWeight_eq_zero
        intro e he
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp he
        change 1 + b.source ≠ 0
        omega
      have hAtOne : candidate 1 = P.pathSum X 0 := innerValue 0 (by omega)
      rw [hEmpty, hAtOne]
      simp [candidate, show P.vertexCount ≠ 0 by omega, add_comm]
    · by_cases hLast : i = P.vertexCount
      · subst i
        have hEmpty : outgoingWeight X candidate (P.edges.map (FormulaEdge.offset 1))
            P.vertexCount = 0 := by
          apply outgoingWeight_eq_zero
          intro e he
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
          obtain ⟨hlt, htarget⟩ := hP.2 b hb
          change 1 + b.source ≠ P.vertexCount
          omega
        have hAtLast : candidate P.vertexCount = 1 := by
          have h := innerValue P.sink (by omega)
          rw [Nat.add_comm, hPsink, oldEq.1] at h
          exact h
        simp [hEmpty, hAtLast, show 0 ≠ P.vertexCount by omega]
      · have hOldInterior : i - 1 < P.sink := by omega
        have hTransport : outgoingWeight X candidate (P.edges.map (FormulaEdge.offset 1)) i =
            outgoingWeight X (P.pathSum X) P.edges (i - 1) := by
          apply outgoingWeight_renumber X (P.pathSum X) candidate P.edges (1 + ·) (i - 1) i
          · intro e _
            omega
          · intro e he _
            exact innerValue e.target (hP.2 e he).2
        have hLeft : candidate i = P.pathSum X (i - 1) := by simp [candidate, hZero, hi.ne]
        have hNonzero : 0 ≠ i := fun h => hZero h.symm
        have hNotLast : P.vertexCount ≠ i := fun h => hLast h.symm
        simp only [hLeft, hNonzero, hNotLast, ite_false, hTransport, zero_add, add_zero,
          ← oldEq.2 _ hOldInterior]
  have hG := formulaGraph_ordered (.not p)
  rw [pathSum_eq_of_equations hG X candidate hRule 0 (Nat.zero_le _)]
  change candidate 0 = 1 + P.pathSum X 0
  simp [candidate]

private theorem formulaGraph_pathSum_source {N : ℕ} (φ : def_formula N) (X : Fin N → ZMod 2) :
    (def_formula_graph φ).pathSum X (def_formula_graph φ).source = φ.eval X := by
  induction φ with
  | leaf a =>
    simp [def_formula_graph, FormulaGraph.pathSum, FormulaGraph.pathsFrom, FormulaGraph.source,
      FormulaGraph.sink, def_formula.eval]
  | and p q hp hq =>
    change (def_formula_graph (.and p q)).pathSum X 0 = p.eval X * q.eval X
    rw [formulaGraph_and_pathSum]
    exact congrArg₂ (· * ·) hp hq
  | not p hp =>
    change (def_formula_graph (.not p)).pathSum X 0 = 1 + p.eval X
    rw [formulaGraph_not_pathSum]
    exact congrArg (1 + ·) hp

private def paddingVertex {N : ℕ} (G : FormulaGraph N) (w v : ℕ) : ℕ :=
  if v = G.sink then w - 1 else v

private theorem paddingVertex_lt {N : ℕ} {G : FormulaGraph N} {w v : ℕ}
    (fits : G.vertexCount ≤ w) (hv : v < G.vertexCount) : paddingVertex G w v < w := by
  unfold paddingVertex
  split <;> omega

private theorem paddingVertex_strictMono {N : ℕ} {G : FormulaGraph N} {w a b : ℕ}
    (fits : G.vertexCount ≤ w) (hab : a < b) (hb : b < G.vertexCount) :
    paddingVertex G w a < paddingVertex G w b := by
  have ha : a ≠ G.sink := by unfold FormulaGraph.sink; omega
  simp only [paddingVertex, ha, ite_false]
  unfold FormulaGraph.sink
  split <;> omega

private theorem formulaGraph_pad_ordered {N : ℕ} {G : FormulaGraph N} (hG : OrderedFormulaGraph G)
    (w : ℕ) (fits : G.vertexCount ≤ w) : OrderedFormulaGraph (G.pad w fits) := by
  have hCount := hG.1
  refine ⟨by change 2 ≤ w; omega, ?_⟩
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨hlt, htarget⟩ := hG.2 a ha
  change paddingVertex G w a.source < paddingVertex G w a.target ∧ paddingVertex G w a.target < w
  exact ⟨paddingVertex_strictMono fits hlt htarget, paddingVertex_lt fits htarget⟩

private theorem formulaGraph_pad_noParallel {N : ℕ} {G : FormulaGraph N}
    (hG : OrderedFormulaGraph G) (hn : (G.edges.map FormulaEdge.endpoints).Nodup)
    (w : ℕ) (fits : G.vertexCount ≤ w) :
    ((G.pad w fits).edges.map FormulaEdge.endpoints).Nodup := by
  apply endpoints_renumber_nodup hG hn (paddingVertex G w)
  intro a ha b hb heq
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim ((paddingVertex_strictMono fits hab hb).ne heq)
  · exact hab
  · exact False.elim ((paddingVertex_strictMono fits hab ha).ne heq.symm)

private theorem formulaGraph_pad_pathSum_source {N : ℕ} {G : FormulaGraph N}
    (hG : OrderedFormulaGraph G) (w : ℕ) (fits : G.vertexCount ≤ w) (X : Fin N → ZMod 2) :
    (G.pad w fits).pathSum X 0 = G.pathSum X 0 := by
  let padded := G.pad w fits
  have hOldEq := pathSum_satisfies hG X
  have hCount := hG.1
  have hOldSink : G.sink + 1 = G.vertexCount := by unfold FormulaGraph.sink; omega
  have hNewSink : padded.sink = w - 1 := rfl
  let candidate := fun i => if i < G.sink then G.pathSum X i
    else if i = padded.sink then 1 else 0
  have hRule : GraphPathEquations padded X candidate := by
    refine ⟨by simp [candidate, show ¬ padded.sink < G.sink by omega], ?_⟩
    intro i hi
    by_cases hOld : i < G.sink
    · have hTransport : outgoingWeight X candidate padded.edges i =
          outgoingWeight X (G.pathSum X) G.edges i := by
        apply outgoingWeight_renumber X (G.pathSum X) candidate G.edges (paddingVertex G w) i i
        · intro e he
          obtain ⟨hlt, htarget⟩ := hG.2 e he
          simp [paddingVertex, show e.source ≠ G.sink by omega]
        · intro e he _
          have hTarget := (hG.2 e he).2
          by_cases hSink : e.target = G.sink
          · simp [paddingVertex, candidate, hSink, hNewSink, hOldEq.1,
              show ¬ w - 1 < G.sink by omega]
          · simp [paddingVertex, candidate, hSink, show e.target < G.sink by omega]
      simp [candidate, hOld, hTransport, ← hOldEq.2 _ hOld]
    · have hEmpty : outgoingWeight X candidate padded.edges i = 0 := by
        apply outgoingWeight_eq_zero
        intro e he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        obtain ⟨hlt, htarget⟩ := hG.2 a ha
        have hSrc : a.source < G.sink := by omega
        change paddingVertex G w a.source ≠ i
        simp [paddingVertex, hSrc.ne, show a.source ≠ i by omega]
      simp [candidate, hOld, hi.ne, hEmpty]
  rw [pathSum_eq_of_equations (formulaGraph_pad_ordered hG w fits) X candidate hRule 0 (Nat.zero_le _)]
  simp [candidate, show 0 < G.sink by omega]

private def edgeWeight {N : ℕ} (X : Fin N → ZMod 2) (edges : List (FormulaEdge N)) (i j : ℕ) :
    ZMod 2 :=
  match edges.find? (fun e => e.source == i && e.target == j) with
  | some e => e.label.eval X
  | none => 0

private theorem edgeWeight_zero {N : ℕ} (X : Fin N → ZMod 2) (edges : List (FormulaEdge N))
    (i j : ℕ) (h : (i, j) ∉ edges.map FormulaEdge.endpoints) : edgeWeight X edges i j = 0 := by
  have hNone : edges.find? (fun e => e.source == i && e.target == j) = none := by
    apply List.find?_eq_none.mpr
    intro e he hMatch
    have hPair : e.endpoints = (i, j) := by simpa [FormulaEdge.endpoints] using hMatch
    exact h (List.mem_map.mpr ⟨e, he, hPair⟩)
  simp [edgeWeight, hNone]

private theorem sum_edgeWeight_eq_outgoing {N w : ℕ} (X : Fin N → ZMod 2)
    (edges : List (FormulaEdge N)) (i : ℕ) (r : ℕ → ZMod 2)
    (hTarget : ∀ e ∈ edges, e.target < w) (hn : (edges.map FormulaEdge.endpoints).Nodup) :
    (∑ j : Fin w, edgeWeight X edges i j.val * r j.val) = outgoingWeight X r edges i := by
  induction edges with
  | nil => simp [edgeWeight, outgoingWeight]
  | cons e es ih =>
    obtain ⟨hAbsent, hRest⟩ := List.nodup_cons.mp hn
    have ht := hTarget e List.mem_cons_self
    have hTail := ih (fun a ha => hTarget a (List.mem_cons_of_mem _ ha)) hRest
    rw [outgoingWeight_cons, ← hTail]
    by_cases hSource : e.source = i
    · let j0 : Fin w := ⟨e.target, ht⟩
      have hSplit (j : Fin w) : edgeWeight X (e :: es) i j.val * r j.val =
          (if j0 = j then e.label.eval X * r e.target else 0) + edgeWeight X es i j.val * r j.val := by
        by_cases hJ : j0 = j
        · subst j
          have hNone : edgeWeight X es i e.target = 0 := by
            apply edgeWeight_zero
            simpa only [FormulaEdge.endpoints, hSource] using hAbsent
          change edgeWeight X (e :: es) i e.target * r e.target =
            (if j0 = j0 then e.label.eval X * r e.target else 0) + edgeWeight X es i e.target * r e.target
          rw [hNone]
          simp [edgeWeight, hSource]
        · have hNe : e.target ≠ j.val := fun h => hJ (Fin.ext h)
          simp [edgeWeight, hSource, hNe, hJ]
      simp_rw [hSplit]
      simp [hSource, Finset.sum_add_distrib, Finset.sum_ite_eq]
    · simp only [hSource, ite_false, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      simp [edgeWeight, hSource]

private theorem formulaSystem_entryWeight {N : ℕ} (φ : def_formula N) (n : ℕ)
    (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    let padded := (def_formula_graph φ).pad (n + 2) fits
    let H := def_formula_system φ n fits X
    (if i.val < j.val then H i j else 0) = edgeWeight X padded.edges i.val j.val := by
  let padded := (def_formula_graph φ).pad (n + 2) fits
  by_cases hij : i.val < j.val
  · simp only [hij, ite_true, def_formula_system, evalFormulaSystem, formulaSystemDesc, hij.ne,
      ite_false, edgeWeight]
    change FormulaAtom.eval X (match padded.edges.find? (fun e => e.source == i.val && e.target == j.val) with
      | some e => e.label
      | none => .constant 0) = _
    cases padded.edges.find? (fun e => e.source == i.val && e.target == j.val) <;> rfl
  · simp only [hij, ite_false]
    symm
    apply edgeWeight_zero
    intro hEdge
    have hPadded := formulaGraph_pad_ordered (formulaGraph_ordered φ) (n + 2) fits
    exact hij (endpoints_ordered hPadded hEdge).1

private theorem formulaSolve_formulaSystem_pathSum {N : ℕ} (φ : def_formula N) (n : ℕ)
    (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2) (i : Fin (n + 1)) :
    formulaSolve (def_formula_system φ n fits X) i =
      ((def_formula_graph φ).pad (n + 2) fits).pathSum X i.val := by
  let padded := (def_formula_graph φ).pad (n + 2) fits
  let H := def_formula_system φ n fits X
  let v := padded.pathSum X
  let r : FormulaVector n := fun i => v i.val
  have hOrder : OrderedFormulaGraph padded :=
    formulaGraph_pad_ordered (formulaGraph_ordered φ) _ fits
  have hNoParallel : (padded.edges.map FormulaEdge.endpoints).Nodup :=
    formulaGraph_pad_noParallel (formulaGraph_ordered φ) (formulaGraph_noParallel φ) _ fits
  have hEq : GraphPathEquations padded X v := pathSum_satisfies hOrder X
  have hSink : padded.sink = n + 1 := rfl
  have hRec (i : Fin (n + 1)) : r i = formulaSystemRight H i +
      ∑ j : Fin (n + 1), if i < j then formulaSystemLeft H i j * r j else 0 := by
    have hLast : i.val < (Fin.last (n + 1)).val := i.isLt
    have hBound : i.val < padded.sink := by rw [hSink]; exact i.isLt
    change v i.val = _
    rw [hEq.2 i.val hBound, ← sum_edgeWeight_eq_outgoing (w := n + 2) X padded.edges i.val v
      (fun e he => (hOrder.2 e he).2) hNoParallel]
    rw [Fin.sum_univ_castSucc (fun j : Fin (n + 2) => edgeWeight X padded.edges i.val j.val * v j.val),
      add_comm (formulaSystemRight H i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      change edgeWeight X padded.edges i.val j.val * v j.val =
        if i < j then H i j.castSucc * v j.val else 0
      have hE : (if i.val < j.val then H i j.castSucc else 0) =
          edgeWeight X padded.edges i.val j.val := formulaSystem_entryWeight φ n fits X i j.castSucc
      rw [← hE]
      by_cases hij : i < j
      · have hval : i.val < j.val := hij
        simp only [hij, hval, ite_true]
      · have hval : ¬ i.val < j.val := hij
        simp only [hij, hval, ite_false, zero_mul]
    · have hE : (if i.val < (Fin.last (n + 1)).val then H i (Fin.last (n + 1)) else 0) =
          edgeWeight X padded.edges i.val (Fin.last (n + 1)).val :=
        formulaSystem_entryWeight φ n fits X i (Fin.last (n + 1))
      have hV : v (Fin.last (n + 1)).val = 1 := hEq.1
      simp only [hLast, ite_true] at hE
      rw [← hE, hV, mul_one]
      rfl
  exact formulaSolveAux_of_rec H r hRec (n + 1) i (by omega)

/-- Back substitution returns the formula value at the source coordinate. -/
theorem formulaSolve_formulaSystem_first {N : ℕ} (φ : def_formula N) (n : ℕ)
    (fits : φ.vertexCount ≤ n + 2) (X : Fin N → ZMod 2) :
    formulaSolve (def_formula_system φ n fits X) 0 = φ.eval X := by
  rw [formulaSolve_formulaSystem_pathSum]
  change ((def_formula_graph φ).pad (n + 2) fits).pathSum X 0 = φ.eval X
  exact (formulaGraph_pad_pathSum_source (formulaGraph_ordered φ) (n + 2) fits X).trans
    (formulaGraph_pathSum_source φ X)

/-- A size bound supplies a fitting pad of the exact order `2*S₀`. -/
theorem formulaPadding_fits {N : ℕ} (φ : def_formula N) (S₀ : ℕ) (size_le : φ.size ≤ S₀) :
    φ.vertexCount ≤ formulaPaddingIndex S₀ + 2 ∧ formulaPaddingIndex S₀ + 2 = 2 * S₀ := by
  have hcount := (formulaGraph_vertex_bound φ).trans (Nat.mul_le_mul_left 2 size_le)
  have hnonempty : 2 ≤ φ.vertexCount := (formulaGraph_ordered φ).1
  unfold formulaPaddingIndex
  omega

theorem lem_formula_encoding : Statements.lem_formula_encoding := by
  refine ⟨?_, ?_, ?_⟩
  · intro N φ S₀ size_le
    have hcount := formulaGraph_vertex_bound φ
    have horder := formulaGraph_ordered φ
    have hparallel := formulaGraph_noParallel φ
    obtain ⟨fits, hwidth⟩ := formulaPadding_fits φ S₀ size_le
    let padded := paddedFormulaGraph φ S₀ fits
    have paddedOrder : OrderedFormulaGraph padded := formulaGraph_pad_ordered horder _ fits
    have nonempty : padded.vertexCount ≠ 0 := by have := paddedOrder.1; omega
    refine ⟨horder.1, hcount, hcount.trans (Nat.mul_le_mul_left 2 size_le), horder.2,
      orderedFormulaGraph_acyclic horder, hparallel, formulaGraph_pathSum_source φ,
      fits, hwidth, paddedOrder.2, orderedFormulaGraph_acyclic paddedOrder,
      formulaGraph_pad_noParallel horder hparallel _ fits, ?_, ?_, ?_⟩
    · change padded.topologicalOrder.head? = some padded.source
      simp [FormulaGraph.topologicalOrder, FormulaGraph.source, List.head?_range, nonempty]
    · change padded.topologicalOrder.getLast? = some padded.sink
      simp [FormulaGraph.topologicalOrder, FormulaGraph.sink, List.getLast?_range, nonempty]
    · intro X
      have htri := formulaSystem_upperUnitriangular φ (formulaPaddingIndex S₀) fits X
      exact ⟨htri, formulaSolve_unique _ htri, formulaSolve_formulaSystem_pathSum φ _ fits X,
        formulaSolve_formulaSystem_first φ _ fits X⟩
  · intro N φ D depth_le
    have hsize := (formula_size_bound φ).trans_le
      (Nat.pow_le_pow_right (by decide) (show φ.depth + 1 ≤ D + 1 by omega))
    have hcount := formulaGraph_vertex_bound φ
    have hordered := formulaGraph_ordered φ
    have hvertices : φ.vertexCount < 2 ^ (D + 2) := by
      rw [show D + 2 = D + 1 + 1 by omega, pow_succ]
      omega
    have hnonempty : (def_formula_graph φ).vertexCount ≠ 0 := by
      have := hordered.1
      omega
    refine ⟨by omega, hordered.1, hcount, hvertices, hordered.2, orderedFormulaGraph_acyclic hordered,
      formulaGraph_noParallel φ, ?_, ?_, formulaGraph_pathSum_source φ⟩
    · simp [FormulaGraph.topologicalOrder, FormulaGraph.source, List.head?_range, hnonempty]
    · simp [FormulaGraph.topologicalOrder, FormulaGraph.sink, List.getLast?_range, hnonempty]
  · intro N φ n fits X
    have htri := formulaSystem_upperUnitriangular φ n fits X
    exact ⟨htri, formulaSolve_unique _ htri, formulaSolve_formulaSystem_pathSum φ n fits X,
      formulaSolve_formulaSystem_first φ n fits X⟩

end Obfuscation

end
