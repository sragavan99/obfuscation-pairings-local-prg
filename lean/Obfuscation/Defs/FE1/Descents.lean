module

public import Obfuscation.Defs.FE1.SelectorForest
public import Obfuscation.Defs.FE1.PatternForms

/-!
Provenance: new-here — `lem:pattern-forms`, `def:fe-scheme`, `def:instruction-list` and `cor:descents`.

The forest uses the generalized descent builder with the selector
invocation rule. Direct root coefficients follow the ordinal matrix of
`ConstructionInputs`. Recursive coefficients use the same signed expansions
with the selector's public forest shape. All base
list coordinates are named before any seeds, weights or masks are drawn.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

structure DescentPlan (k M m roots pBits : ℕ) where
  schedule : Schedule k
  roundsPos : 0 < k
  rowsPos : 0 < M
  admissible : schedule.Admissible
  addresses : Fin roots → Addresses k M m
  rule : ForestRule k M
  direct : Bool

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

def forSchedule (α : ℝ) (hk : 0 < k) (hM : 0 < M) (hα : 0 < α)
    (hA : (constructionSchedule hk hα).Admissible) (ell₁ ell₂ : ℕ)
    (addresses : Fin roots → Addresses k M m) : DescentPlan k M m roots pBits := by
  classical
  exact ⟨constructionSchedule hk hα, hk, hM, hA, addresses,
    selectorInvocationRule (constructionSchedule hk hα) M ell₁ ell₂,
    decide (Bilinear.Direct M hk hα)⟩

def forestShapes : List (ForestNodeShape k M roots pBits) :=
  if D.direct then [] else
    descentForestShape D.schedule D.addresses D.rule pBits D.roundsPos D.rowsPos D.admissible

abbrev Weights := ForestWeights D.schedule D.addresses D.rule pBits

def numericalForest (weights : D.Weights) (arrays : Fin roots → Arrays k M m) :
    List (ForestNode D.schedule M m roots pBits) :=
  descentForest D.schedule D.addresses D.rule weights D.roundsPos D.rowsPos D.admissible arrays

def levelLayout (t : ℕ) : RealisationLayout k M :=
  descentLevelLayout D.schedule D.forestShapes t

def levelAddresses (t : ℕ) : Fin (D.levelLayout t).count → Addresses k M m :=
  descentLevelAddresses D.schedule D.addresses D.forestShapes t

def rawFirstCount (t : ℕ) : ℕ :=
  if D.direct then if t = 0 then 1 else 0 else (D.levelLayout t).firstCount m

def rawSecondCount (t : ℕ) : ℕ :=
  if D.direct then if t = 0 then roots * M ^ 2 else 0
  else (D.levelLayout t).secondCount D.schedule (D.levelAddresses t)

def rootCoefficients (i : Fin roots) (cell : Fin M × Fin M) :
    Matrix (Fin (D.rawFirstCount 0)) (Fin (D.rawSecondCount 0)) ℤ :=
  if direct : D.direct = true then
    fun l r => if l.val = 0 ∧ r.val = i.val * M ^ 2 + cell.1.val * M + cell.2.val then 1 else 0
  else fun l r =>
    let width := D.schedule.B M (firstRound D.roundsPos)
    let code := [0, cell.2.val / width, cell.1.val, cell.2.val % width]
    let coeff := descentLevelCoefficient D.schedule D.addresses D.forestShapes 0 ⟨i, []⟩ code
    coeff (Fin.cast (by simp [rawFirstCount, direct, levelLayout]) l)
      (Fin.cast (by simp [rawSecondCount, direct, levelLayout, levelAddresses]) r)

def paddedRootCoefficients {arity q ellP W h S₀ : ℕ}
    (D : DescentPlan (6 * arity) (Routing.M q) m (rootCount q ellP W h S₀ arity) pBits) :
    PatternCoefficients q ellP W h S₀ arity (max 3 (D.rawFirstCount 0))
      (max 3 (D.rawSecondCount 0)) :=
  fun root cell (i, j) => selectorExtendCoefficient (D.rootCoefficients root cell) i j

def omissionKey (key : List ℕ) : Bool := key[1]? == some 2

def secondKey (t : ℕ) : Fin (D.rawSecondCount t) → List ℕ :=
  if direct : D.direct = true then fun _ => []
  else fun j => ((D.levelLayout t).secondRecipes D.schedule (D.levelAddresses t)).get
    (Fin.cast (by simp [rawSecondCount, direct, RealisationLayout.secondCount]) j) |>.1

def statesAt (t : ℕ) (forest : List (ForestNode D.schedule M m roots pBits)) :
    (D.levelLayout t).States m := by
  classical
  let L := D.levelLayout t
  exact if same : forestPublicShape forest = D.forestShapes then
    descentLevelStates forest D.forestShapes same t
  else fun i =>
    ⟨⟨L.shape i, D.schedule.B_pos M (L.round i), fun _ _ => 0, fun _ _ _ _ => 0⟩, rfl⟩

def numericalFirst (forest : List (ForestNode D.schedule M m roots pBits)) (t : ℕ) :
    Fin (D.rawFirstCount t) → ℤ :=
  if direct : D.direct = true then fun _ => 1
  else
    let values := (D.levelLayout t).firstValue (D.statesAt t forest)
    fun i => values (Fin.cast (by simp [rawFirstCount, direct]) i)

def numericalSecond (arrays : Fin roots → Arrays k M m)
    (forest : List (ForestNode D.schedule M m roots pBits)) (t : ℕ) (includeSums : Bool) :
    Fin (D.rawSecondCount t) → ℤ :=
  if direct : D.direct = true then
    if root : t = 0 then
      fun i =>
        let j : Fin (roots * (M * M)) := Fin.cast (by simp [rawSecondCount, direct, root, pow_two]) i
        let (root, cell) := (finProdFinEquiv (m := roots) (n := M * M)).symm j
        let (row, col) := (finProdFinEquiv (m := M) (n := M)).symm cell
        arrayProduct (D.addresses root) (arrays root) row col
    else fun _ => 0
  else
    let L := D.levelLayout t
    let a := D.levelAddresses t
    let E := D.statesAt t forest
    fun j =>
      if includeSums || !(omissionKey (D.secondKey t j)) then
        L.secondValue D.schedule a E (Fin.cast (by simp [rawSecondCount, direct, L, a]) j)
      else 0

def padValues {n : ℕ} (v : Fin n → ℤ) : Fin (max 3 n) → ℤ :=
  fun j => if h : j.val < n then v ⟨j.val, h⟩ else 0

end DescentPlan

end Obfuscation.FE1

end
