module

public import Obfuscation.Defs.Bilinear.Realisation
public import Obfuscation.Defs.Bilinear.Forest

/-!
Provenance: new-here — `cor:descents` (b)(3)–(5), `lem:selector-realization` (d) and `def:instruction-list`.

The public forest shapes come from the selector invocation rule. The layout
accepts those shapes directly and reuses the recipe keys and local signed
expansions. Fuel is `k`, which bounds the length of a
subtraction path. The setup readout requires the public shapes and root address maps.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ}

def descentLevelShapes (shapes : List (ForestNodeShape k M roots pBits)) (t : ℕ) :
    List (ForestNodeShape k M roots pBits) :=
  shapes.filter (fun node => decide (node.address.level = t))

def descentLevelLayout (s : Schedule k) (shapes : List (ForestNodeShape k M roots pBits))
    (t : ℕ) : RealisationLayout k M :=
  let nodes := descentLevelShapes shapes t
  { count := nodes.length
    round := fun i => (nodes.get i).round
    width := fun i => s.B M (nodes.get i).round
    shape := fun i => (nodes.get i).shape
    subtraction := fun i => (List.finRange nodes.length).find? fun j =>
      decide ((nodes.get j).address = (nodes.get i).address.child .subtraction) }

def descentLevelAddresses (s : Schedule k) (a : Fin roots → Addresses k M m)
    (shapes : List (ForestNodeShape k M roots pBits)) (t : ℕ) :
    Fin (descentLevelLayout s shapes t).count → Addresses k M m :=
  fun i => a ((descentLevelShapes shapes t).get i).address.root

/-- Align the concrete states with the fixed public member indices. -/
def descentLevelStates {s : Schedule k} (forest : List (ForestNode s M m roots pBits))
    (shapes : List (ForestNodeShape k M roots pBits)) (same : forestPublicShape forest = shapes)
    (t : ℕ) : (descentLevelLayout s shapes t).States m := by
  intro i
  let L := descentLevelLayout s shapes t
  let nodes := levelNodes forest t
  have hMap : nodes.map ForestNode.publicShape = descentLevelShapes shapes t := by
    rw [← same]
    simp only [nodes, levelNodes, descentLevelShapes, forestPublicShape, List.filter_map,
      Function.comp_def, ForestNode.publicShape, ForestNode.level]
    rfl
  have hCount : nodes.length = L.count := by
    simpa only [List.length_map, L, descentLevelLayout] using congrArg List.length hMap
  let i' : Fin nodes.length := Fin.cast hCount.symm i
  let node := nodes.get i'
  have hNode : node.publicShape = (descentLevelShapes shapes t).get i := by
    have h := congrArg (fun l : List (ForestNodeShape k M roots pBits) => l[i.val]?) hMap
    have hn : i.val < nodes.length := i'.isLt
    have hs : i.val < (descentLevelShapes shapes t).length := i.isLt
    change node.publicShape = (descentLevelShapes shapes t)[i.val]'hs
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hs,
      Option.map_some, Option.some.injEq, List.get_eq_getElem, node, i', Fin.val_cast] using h
  have hr : node.round = L.round i := congrArg (·.round) hNode
  have hsh : node.state.shape = L.shape i := congrArg (·.shape) hNode
  let align (round : Fin k) (h : node.round = round) : State M m round (s.B M round) :=
    Eq.rec (motive := fun r _ => State M m r (s.B M r)) node.state h
  have hAlign : ∀ round h, (align round h).shape = node.state.shape := by
    intro round h
    cases h
    rfl
  exact ⟨align (L.round i) hr, (hAlign (L.round i) hr).trans hsh⟩

/-- The local monomial has coefficient one. Each subtraction child contributes its signed matrix. -/
def descentCellCoefficient {L : RealisationLayout k M} (s : Schedule k)
    (a : Fin L.count → Addresses k M m) : ℕ → L.Cell →
    Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ
  | 0, _ => 0
  | fuel + 1, ⟨node, cell⟩ =>
    match L.localExpansion s (a node) node cell with
    | none => 0
    | some e =>
      fun i j =>
        let left := ((L.firstRecipes m).get i).1
        let right := ((L.secondRecipes s a).get j).1
        (if left = e.first ∧ right = e.second then 1 else 0) -
          (e.subtractions.map fun child => descentCellCoefficient s a fuel child i j).sum

def descentLevelCoefficient? (s : Schedule k) (a : Fin roots → Addresses k M m)
    (shapes : List (ForestNodeShape k M roots pBits)) (t : ℕ)
    (address : ForestAddress roots pBits) (code : List ℕ) :
    let L := descentLevelLayout s shapes t
    Option (Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s (descentLevelAddresses s a shapes t))) ℤ) := do
  let L := descentLevelLayout s shapes t
  let member ← (List.finRange L.count).find? fun i =>
    decide (((descentLevelShapes shapes t).get i).address = address)
  let cell ← ((L.shape member).cells (L.width member)).find? fun c => c.code == code
  return descentCellCoefficient s (descentLevelAddresses s a shapes t) k ⟨member, cell⟩

def descentLevelCoefficient (s : Schedule k) (a : Fin roots → Addresses k M m)
    (shapes : List (ForestNodeShape k M roots pBits)) (t : ℕ)
    (address : ForestAddress roots pBits) (code : List ℕ) :
    let L := descentLevelLayout s shapes t
    Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s (descentLevelAddresses s a shapes t))) ℤ :=
  (descentLevelCoefficient? s a shapes t address code).getD 0

end Obfuscation.FE1

end
