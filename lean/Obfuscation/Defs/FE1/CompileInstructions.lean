module

public import Obfuscation.Defs.FE1.Descents
public import Obfuscation.Defs.FE1.Instructions

/-!
Provenance: new-here — `def:instruction-list`, `def:fe-scheme`, `lem:selector-realization` and `cor:descents`.

Public compilation extracts the factors of the descent's easy monomials.
It uses the existing arithmetic builder on formal probes: set all leaf
literals and weight bits to one, then set one named pointer to zero at a
time. A nonzero Boolean monomial depends on a pointer exactly when that
probe is zero. Shared or repeated factors need only one pointer. Private
sums have designated positions and are excluded from these reads. The
probes use no seed, message, mask or random field tape from the scheme.
The manuscript instead traces the same factors directly through the
child-coordinate recipes. The printed instructions never run the probes.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Sharing

variable {k M m roots pBits q ellP W h S₀ arity nG : ℕ}

abbrev RootLiterals (k M m roots : ℕ) := Fin roots → Fin k → Fin m → Fin M → BitPointer

def rootLiterals (q ellP W h S₀ arity nG : ℕ) :
    RootLiterals (6 * arity) (Routing.M q) nG (rootCount q ellP W h S₀ arity) :=
  fun root i bit column =>
    let (template, pattern) := (rootOrdinal q ellP W h S₀ arity).symm root
    let slot := paddedTemplateSlot template i.divNat
    let j := OutputMatrix.columnPermutation q (Routing.offsetCode slot.2.2) column
    .seed slot.1.val slot.2.1.val j.val bit.val (pattern i)

def seedPointers (q shares types nG : ℕ) : List BitPointer :=
  (List.range shares).flatMap fun u =>
    (List.range types).flatMap fun a =>
      (List.range (Routing.M q)).flatMap fun j =>
        (List.range nG).flatMap fun i => [.seed u a j i false, .seed u a j i true]

namespace DescentPlan

variable (D : DescentPlan k M m roots pBits)

/-- A nonterminal round together with its node's index in the common forest order. -/
abbrev SelectionNode := Fin D.forestShapes.length × Step k

def selectionNodes (t : ℕ) : List D.SelectionNode :=
  (List.finRange D.forestShapes.length).filterMap fun i =>
    let node := D.forestShapes.get i
    if round : node.round.val < k - 1 then
      let ν : Step k := ⟨node.round.val, round⟩
      if node.address.level == t &&
          privateSumCount D.schedule ν (D.addresses node.address.root) node.shape != 0
      then some (i, ν) else none
    else none

def nodeAt (node : D.SelectionNode) : ForestNodeShape k M roots pBits :=
  D.forestShapes.get node.1

def nodeAddresses (node : D.SelectionNode) : Addresses k M m :=
  D.addresses (D.nodeAt node).address.root

def grids (node : D.SelectionNode) :=
  selectorNodeGridOrder D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape

def matchings (node : D.SelectionNode) :=
  selectorNodeMatchingOrder M D.schedule node.2

def weightPointers : List BitPointer :=
  (List.range k).flatMap fun t => (D.selectionNodes t).flatMap fun node =>
    let s := D.nodeAt node
    let invocations := invocationCount D.schedule (D.nodeAddresses node) D.rule node.2 s.shape
    (List.range invocations).flatMap fun i =>
      ((List.range (D.grids node).length).flatMap fun g =>
        (List.range pBits).map fun b => .gridWeight node.1.val i g b) ++
      ((List.range (D.matchings node).length).flatMap fun m =>
        (List.range pBits).map fun b => .matchingWeight node.1.val i m b)

def probeWeights (value : BitPointer → Bool) : D.Weights :=
  fun address ν sh invocation =>
    let node := D.forestShapes.findIdx fun node => decide (node.address = address)
    let a := D.addresses address.root
    let grids := selectorNodeGridOrder D.schedule ν a sh
    let matchings := selectorNodeMatchingOrder M D.schedule ν
    { grid := fun g =>
        let index := grids.findIdx (fun x => x.code == g.code)
        Cslib.BitString.equivFin _ fun i => value (.gridWeight node invocation.val index i.val)
      matching := fun c =>
        let index := matchings.findIdx (fun x => decide (x = c))
        Cslib.BitString.equivFin _ fun i => value (.matchingWeight node invocation.val index i.val) }

def probeArrays (literals : RootLiterals k M m roots) (value : BitPointer → Bool) :
    Fin roots → Arrays k M m :=
  fun root i a j => if value (literals root i a j) then 1 else 0

def listProducts (candidates : List BitPointer) {n : ℕ}
    (entries : (BitPointer → Bool) → Fin n → ℤ) : Array BitProduct :=
  let allOne := entries (fun _ => true)
  let probes := candidates.map fun p => (p, entries fun bit => decide (p ≠ bit))
  (List.ofFn fun (i : Fin n) =>
    if allOne i = 0 then ⟨false, []⟩
    else ⟨true, (probes.filterMap fun (p, eval) => if eval i = 0 then some p else none)⟩).toArray

def firstProducts (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : ℕ) :
    Array BitProduct :=
  listProducts candidates fun value =>
    let arrays := probeArrays literals value
    D.numericalFirst (D.numericalForest (D.probeWeights value) arrays) t

def secondProducts (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : ℕ) :
    Array (Option BitProduct) :=
  let products := listProducts candidates fun value =>
    let arrays := probeArrays literals value
    D.numericalSecond arrays (D.numericalForest (D.probeWeights value) arrays) t false
  (List.ofFn fun i : Fin (D.rawSecondCount t) =>
    if omissionKey (D.secondKey t i) then none else products[i.val]?).toArray

def nodeOmissions (t : ℕ) (node : D.SelectionNode) : Array ℕ :=
  let L := D.levelLayout t
  let address := (D.nodeAt node).address
  let members := descentLevelShapes D.forestShapes t
  let keys := (L.secondRecipes D.schedule (D.levelAddresses t)).map Prod.fst
  ((List.finRange L.count).find? fun i => (members.get i).address == address).elim #[] fun i =>
    ((D.grids node).flatMap fun g => (D.matchings node).map fun matching =>
      let key := [i.val, 2] ++ g.code ++
        ((gridCellOrder (D.schedule.B M node.2.round)).filter
          fun p => decide (p ∈ matching.val)).flatMap (fun (x, y) => [x.val, y.val])
      keys.idxOf key).toArray

def nodeInstructions (t : ℕ) (node : D.SelectionNode)
    (offsets : ℕ × ℕ × ℕ × ℕ) : SelectionInstructions :=
  { node := node.1.val
    matchingCap := D.schedule.r M node.2
    grids := (D.grids node).length
    matchings := (D.matchings node).length
    omissions := D.nodeOmissions t node
    tapeStart := offsets.1
    firstStart := offsets.2.1
    secondStart := offsets.2.2.1
    columnStart := offsets.2.2.2 }

def selectorInstructions (F : def_pairing) (κ ellP t start : ℕ) :
    List SelectionInstructions × ℕ :=
  let initial := ([], (start, D.rawFirstCount (t + 1), D.rawSecondCount (t + 1), 0))
  let (selectors, ending) := (D.selectionNodes t).foldl (fun (found, offsets) node =>
    let S := D.nodeInstructions t node offsets
    (S :: found, (S.tapeStart + S.drawWidth F κ ellP,
      S.firstStart + S.leftCount F κ, S.secondStart + S.rightCount F κ,
      S.columnStart + S.outputCount F κ))) initial
  (selectors.reverse, ending.1)

def instructionList (F : def_pairing) (κ ellP prefixWidth : ℕ)
    (literals : RootLiterals k M m roots) (seedCandidates : List BitPointer) : InstructionList k :=
  let candidates := seedCandidates ++ D.weightPointers
  let rowStarts := ((List.range k).scanl (fun start t =>
    (D.selectorInstructions F κ ellP t (start + 6 * ellP)).2) prefixWidth).toArray
  { levels := fun t =>
      let start := rowStarts[t.val]?.getD prefixWidth
      ⟨D.firstProducts literals candidates t, D.secondProducts literals candidates t, start,
        (D.selectorInstructions F κ ellP t (start + 6 * ellP)).1⟩
    prefixWidth := prefixWidth }

end DescentPlan

end Obfuscation.FE1

end
