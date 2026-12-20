module

public import Obfuscation.Defs.Bilinear.LayerCounts
public import Obfuscation.Defs.Bilinear.Rebucket

/-!
Provenance: new-here — `def:descent-forest`, `lem:descent-terminates`, `lem:layer` and `cor:descents`.

A root number and a path identify each node. This preserves multiplicity when
several nodes have equal arithmetic states. The round is zero-based and the
level counts weighted edges. The builder enumerates exactly the nonempty
children and takes one pass per round. A path can end early.
The invocation rule takes only round and shape. A separate family supplies the
private weights at each invocation. The public tuple of address maps is indexed
by the root number. Both child labels preserve that number, so each node keeps
its root's maps.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- A child label records the invocation and the two bit places for a weighted child. -/
inductive Descent (n : ℕ) where
  | subtraction
  | weighted (invocation : ℕ) (gridBit matchingBit : Fin n)
  deriving DecidableEq

structure ForestAddress (roots n : ℕ) where
  root : Fin roots
  path : List (Descent n)
  deriving DecidableEq

namespace ForestAddress

variable {roots n : ℕ}

def child (address : ForestAddress roots n) (edge : Descent n) : ForestAddress roots n :=
  ⟨address.root, address.path ++ [edge]⟩

def level (address : ForestAddress roots n) : ℕ :=
  address.path.countP fun
    | .subtraction => false
    | .weighted _ _ _ => true

end ForestAddress

/-- Distinct node addresses can carry equal arithmetic states. -/
structure ForestNode {k : ℕ} (s : Schedule k) (M m roots n : ℕ) where
  round : Fin k
  address : ForestAddress roots n
  state : State M m round (s.B M round)

structure ForestNodeShape (k M roots n : ℕ) where
  round : Fin k
  address : ForestAddress roots n
  shape : Shape M

/-- The invocation budget is a function of public shape, including the round. -/
abbrev ForestRule (k M : ℕ) := Step k → Shape M → ℕ

def invocationCount {k M m : ℕ} (s : Schedule k) (a : Addresses k M m)
    (W : ForestRule k M) (ν : Step k) (shape : Shape M) : ℕ :=
  if privateSumCount s ν a shape = 0 then 0 else W ν shape

/-- The address distinguishes invocations at separate nodes with equal shape. -/
abbrev ForestWeights {k M m : ℕ} (s : Schedule k) {roots : ℕ}
    (a : Fin roots → Addresses k M m) (W : ForestRule k M) (n : ℕ) :=
  (address : ForestAddress roots n) → (ν : Step k) → (shape : Shape M) →
    Fin (invocationCount s (a address.root) W ν shape) → WeightInvocation s ν (a address.root) shape n

namespace ForestNode

variable {k M m roots n : ℕ} {s : Schedule k}

def level (node : ForestNode s M m roots n) : ℕ :=
  node.address.level

def publicShape (node : ForestNode s M m roots n) : ForestNodeShape k M roots n :=
  ⟨node.round, node.address, node.state.shape⟩

def Follows (parent child : ForestNode s M m roots n) : Prop :=
  ∃ edge, child.address = parent.address.child edge

def root (s : Schedule k) (hk : 0 < k) (hM : 0 < M) (i : Fin roots)
    (X : Arrays k M m) : ForestNode s M m roots n :=
  ⟨firstRound hk, ⟨i, []⟩,
    (State.root hk hM X).rebucket (s.B_pos M (firstRound hk))⟩

def subtraction (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (parent : ForestAddress roots n) (S : State M m ν.round (s.B M ν.round)) :
    ForestNode s M m roots n :=
  ⟨ν.next, parent.child .subtraction, crossChild s ν a S⟩

def weighted (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (parent : ForestAddress roots n) (S : State M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) (i : ℕ)
    (weights : WeightInvocation s ν a S.shape n) (gridBit matchingBit : Fin n) :
    ForestNode s M m roots n :=
  ⟨ν.next, parent.child (.weighted i gridBit matchingBit),
    weightedChild s ν a S hdiv weights gridBit matchingBit⟩

/-- Enumerate the children in their public order and discard empty states. -/
def children (a : Fin roots → Addresses k M m) (W : ForestRule k M)
    (weights : ForestWeights s a W n)
    (hM : 0 < M) (hA : s.Admissible) (parent : ForestNode s M m roots n) :
    List (ForestNode s M m roots n) :=
  if h : parent.round.val < k - 1 then
    let ν : Step k := ⟨parent.round.val, h⟩
    let hdiv := s.B_dvd_of_admissible M hM hA ν
    let maps := a parent.address.root
    let sub := parent.state |> subtraction s ν maps parent.address
    let weightedChildren :=
      (List.finRange (invocationCount s maps W ν parent.state.shape)).flatMap fun invocation =>
        (List.finRange n).flatMap fun gridBit =>
          (List.finRange n).map fun matchingBit =>
            weighted s ν maps parent.address parent.state hdiv invocation.val
              (weights parent.address ν parent.state.shape invocation) gridBit matchingBit
    (sub :: weightedChildren).filter fun child => decide (0 < child.state.cellCount)
  else []

end ForestNode

/-- Concatenate successive generations in order. The fuel counts the root round. -/
def forestLayers {Node : Type} (children : Node → List Node) :
    ℕ → List Node → List Node
  | 0, _ => []
  | fuel + 1, layer => layer ++ forestLayers children fuel (layer.flatMap children)

/-- Construct the forest of the specified roots and weighted invocations. -/
def descentForest {k M m roots n : ℕ} (s : Schedule k) (a : Fin roots → Addresses k M m)
    (W : ForestRule k M) (weights : ForestWeights s a W n) (hk : 0 < k) (hM : 0 < M)
    (hA : s.Admissible) (X : Fin roots → Arrays k M m) : List (ForestNode s M m roots n) :=
  forestLayers (ForestNode.children a W weights hM hA) k
    (List.ofFn fun i => ForestNode.root s hk hM i (X i))

def levelNodes {k M m roots n : ℕ} {s : Schedule k} (forest : List (ForestNode s M m roots n))
    (t : ℕ) : List (ForestNode s M m roots n) :=
  forest.filter fun node => decide (node.level = t)

def roundCellCount {k M m roots n : ℕ} {s : Schedule k}
    (forest : List (ForestNode s M m roots n)) (ν : Fin k) : ℕ :=
  ((forest.filter fun node => decide (node.round = ν)).map fun node => node.state.cellCount).sum

def forestPublicShape {k M m roots n : ℕ} {s : Schedule k}
    (forest : List (ForestNode s M m roots n)) : List (ForestNodeShape k M roots n) :=
  forest.map ForestNode.publicShape

/-- Use zero entries to compute the shape from public data. -/
def descentForestShape {k M m roots : ℕ} (s : Schedule k) (a : Fin roots → Addresses k M m)
    (W : ForestRule k M) (n : ℕ) (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) :
    List (ForestNodeShape k M roots n) :=
  let weights : ForestWeights s a W n := fun _ _ _ _ =>
    ⟨fun _ => ⟨0, pow_pos (by decide) _⟩, fun _ => ⟨0, pow_pos (by decide) _⟩⟩
  forestPublicShape (descentForest s a W weights hk hM hA (fun _ _ _ _ => 0))

end Obfuscation.Bilinear

end
