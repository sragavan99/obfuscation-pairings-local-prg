module

public import Obfuscation.Defs.Sharing.Layout
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Sort
public import Mathlib.Data.ZMod.Basic

/-!
Provenance: new-here — `def:connector-trees`.

Each scalar has term vertices indexed by the two inner indices, the formal
middle position and the three factor shares. For each share, list the terms
mentioning it once in lexicographic order. Give each listed term its own zero
connector, then join the connectors consecutively in that order. Each leaf
edge and each spine edge has its own index within that share's tree. A term is
shared by the trees of the distinct shares in its triple. The connector vertices
are distinct across shares. The incidence map adds each edge bit at both ends.
Here `l = n + 2`, `h_s = h + 1`, and `j` is the number `J_loc` of local positions.
-/

@[expose] public section

namespace Obfuscation.Sharing

open scoped BigOperators

/-- The factor shares in left, middle, right order. -/
abbrev ShareTriple (h : ℕ) := Fin (h + 1) × Fin (h + 1) × Fin (h + 1)

/-- Inner row, inner column and formal middle position, in lexicographic order. -/
abbrev InnerIndex (n j : ℕ) := SharingPosition n × Fin (j + 1)

abbrev TermVertex (n h j : ℕ) := InnerIndex n j × ShareTriple h

def scalarCount (n : ℕ) : ℕ := (n + 1) * (n + 2)

def innerCount (n j : ℕ) : ℕ := scalarCount n * (j + 1)

/-- `d_h`, the number of triples mentioning a given share. -/
def mentioningCount (h : ℕ) : ℕ := (h + 1) ^ 3 - h ^ 3

/-- `J' d_h`, the number of term leaves and also of connectors in a tree. -/
def connectorLeafCount (n h j : ℕ) : ℕ := innerCount n j * mentioningCount h

def tripleIndex (h : ℕ) : ShareTriple h ≃ Fin ((h + 1) ^ 3) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by simp [pow_succ, Nat.mul_assoc]))

def innerIndex (n j : ℕ) : InnerIndex n j ≃ Fin (innerCount n j) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def termIndex (n h j : ℕ) : TermVertex n h j ≃ Fin (innerCount n j * (h + 1) ^ 3) :=
  (Equiv.prodCongr (innerIndex n j) (tripleIndex h)).trans finProdFinEquiv

def mentions {h : ℕ} (u : Fin (h + 1)) (r : ShareTriple h) : Bool :=
  r.1 == u || r.2.1 == u || r.2.2 == u

/-- Partition the triples by the first occurrence of `u` before sorting them. -/
abbrev FirstMention (h : ℕ) :=
  ((Fin (h + 1) × Fin (h + 1)) ⊕ (Fin h × Fin (h + 1))) ⊕ (Fin h × Fin h)

def firstMentionTriple {h : ℕ} (u : Fin (h + 1)) : FirstMention h → ShareTriple h
  | .inl (.inl (r₂, r₃)) => (u, r₂, r₃)
  | .inl (.inr (r₁, r₃)) => (u.succAbove r₁, u, r₃)
  | .inr (r₁, r₂) => (u.succAbove r₁, u.succAbove r₂, u)

def firstMentionIndex (h : ℕ) : FirstMention h ≃ Fin (mentioningCount h) := by
  have count : (h + 1) ^ 3 = h ^ 3 + ((h + 1) * (h + 1) + h * (h + 1) + h * h) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.mul_add]
    ac_rfl
  have eq : (h + 1) * (h + 1) + h * (h + 1) + h * h = mentioningCount h := by
    unfold mentioningCount
    omega
  exact (Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr eq))

def mentioningTriples {h : ℕ} (u : Fin (h + 1)) : List (ShareTriple h) :=
  List.insertionSort (fun a b => (tripleIndex h a).val ≤ (tripleIndex h b).val)
    (List.ofFn fun i => firstMentionTriple u ((firstMentionIndex h).symm i))

theorem mentioningTriples_length {h : ℕ} (u : Fin (h + 1)) :
    (mentioningTriples u).length = mentioningCount h := by
  simp [mentioningTriples, List.length_insertionSort]

def connectorTerm {n h j : ℕ} (u : Fin (h + 1)) (i : Fin (connectorLeafCount n h j)) :
    TermVertex n h j :=
  let (inner, rank) := finProdFinEquiv.symm i
  ((innerIndex n j).symm inner,
    (mentioningTriples u).get (Fin.cast (mentioningTriples_length u).symm rank))

/-- The vertices of one tree before identifying its leaves with its listed terms. -/
abbrev TreeVertex (m : ℕ) := Fin m ⊕ Fin m

/-- A leaf edge for every connector, then a spine edge between every consecutive pair. -/
abbrev TreeEdge (m : ℕ) := Fin m ⊕ Fin (m - 1)

def treeEdgeCount (m : ℕ) : ℕ := m + (m - 1)

def treeEdgeIndex (m : ℕ) : TreeEdge m ≃ Fin (treeEdgeCount m) := finSumFinEquiv

def treeEdgeEnds {m : ℕ} : TreeEdge m → TreeVertex m × TreeVertex m
  | .inl i => (.inl i, .inr i)
  | .inr i =>
    (.inr ⟨i.val, by omega⟩, .inr ⟨i.val + 1, by omega⟩)

def treeGraph (m : ℕ) : SimpleGraph (TreeVertex m) :=
  SimpleGraph.fromRel fun a b => ∃ e : TreeEdge m, treeEdgeEnds e = (a, b)

/-- A scalar has all its term vertices and an independent block of connectors per share. -/
abbrev ScalarVertex (n h j : ℕ) :=
  TermVertex n h j ⊕ (Fin (h + 1) × Fin (connectorLeafCount n h j))

def treeVertex {n h j : ℕ} (u : Fin (h + 1)) :
    TreeVertex (connectorLeafCount n h j) → ScalarVertex n h j
  | .inl i => .inl (connectorTerm u i)
  | .inr i => .inr (u, i)

def inTree {n h j : ℕ} (u : Fin (h + 1)) : ScalarVertex n h j → Bool
  | .inl t => mentions u t.2
  | .inr (v, _) => v == u

def connectorEdgeEnds {n h j : ℕ} (u : Fin (h + 1))
    (e : TreeEdge (connectorLeafCount n h j)) : ScalarVertex n h j × ScalarVertex n h j :=
  let (a, b) := treeEdgeEnds e
  (treeVertex u a, treeVertex u b)

def incidentEdges {n h j : ℕ} (u : Fin (h + 1)) (v : ScalarVertex n h j) :
    Finset (TreeEdge (connectorLeafCount n h j)) :=
  Finset.univ.filter fun e : TreeEdge (connectorLeafCount n h j) =>
    let ends := connectorEdgeEnds (n := n) (j := j) u e
    ends.1 == v || ends.2 == v

def scalarDegree {n h j : ℕ} (v : ScalarVertex n h j) : ℕ :=
  ∑ u, (incidentEdges u v).card

/-- The two incidences contribute independently to the XOR at a vertex. -/
def incidence {V E : Type} [DecidableEq V] [Fintype E] (endpoints : E → V × V)
    (pads : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, ((if (endpoints e).1 = v then pads e else 0) +
    (if (endpoints e).2 = v then pads e else 0))

def treeIncidence {m : ℕ} (pads : TreeEdge m → ZMod 2) : TreeVertex m → ZMod 2 :=
  incidence treeEdgeEnds pads

def connectorIncidence {n h j : ℕ} (u : Fin (h + 1))
    (pads : TreeEdge (connectorLeafCount n h j) → ZMod 2) : ScalarVertex n h j → ZMod 2 :=
  incidence (connectorEdgeEnds u) pads

end Obfuscation.Sharing

end
