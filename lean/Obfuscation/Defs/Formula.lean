module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Cslib.Probability.PMF

/-!
Provenance: standard — Ishai–Kushilevitz-type encoding [IK00], `lem:formula-encoding` and `lem:triangular-mask`.

Each AND/NOT formula bit has its own ordered graph over the binary field. Pad it
with isolated vertices before its sink to the common order `l = 2*S₀`. The
augmented matrix has `l - 1` rows and `l` columns, and its entries are constants
or single variables. The left block uses Mathlib's upper-triangular predicate
with diagonal entries set to one. The two masks multiply on the left and right,
with independently uniform free upper entries and shift coordinates after zero.
An internal index `n` counts `l - 2`, so the first solution coordinate exists.
-/

@[expose] public section

namespace Obfuscation

open scoped BigOperators Matrix

/-- A graph label or system entry is a constant bit or one public input address. -/
inductive FormulaAtom (N : ℕ) where
  | constant (bit : ZMod 2)
  | variable (index : Fin N)
  deriving DecidableEq

/-- Evaluate an atom at the assignment, using `ZMod 2` for Boolean arithmetic. -/
def FormulaAtom.eval {N : ℕ} (X : Fin N → ZMod 2) : FormulaAtom N → ZMod 2
  | .constant b => b
  | .variable i => X i

/-- `def:formula`. An AND/NOT formula over `N` variables and the two constants. -/
inductive def_formula (N : ℕ) where
  | leaf (label : FormulaAtom N)
  | and (left right : def_formula N)
  | not (input : def_formula N)

namespace def_formula

variable {N : ℕ}

/-- Leaves have depth zero. -/
def depth : def_formula N → ℕ
  | .leaf _ => 0
  | .and p q => max p.depth q.depth + 1
  | .not p => p.depth + 1

/-- Count all nodes, including every leaf occurrence. -/
def size : def_formula N → ℕ
  | .leaf _ => 1
  | .and p q => p.size + q.size + 1
  | .not p => p.size + 1

/-- Evaluate AND as multiplication and NOT as addition of one. -/
def eval (X : Fin N → ZMod 2) : def_formula N → ZMod 2
  | .leaf a => a.eval X
  | .and p q => p.eval X * q.eval X
  | .not p => 1 + p.eval X

end def_formula

/-- An edge occurrence with endpoints in the chosen vertex numbering. -/
structure FormulaEdge (N : ℕ) where
  source : ℕ
  target : ℕ
  label : FormulaAtom N
  deriving DecidableEq

namespace FormulaEdge

variable {N : ℕ}

def endpoints (e : FormulaEdge N) : ℕ × ℕ := (e.source, e.target)

def offset (k : ℕ) (e : FormulaEdge N) : FormulaEdge N :=
  ⟨k + e.source, k + e.target, e.label⟩

end FormulaEdge

/-- The vertices are numbered from zero. Parallel edge occurrences would appear separately in
the list of edges. -/
structure FormulaGraph (N : ℕ) where
  vertexCount : ℕ
  edges : List (FormulaEdge N)

namespace FormulaGraph

variable {N : ℕ}

def source (_ : FormulaGraph N) : ℕ := 0

def sink (G : FormulaGraph N) : ℕ := G.vertexCount - 1

/-- The recursive constructions use the vertex numbers themselves as the topological order. -/
def topologicalOrder (G : FormulaGraph N) : List ℕ := List.range G.vertexCount

def HasEdge (G : FormulaGraph N) (i j : ℕ) : Prop :=
  (i, j) ∈ G.edges.map FormulaEdge.endpoints

def Acyclic (G : FormulaGraph N) : Prop :=
  ∀ i, ¬ Relation.TransGen G.HasEdge i i

/-- Insert isolated vertices immediately before the sink, keeping the other numbers. -/
def pad (G : FormulaGraph N) (width : ℕ) (_fits : G.vertexCount ≤ width) : FormulaGraph N :=
  let moveSink := fun v => if v = G.sink then width - 1 else v
  ⟨width, G.edges.map fun e => ⟨moveSink e.source, moveSink e.target, e.label⟩⟩

/-- Enumerate paths to the sink using at most the given number of edges. The sink contributes
the empty path. -/
def pathsFrom (G : FormulaGraph N) (i : ℕ) : ℕ → List (List (FormulaEdge N))
  | 0 => if i = G.sink then [[]] else []
  | fuel + 1 =>
    if i = G.sink then [[]]
    else
      (G.edges.filter fun e => e.source == i).flatMap fun e =>
        (G.pathsFrom e.target fuel).map fun rest => e :: rest

/-- Sum the products of labels on all paths from the specified vertex to the sink. In an
acyclic graph with valid endpoints, the vertex count suffices as the path length bound. -/
def pathSum (G : FormulaGraph N) (X : Fin N → ZMod 2) (i : ℕ) : ZMod 2 :=
  ((G.pathsFrom i G.vertexCount).map fun path => (path.map fun e => e.label.eval X).prod).sum

end FormulaGraph

/-- `def:formula-graph`. A leaf gives two vertices. AND puts both orders in series. NOT
places the old order between fresh terminals and adds a direct edge between them. -/
def def_formula_graph {N : ℕ} : def_formula N → FormulaGraph N
  | .leaf a => ⟨2, [⟨0, 1, a⟩]⟩
  | .and p q =>
    let left := def_formula_graph p
    let right := def_formula_graph q
    let join : FormulaEdge N := ⟨left.sink, left.vertexCount, .constant 1⟩
    ⟨left.vertexCount + right.vertexCount,
      left.edges ++ (join :: right.edges.map (FormulaEdge.offset left.vertexCount))⟩
  | .not p =>
    let old := def_formula_graph p
    let sink := old.vertexCount + 1
    let enter : FormulaEdge N := ⟨0, 1, .constant 1⟩
    let leave : FormulaEdge N := ⟨old.vertexCount, sink, .constant 1⟩
    let direct : FormulaEdge N := ⟨0, sink, .constant 1⟩
    ⟨old.vertexCount + 2, enter :: (old.edges.map (FormulaEdge.offset 1) ++ [leave, direct])⟩

def def_formula.vertexCount {N : ℕ} (φ : def_formula N) : ℕ :=
  (def_formula_graph φ).vertexCount

/-- The internal index for the common padding order `l = 2*S₀`, for `S₀ ≥ 1`. -/
def formulaPaddingIndex (S₀ : ℕ) : ℕ := 2 * S₀ - 2

/-- Pad this bit's own graph to the common order of its cell's formulas. -/
def paddedFormulaGraph {N : ℕ} (φ : def_formula N) (S₀ : ℕ)
    (fits : φ.vertexCount ≤ formulaPaddingIndex S₀ + 2) : FormulaGraph N :=
  (def_formula_graph φ).pad (formulaPaddingIndex S₀ + 2) fits

/-- There are `n + 1` unknowns and `n + 2` vertices including the sink. -/
abbrev FormulaVector (n : ℕ) := Fin (n + 1) → ZMod 2

abbrev FormulaSquare (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)

abbrev FormulaSystem (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 2)) (ZMod 2)

abbrev FormulaSystemDescriptor (N n : ℕ) :=
  Matrix (Fin (n + 1)) (Fin (n + 2)) (FormulaAtom N)

/-- The public descriptors of the augmented system in the fixed padded topological order. -/
def formulaSystemDesc {N : ℕ} (φ : def_formula N) (n : ℕ) (fits : φ.vertexCount ≤ n + 2) :
    FormulaSystemDescriptor N n :=
  let G := (def_formula_graph φ).pad (n + 2) fits
  fun i j =>
    if i.val = j.val then .constant 1
    else if i.val < j.val then
      match G.edges.find? (fun e => e.source == i.val && e.target == j.val) with
      | some e => e.label
      | none => .constant 0
    else .constant 0

def evalFormulaSystem {N n : ℕ} (H : FormulaSystemDescriptor N n) (X : Fin N → ZMod 2) :
    FormulaSystem n :=
  fun i j => (H i j).eval X

/-- `def:formula-system`. The augmented bit matrix `[Λ | θ]` on the vertices other than the
sink, whose value is one. In characteristic two the edge labels occur with a plus sign. -/
def def_formula_system {N : ℕ} (φ : def_formula N) (n : ℕ) (fits : φ.vertexCount ≤ n + 2)
    (X : Fin N → ZMod 2) : FormulaSystem n :=
  evalFormulaSystem (formulaSystemDesc φ n fits) X

def formulaSystemLeft {n : ℕ} (H : FormulaSystem n) : FormulaSquare n :=
  fun i j => H i j.castSucc

def formulaSystemRight {n : ℕ} (H : FormulaSystem n) : FormulaVector n :=
  fun i => H i (Fin.last (n + 1))

def formulaAugment {n : ℕ} (Λ : FormulaSquare n) (θ : FormulaVector n) : FormulaSystem n :=
  fun i => Fin.lastCases (θ i) (Λ i)

def FormulaUpperUnitriangular {n : ℕ} (Λ : FormulaSquare n) : Prop :=
  (∀ i, Λ i i = 1) ∧ Λ.IsUpperTriangular

/-- Back substitution follows only successors with larger indices. The fuel bounds the number
of successor steps and is exhausted only on an acyclic dependency chain. -/
def formulaSolveAux {n : ℕ} (H : FormulaSystem n) (i : Fin (n + 1)) : ℕ → ZMod 2
  | 0 => 0
  | fuel + 1 =>
    formulaSystemRight H i +
      ∑ j : Fin (n + 1), if i < j then formulaSystemLeft H i j * formulaSolveAux H j fuel else 0

/-- Solve the numerical augmented upper unitriangular system over `ZMod 2`. -/
def formulaSolve {n : ℕ} (H : FormulaSystem n) : FormulaVector n :=
  fun i => formulaSolveAux H i (n + 1)

/-- Independent bits at the strictly upper positions. -/
abbrev FormulaUpperTape (n : ℕ) := {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2} → ZMod 2

/-- Independent bits at all solution positions other than the first. -/
abbrev FormulaShiftTape (n : ℕ) := Fin n → ZMod 2

/-- Complete the free entries to the unitriangular mask `U₀`. -/
def triangularMaskU {n : ℕ} (u : FormulaUpperTape n) : FormulaSquare n :=
  fun i j => if h : i < j then u ⟨(i, j), h⟩ else if i = j then 1 else 0

/-- The shift `ζ` has first bit zero. -/
def triangularMaskShift {n : ℕ} (z : FormulaShiftTape n) : FormulaVector n := Fin.cons 0 z

/-- The second mask `V₀` is `[I | ζ; 0 | 1]`. -/
def triangularMaskV {n : ℕ} (ζ : FormulaVector n) : Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2) :=
  fun i j => Fin.lastCases
    (Fin.lastCases 1 (fun _ => 0) j)
    (fun k => Fin.lastCases (ζ k) (fun l => if k = l then 1 else 0) j) i

/-- Mask the matrix by the two designated multiplications. -/
def triangularMask {n : ℕ} (H : FormulaSystem n) (U : FormulaSquare n) (ζ : FormulaVector n) :
    FormulaSystem n :=
  U * H * triangularMaskV ζ

/-- Independent fair bits across both sets of free slots. -/
noncomputable def triangularMaskTapeLaw (n : ℕ) : PMF (FormulaUpperTape n × FormulaShiftTape n) :=
  Cslib.Probability.PMF.uniformOfFintype _

/-- The real pair consists of the left block and the solution of the masked system. -/
noncomputable def triangularMaskJointLaw {n : ℕ} (H : FormulaSystem n) :
    PMF (FormulaSquare n × FormulaVector n) :=
  (triangularMaskTapeLaw n).map fun (u, z) =>
    let Z := triangularMask H (triangularMaskU u) (triangularMaskShift z)
    (formulaSystemLeft Z, formulaSolve Z)

noncomputable def triangularMaskLaw {n : ℕ} (H : FormulaSystem n) : PMF (FormulaSystem n) :=
  (triangularMaskTapeLaw n).map fun (u, z) =>
    triangularMask H (triangularMaskU u) (triangularMaskShift z)

/-- The independent ideal draws give a uniform unitriangular block and a uniform solution
with its first coordinate set to the disclosed bit. -/
noncomputable def triangularMaskSimJointLaw (n : ℕ) (bit : ZMod 2) :
    PMF (FormulaSquare n × FormulaVector n) :=
  (triangularMaskTapeLaw n).map fun (u, z) => (triangularMaskU u, Fin.cons bit z)

/-- Derive the augmented last column from the independently drawn block and solution. -/
def triangularMaskSim {n : ℕ} (bit : ZMod 2) (u : FormulaUpperTape n) (z : FormulaShiftTape n) :
    FormulaSystem n :=
  let T := triangularMaskU u
  formulaAugment T (T *ᵥ Fin.cons bit z)

noncomputable def triangularMaskSimLaw (n : ℕ) (bit : ZMod 2) : PMF (FormulaSystem n) :=
  (triangularMaskTapeLaw n).map fun (u, z) => triangularMaskSim bit u z

end Obfuscation

end
