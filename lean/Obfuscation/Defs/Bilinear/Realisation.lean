module

public import Obfuscation.Defs.Bilinear.BilinearForm
public import Obfuscation.Defs.Bilinear.Layer

/-!
Provenance: new-here — `cor:layer-realise` and `lem:layer`.

The layout names the member that supplies a nonempty subtraction child.
This is part of the public assignment of disjoint list segments, so
members with identical shapes can still have distinct segments. Each
member has its own public addresses, inherited by its subtraction child.
The first list contains the constant 1 and current tables of every member.
The second contains the constant 1 and the terminal multipliers, direct
values or private sums of each member. Public local expansions record
the first and second coordinates and the child cells whose matrices are
subtracted. The constant recipes of the second list have zero coefficients.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- Round and width stay in the public layout even at terminal states,
where the paper allows an arbitrary positive width. -/
structure RealisationLayout (k M : ℕ) where
  count : ℕ
  round : Fin count → Fin k
  width : Fin count → ℕ
  shape : Fin count → Shape M
  subtraction : Fin count → Option (Fin count)

namespace RealisationLayout

variable {k M m : ℕ} (L : RealisationLayout k M)

abbrev States (m : ℕ) :=
  ∀ i : Fin L.count, {S : State M m (L.round i) (L.width i) // S.shape = L.shape i}

abbrev Cell :=
  Σ i : Fin L.count, (L.shape i).Cell (L.width i)

/-- Expose the common shape definitionally when applying a public coordinate. -/
def state (E : L.States m) (i : Fin L.count) : State M m (L.round i) (L.width i) where
  shape := L.shape i
  width_pos := (E i).val.width_pos
  multiplier := by rw [← (E i).property]; exact (E i).val.multiplier
  table := by rw [← (E i).property]; exact (E i).val.table

/-- Round indices included in the width discipline for the family. -/
def WellShaped (s : Schedule k) : Prop :=
  ∀ i : Fin L.count, (L.shape i).Reduced ∧ 0 < L.width i ∧
    ∀ ν : Step k, L.round i = ν.round → L.width i = s.B M ν.round

/-- Public metadata for a subtraction child, including its inherited addresses. -/
def PublicClosed (s : Schedule k) (a : Fin L.count → Addresses k M m) : Prop :=
  ∀ (i : Fin L.count) (ν : Step k), L.round i = ν.round →
    let P := partition (L.width i) (s.r M ν)
    let sh := (crossRawShape (L.shape i) (a i ν.round) P (s.B M ν.next)).reduce
    0 < sh.cellCount (s.B M ν.next) →
      ∃ j : Fin L.count, L.subtraction i = some j ∧ a j = a i ∧
        L.round j = ν.next ∧ L.width j = s.B M ν.next ∧ L.shape j = sh

/-- The coordinates of a state after transporting its round index. -/
def alignRound {ν ν' : Fin k} {w : ℕ} (S : State M m ν w) (h : ν = ν') :
    State M m ν' w where
  shape := S.shape
  width_pos := S.width_pos
  multiplier := S.multiplier
  table q b y addr := S.table ⟨q.val, h.symm ▸ q.property⟩ b y addr

abbrev PackedState (k M m : ℕ) :=
  Σ ν : Fin k, Σ w : ℕ, State M m ν w

def packState {ν : Fin k} {w : ℕ} (S : State M m ν w) : PackedState k M m :=
  ⟨ν, w, S⟩

/-- Exact family closure under the named nonempty subtraction children. -/
def Closed (s : Schedule k) (a : Fin L.count → Addresses k M m) (E : L.States m) : Prop :=
  ∀ (i : Fin L.count) (ν : Step k) (h : L.round i = ν.round),
    let P := partition (L.width i) (s.r M ν)
    let C := crossChildUsing ν (a i) (alignRound (L.state E i) h) P (s.B_pos M ν.next)
    0 < C.cellCount →
      ∃ j : Fin L.count, L.subtraction i = some j ∧ a j = a i ∧
        packState (L.state E j) = packState C

/-- Convert a nonterminal round to an index with a successor. -/
def asStep (ν : Fin k) (h : ν.val + 1 < k) : Step k :=
  ⟨ν.val, by omega⟩

theorem asStep_round (ν : Fin k) (h : ν.val + 1 < k) : (asStep ν h).round = ν :=
  Fin.ext rfl

/-- The public key for the member's constant on either side. -/
def constantKey (i : Fin L.count) : List ℕ := [i.val, 0]

/-- The public key for a first-side table entry. -/
def tableKey (i : Fin L.count) (b : (L.shape i).Bucket) (y : Fin (L.width i))
    (addr : Fin m) : List ℕ :=
  [i.val, 1, b.1.val, b.2.val, y.val, addr.val]

/-- The public key for a terminal second-side multiplier. -/
def multiplierKey (i : Fin L.count) (b : (L.shape i).Bucket)
    (row : (L.shape i).Row b.1) : List ℕ :=
  [i.val, 0, b.1.val, b.2.val, row.val.val]

/-- The public key for a directly stored cell. -/
def directKey (i : Fin L.count) (c : (L.shape i).Cell (L.width i)) : List ℕ :=
  [i.val, 1] ++ c.code

/-- The public key for a private sum remembers its entire matching. -/
def sumKey (i : Fin L.count) {addr : Fin M → Fin m} (g : Grid (L.shape i) addr (L.width i))
    (C : Finset (GridCell (L.width i))) : List ℕ :=
  [i.val, 2] ++ g.code ++ ((gridCellOrder (L.width i)).filter
    fun p => decide (p ∈ C)).flatMap (fun (x, y) => [x.val, y.val])

/-- Each recipe is a public key paired with the specified read on member entries. -/
abbrev Recipe (m : ℕ) := List ℕ × (L.States m → ℤ)

def firstRecipes (m : ℕ) : List (L.Recipe m) :=
  (List.finRange L.count).flatMap fun i =>
    (L.constantKey i, fun _ => 1) ::
      (List.finRange (L.shape i).historyCount).flatMap fun h =>
        (List.finRange ((L.shape i).buckets h)).flatMap fun b =>
          (List.finRange (L.width i)).flatMap fun y =>
            (List.finRange m).map fun addr =>
              (L.tableKey i ⟨h, b⟩ y addr,
                fun E => (L.state E i).table ⟨L.round i, le_rfl⟩ ⟨h, b⟩ y addr)

def secondRecipes (s : Schedule k) (a : Fin L.count → Addresses k M m) : List (L.Recipe m) :=
  (List.finRange L.count).flatMap fun i =>
    (L.constantKey i, fun _ => 1) ::
      if h : (L.round i).val + 1 < k then
        let ν := asStep (L.round i) h
        let addr := a i ν.round
        let P := partition (L.width i) (s.r M ν)
        let ds : List (L.Recipe m) := (directCells (L.shape i) addr P).map fun c =>
          (L.directKey i c, fun E => (L.state E i).value (a i) c)
        let ps : List (L.Recipe m) := (gridOrder (L.shape i) addr (L.width i)).flatMap fun g =>
          P.matchingOrder.map fun C =>
            (L.sumKey i g C, fun E =>
              privateSum (ν := ν)
                (alignRound (L.state E i) (asStep_round (L.round i) h).symm) (a i) g C)
        ds ++ ps
      else
        (L.shape i).rowBuckets.map fun p =>
          (L.multiplierKey i p.1 p.2, fun E => (L.state E i).multiplier p.1 p.2)

def firstCount (m : ℕ) : ℕ :=
  (L.firstRecipes m).length

def secondCount (s : Schedule k) (a : Fin L.count → Addresses k M m) : ℕ :=
  (L.secondRecipes s a).length

def firstValue (E : L.States m) (i : Fin (L.firstCount m)) : ℤ :=
  (L.firstRecipes m).get i |>.2 E

def secondValue (s : Schedule k) (a : Fin L.count → Addresses k M m) (E : L.States m)
    (i : Fin (L.secondCount s a)) : ℤ :=
  (L.secondRecipes s a).get i |>.2 E

structure Expansion where
  first : List ℕ
  second : List ℕ
  subtractions : List L.Cell
  branchBound : ℕ

/-- The signed expansion prescribed at a single cell. The optional result
ensures a missing cross target cannot silently remove a term. -/
def localExpansion (s : Schedule k) (a : Addresses k M m) (i : Fin L.count)
    (c : (L.shape i).Cell (L.width i)) : Option L.Expansion :=
  if h : (L.round i).val + 1 < k then
    let ν := asStep (L.round i) h
    let addr := a ν.round
    let P := partition (L.width i) (s.r M ν)
    if isDirectCell (L.shape i) addr P c then
      some ⟨L.constantKey i, L.directKey i c, [], s.r M ν⟩
    else do
      let (g, p, C) ← matchingAtCell (L.shape i) addr P c
      let crossTerms := (gridCellOrder (L.width i)).filter fun q => decide (q ∈ C.val.erase p)
      let children ← crossTerms.mapM fun q => do
        let target ← crossCellUsing (L.shape i) addr P (s.B M ν.next) g p q
        let j ← L.subtraction i
        let z ← ((L.shape j).cells (L.width j)).find? (fun z => z.code == target.code)
        return (⟨j, z⟩ : L.Cell)
      return ⟨L.tableKey i g.bucket p.2 g.group.address, L.sumKey i g C.val, children, s.r M ν⟩
  else
    some ⟨L.tableKey i c.bucket c.column (a (L.round i) c.row.val),
      L.multiplierKey i c.bucket c.row, [], 1⟩

end RealisationLayout

/-- One public integer matrix per layout cell, with a bound on the
nesting of its signed expansion. -/
structure RealisationPlan {k M m : ℕ} (L : RealisationLayout k M)
    (s : Schedule k) (a : Fin L.count → Addresses k M m) where
  coeff : ∀ i : Fin L.count, (L.shape i).Cell (L.width i) →
    Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ
  depth : ∀ i : Fin L.count, (L.shape i).Cell (L.width i) → ℕ

namespace RealisationPlan

variable {k M m : ℕ} {L : RealisationLayout k M} {s : Schedule k}
    {a : Fin L.count → Addresses k M m} (P : RealisationPlan L s a)

/-- Every local contribution is a coefficient-one pair. Cross terms have
coefficient minus one, without any additional multiplicative factor.
The depth falls along each edge and the total branches are bounded by rν. -/
def Valid : Prop :=
  ∀ (i : Fin L.count) (c : (L.shape i).Cell (L.width i)),
    ∃ (e : L.Expansion) (p : Fin (L.firstCount m)) (q : Fin (L.secondCount s a)),
      L.localExpansion s (a i) i c = some e ∧
      ((L.firstRecipes m).get p).1 = e.first ∧
      ((L.secondRecipes s a).get q).1 = e.second ∧
      e.subtractions.length + 1 ≤ e.branchBound ∧
      P.depth i c ≤ k - ((L.round i).val + 1) ∧
      (∀ u ∈ e.subtractions, (L.round u.1).val = (L.round i).val + 1 ∧
        P.depth u.1 u.2 < P.depth i c) ∧
      (∀ x y, P.coeff i c x y = (if x = p ∧ y = q then 1 else 0) -
        (e.subtractions.map fun u => P.coeff u.1 u.2 x y).sum) ∧
      (∀ (j : Fin L.count) x y, ((L.secondRecipes s a).get y).1 = L.constantKey j →
        P.coeff i c x y = 0)

def Realises (E : L.States m) : Prop :=
  ∀ (i : Fin L.count) (c : (L.shape i).Cell (L.width i)),
    (L.state E i).value (a i) c =
      bilinearValue (L.firstValue E) (P.coeff i c) (L.secondValue s a E)

end RealisationPlan

end Obfuscation.Bilinear

end
