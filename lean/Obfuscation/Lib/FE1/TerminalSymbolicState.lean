module

public import Obfuscation.Lib.FE1.InstructionForest
public import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import Mathlib.Data.List.GetD

/-!
Outside Lean: Lean's list conjunction equations and Mathlib's finite-product
identities. Checks the monomial factors of live root, cross and weighted states.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib

/-- `none` is zero; the empty factor list is the constant one. -/
abbrev TerminalMonomial := Option (List BitPointer)

namespace TerminalMonomial

def single (p : BitPointer) : TerminalMonomial := some [p]

def mul (a b : TerminalMonomial) : TerminalMonomial := do
  let x ← a
  let y ← b
  pure (x ++ y)

def value (read : BitPointer → Bool) (f : TerminalMonomial) : ℤ :=
  if f.elim false (fun ps => ps.all read) then 1 else 0

theorem value_mul (read : BitPointer → Bool) (a b : TerminalMonomial) :
    value read (mul a b) = value read a * value read b := by
  cases a with
  | none => simp [value, mul]
  | some xs =>
    cases b with
    | none => simp [value, mul]
    | some ys =>
      cases hx : xs.all read <;> cases hy : ys.all read <;> simp [value, mul, hx, hy]

@[simp] theorem value_none (read : BitPointer → Bool) : value read none = 0 := rfl

@[simp] theorem value_one (read : BitPointer → Bool) : value read (some []) = 1 := rfl

@[simp] theorem value_single (read : BitPointer → Bool) (p : BitPointer) :
    value read (single p) = if read p then 1 else 0 := by simp [value, single]

@[simp] theorem mul_one (a : TerminalMonomial) : mul a (some []) = a := by cases a <;> simp [mul]

end TerminalMonomial

structure TerminalSymbolicState {k : ℕ} (M : ℕ) (round : Fin k) (B : ℕ) where
  shape : Shape M
  width_pos : 0 < B
  multiplier : ∀ b : shape.Bucket, shape.Row b.1 → TerminalMonomial
  column : shape.Bucket → Fin B → Fin M
  weight : shape.Bucket → Fin B → TerminalMonomial

namespace TerminalSymbolicState

variable {k M m roots B : ℕ} {round : Fin k}
  (T : TerminalSymbolicState M round B)

def table (literal : Fin k → Fin m → Fin M → BitPointer) (q : Remaining round)
    (b : T.shape.Bucket) (y : Fin B) (a : Fin m) : TerminalMonomial :=
  let p := TerminalMonomial.single (literal q.val a (T.column b y))
  if q.val = round then p.mul (T.weight b y) else p

def eval (literal : Fin k → Fin m → Fin M → BitPointer) (read : BitPointer → Bool) : State M m round B where
  shape := T.shape
  width_pos := T.width_pos
  multiplier b row := (T.multiplier b row).value read
  table q b y a := (T.table literal q b y a).value read

def root (s : Schedule k) (hk : 0 < k) (hM : 0 < M) :
    TerminalSymbolicState M (firstRound hk) (s.B M (firstRound hk)) :=
  let shape := ((State.root (m := 0) hk hM (fun _ _ _ => 0)).rebucket
    (s.B_pos M (firstRound hk))).shape
  { shape := shape
    width_pos := s.B_pos M (firstRound hk)
    multiplier := fun _ _ => some []
    column := fun b y => rebucketColumn (s.B_pos M (firstRound hk)) b.2.modNat y
    weight := fun _ _ => some [] }

theorem eval_root (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (literals : RootLiterals k M m roots) (i : Fin roots) (read : PointerRead) :
    (root s hk hM).eval (literals i) read = (ProbeState.root s hk hM literals i).eval read := by
  unfold eval root ProbeState.eval ProbeState.root
  congr
  funext q b y a
  simp [table, DescentPlan.probeArrays, State.rebucket, State.root]

variable {s : Schedule k} (ν : Step k) (a : Addresses k M m)

def cross (T : TerminalSymbolicState M ν.round (s.B M ν.round))
    (literal : Fin k → Fin m → Fin M → BitPointer) : TerminalSymbolicState M ν.next (s.B M ν.next) :=
  let P := roundPartition (M := M) s ν
  let raw := crossRawShape T.shape (a ν.round) P (s.B M ν.next)
  { shape := raw.reduce
    width_pos := s.B_pos M ν.next
    multiplier := fun b row =>
      let d := crossRawBucket (raw.liftBucket b)
      let j := originalRow (show raw.Row (raw.liftBucket b).1 from row)
      let b' : T.shape.Bucket := ⟨d.1.1, d.2.1⟩
      (T.multiplier b' j).mul (T.table literal ⟨ν.round, le_rfl⟩ b' d.2.2.1 (a ν.round j.val))
    column := fun b y =>
      let source := crossTableRecipe T.shape (a ν.round) P (s.B M ν.next) (raw.liftBucket b) y
      T.column source.1 source.2
    weight := fun _ _ => some [] }

theorem eval_cross (T : TerminalSymbolicState M ν.round (s.B M ν.round))
    (literal : Fin k → Fin m → Fin M → BitPointer) (read : PointerRead) :
    (cross ν a T literal).eval literal read = crossChild s ν a (T.eval literal read) := by
  unfold eval cross crossChild crossChildUsing State.reduce
  congr
  · funext b i
    exact TerminalMonomial.value_mul read _ _
  · funext q b y j
    have hNot : q.val ≠ ν.round := by
      intro h
      have hAfter := q.property
      have he := congrArg (fun i : Fin k => i.val) h
      change q.val.val = ν.round.val at he
      change ν.round.val + 1 ≤ q.val.val at hAfter
      omega
    simp [table, hNot, show (ν.remaining q).val = q.val from rfl]

abbrev TerminalGridPointer (T : TerminalSymbolicState M ν.round (s.B M ν.round)) :=
  Grid T.shape (a ν.round) (s.B M ν.round) → BitPointer
abbrev TerminalMatchingPointer (ν : Step k) (s : Schedule k) (M : ℕ) :=
  ↥(roundPartition (M := M) s ν).matchings → BitPointer

def weighted (T : TerminalSymbolicState M ν.round (s.B M ν.round))
    (divides : s.B M ν.next ∣ s.B M ν.round)
    (grid : TerminalGridPointer ν a T) (matching : TerminalMatchingPointer ν s M) :
    TerminalSymbolicState M ν.next (s.B M ν.next) :=
  let P := roundPartition (M := M) s ν
  let raw := weightedRawShape T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next)
  { shape := raw.reduce
    width_pos := s.B_pos M ν.next
    multiplier := fun b row =>
      let d := weightedRawBucket (raw.liftBucket b)
      let b' : T.shape.Bucket := ⟨d.1.1, d.2.1⟩
      let r := originalRow (show raw.Row (raw.liftBucket b).1 from row)
      let factor := (rowGroupAt T.shape (a ν.round) (s.B M ν.round) d.1.1 r).elim none
        (fun g => TerminalMonomial.single (grid ⟨b', g.1⟩))
      (T.multiplier b' r).mul factor
    column := fun b y =>
      let source := weightedTableRecipe T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next) divides (raw.liftBucket b) y
      T.column source.1 source.2.2
    weight := fun b y =>
      let source := weightedTableRecipe T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next) divides (raw.liftBucket b) y
      (P.matchingAt source.2).map (fun c => [matching c]) }

theorem intBit_word {n : ℕ} (x : def_bits n) (i : Fin n) :
    intBit (BitString.equivFin n x).val i = if x i then 1 else 0 := by
  have h := BitString.equivFin_symm_apply (BitString.equivFin n x) i
  rw [Equiv.symm_apply_apply] at h
  simp only [intBit, ← h]

theorem eval_weighted {n : ℕ} (T : TerminalSymbolicState M ν.round (s.B M ν.round))
    (divides : s.B M ν.next ∣ s.B M ν.round)
    (grid : TerminalGridPointer ν a T) (matching : TerminalMatchingPointer ν s M)
    (i j : Fin n) (literal : Fin k → Fin m → Fin M → BitPointer) (read : PointerRead)
    (W : Weights T.shape (a ν.round) (roundPartition (M := M) s ν) n)
    (hGrid : ∀ g, intBit (W.grid g).val i = (TerminalMonomial.single (grid g)).value read)
    (hMatch : ∀ c, intBit (W.matching c).val j = (TerminalMonomial.single (matching c)).value read) :
    (weighted ν a T divides grid matching).eval literal read =
      weightedChildUsing ν a (T.eval literal read) (roundPartition (M := M) s ν) (s.B_pos M ν.next)
        divides W i j := by
  unfold eval weighted weightedChildUsing State.reduce
  congr
  · funext b row
    rw [TerminalMonomial.value_mul]
    congr 1
    generalize h : rowGroupAt T.shape (a ν.round) (s.B M ν.round)
      (weightedRawBucket ((weightedRawShape T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next)).liftBucket b)).1.1
      (originalRow row) = opt
    cases opt with
    | none => simp [intBit]
    | some g => exact (hGrid _).symm
  · funext q b y addr
    have hNot : q.val ≠ ν.round := by
      intro h
      have hAfter := q.property
      have he := congrArg (fun i : Fin k => i.val) h
      change q.val.val = ν.round.val at he
      change ν.round.val + 1 ≤ q.val.val at hAfter
      omega
    have hRem : (ν.remaining q).val = q.val := rfl
    by_cases hq : q.val = ν.next
    · have hNext : ν.next ≠ ν.round := fun he => hNot (hq.trans he)
      simp only [table, hRem, hq, hNext, ite_true, ite_false, TerminalMonomial.value_mul]
      congr 1
      unfold Weights.cellWeight
      generalize h : (roundPartition (M := M) s ν).matchingAt
        (weightedTableRecipe T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next) divides
          ((weightedRawShape T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next)).liftBucket b) y).2 = opt
      cases opt with
      | none => simp [intBit]
      | some c => exact (hMatch c).symm
    · simp only [table, hRem, hNot, hq, ite_false]

end TerminalSymbolicState

end Obfuscation.FE1

end
