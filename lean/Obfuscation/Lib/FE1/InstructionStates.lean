module

public import Obfuscation.Lib.FE1.InstructionProducts
import Mathlib.Algebra.Group.Nat.Defs

/-!
Checks the bounds on the number of factors carried through the root,
cross, and weighted states of def:instruction-list.
Outside Lean: Mathlib's finite sum and product identities and natural
number arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib

abbrev PointerRead := BitPointer → Bool

/-- States for all readouts share their shape and differ only in the integer entries. -/
structure ProbeState (k M m : ℕ) (round : Fin k) (width : ℕ) where
  shape : Shape M
  width_pos : 0 < width
  multiplier : ∀ b : shape.Bucket, shape.Row b.1 → PointerRead → ℤ
  table : Remaining round → shape.Bucket → Fin width → Fin m → PointerRead → ℤ

namespace ProbeState

variable {k M m w roots n : ℕ} {round : Fin k} (S : ProbeState k M m round w)

def eval (read : PointerRead) : State M m round w :=
  ⟨S.shape, S.width_pos, fun b i => S.multiplier b i read, fun q b y a => S.table q b y a read⟩

def Products (candidates : List BitPointer) : Prop :=
  (∀ b i, ProbeProduct candidates (round.val * (round.val + 1)) (S.multiplier b i)) ∧
  (∀ q b y a, ProbeProduct candidates (round.val + 1) (S.table q b y a))

def root (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (literals : RootLiterals k M m roots) (i : Fin roots) :
    ProbeState k M m (firstRound hk) (s.B M (firstRound hk)) :=
  let seed := (State.root hk hM (DescentPlan.probeArrays literals (fun _ => false) i)).rebucket
    (s.B_pos M (firstRound hk))
  { shape := seed.shape
    width_pos := seed.width_pos
    multiplier := fun b j read => ((State.root hk hM (DescentPlan.probeArrays literals read i)).rebucket
      (s.B_pos M (firstRound hk))).multiplier b j
    table := fun q b y a read => ((State.root hk hM (DescentPlan.probeArrays literals read i)).rebucket
      (s.B_pos M (firstRound hk))).table q b y a }

theorem eval_root (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (literals : RootLiterals k M m roots) (i : Fin roots) (read : PointerRead) :
    (root s hk hM literals i).eval read = (State.root hk hM (DescentPlan.probeArrays literals read i)).rebucket
      (s.B_pos M (firstRound hk)) := rfl

theorem products_root (s : Schedule k) (hk : 0 < k) (hM : 0 < M) {candidates : List BitPointer}
    (literals : RootLiterals k M m roots) (hLiterals : ∀ i q a j, literals i q a j ∈ candidates)
    (i : Fin roots) :
    (root s hk hM literals i).Products candidates := by
  constructor
  · intro b j
    exact ProbeProduct.one
  · intro q b y a
    exact ProbeProduct.bit (hLiterals i q.val a (rebucketColumn (s.B_pos M (firstRound hk)) b.2.modNat y))

variable {s : Schedule k} (ν : Step k) (a : Addresses k M m)

def cross (S : ProbeState k M m ν.round (s.B M ν.round)) :
    ProbeState k M m ν.next (s.B M ν.next) :=
  let target := crossChild s ν a (S.eval fun _ => false)
  { shape := target.shape
    width_pos := target.width_pos
    multiplier := fun b i read => (crossChild s ν a (S.eval read)).multiplier b i
    table := fun q b y j read => (crossChild s ν a (S.eval read)).table q b y j }

theorem eval_cross (S : ProbeState k M m ν.round (s.B M ν.round)) (read : PointerRead) :
    (cross ν a S).eval read = crossChild s ν a (S.eval read) := rfl

theorem products_cross (S : ProbeState k M m ν.round (s.B M ν.round))
    {candidates : List BitPointer} (hS : S.Products candidates) :
    (cross ν a S).Products candidates := by
  constructor
  · intro b i
    let raw := crossRawShape S.shape (a ν.round) (roundPartition (M := M) s ν) (s.B M ν.next)
    let d := crossRawBucket (addr := a ν.round) (raw.liftBucket b)
    let parent : S.shape.Bucket := ⟨d.1.1, d.2.1⟩
    let row := originalRow (show raw.Row (raw.liftBucket b).1 from i)
    have hMul := hS.1 parent row
    have hTable := hS.2 ⟨ν.round, le_rfl⟩ parent d.2.2.1 (a ν.round row.val)
    have hDegree : ν.round.val * (ν.round.val + 1) + (ν.round.val + 1) ≤
        ν.next.val * (ν.next.val + 1) := by
      change _ ≤ (ν.round.val + 1) * (ν.round.val + 1 + 1)
      nlinarith
    exact (hMul.mul hTable).mono hDegree
  · intro q b y j
    let raw := crossRawShape S.shape (a ν.round) (roundPartition (M := M) s ν) (s.B M ν.next)
    let source := crossTableRecipe S.shape (a ν.round) (roundPartition (M := M) s ν)
      (s.B M ν.next) (raw.liftBucket b) y
    exact (hS.2 (ν.remaining q) source.1 source.2 j).mono (by
      change ν.round.val + 1 ≤ ν.round.val + 1 + 1
      omega)

def weighted (S : ProbeState k M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (W : PointerRead → WeightInvocation s ν a S.shape n) (gridBit matchingBit : Fin n) :
    ProbeState k M m ν.next (s.B M ν.next) :=
  let target := weightedChild s ν a (S.eval fun _ => false) hdiv (W fun _ => false) gridBit matchingBit
  { shape := target.shape
    width_pos := target.width_pos
    multiplier := fun b i read => (weightedChild s ν a (S.eval read) hdiv (W read) gridBit matchingBit).multiplier b i
    table := fun q b y j read => (weightedChild s ν a (S.eval read) hdiv
      (W read) gridBit matchingBit).table q b y j }

theorem eval_weighted (S : ProbeState k M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (W : PointerRead → WeightInvocation s ν a S.shape n) (gridBit matchingBit : Fin n) (read : PointerRead) :
    (weighted ν a S hdiv W gridBit matchingBit).eval read =
      weightedChild s ν a (S.eval read) hdiv (W read) gridBit matchingBit := rfl

theorem products_weighted (S : ProbeState k M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) {candidates : List BitPointer}
    (W : PointerRead → WeightInvocation s ν a S.shape n) (gridBit matchingBit : Fin n)
    (hGrid : ∀ g, ProbeProduct candidates 1 (fun read => intBit ((W read).grid g).val gridBit))
    (hMatching : ∀ m, ProbeProduct candidates 1 (fun read => intBit ((W read).matching m).val matchingBit))
    (hS : S.Products candidates) :
    (weighted ν a S hdiv W gridBit matchingBit).Products candidates := by
  constructor
  · intro b i
    let raw := weightedRawShape S.shape (a ν.round) (s.B M ν.round) (s.B M ν.next)
    let d := weightedRawBucket (addr := a ν.round) (raw.liftBucket b)
    let parent : S.shape.Bucket := ⟨d.1.1, d.2.1⟩
    let row := originalRow (show raw.Row (raw.liftBucket b).1 from i)
    let group := rowGroupAt S.shape (a ν.round) (s.B M ν.round) d.1.1 row
    have hWeight : ProbeProduct candidates 1 (fun read => intBit
        (group.elim 0 fun g => (W read).grid ⟨parent, g.1⟩ |>.val) gridBit) := by
      cases hg : group with
      | none => simp only [Option.elim_none, intBit, Nat.zero_testBit, Bool.false_eq_true, ite_false]
                exact ProbeProduct.zero
      | some g => simpa only [hg, Option.elim_some] using hGrid ⟨parent, g.1⟩
    have hDegree : ν.round.val * (ν.round.val + 1) + 1 ≤ ν.next.val * (ν.next.val + 1) := by
      change _ ≤ (ν.round.val + 1) * (ν.round.val + 1 + 1)
      nlinarith
    exact ((hS.1 parent row).mul hWeight).mono hDegree
  · intro q b y j
    let P := roundPartition (M := M) s ν
    let raw := weightedRawShape S.shape (a ν.round) (s.B M ν.round) (s.B M ν.next)
    let source := weightedTableRecipe S.shape (a ν.round) (s.B M ν.round) (s.B M ν.next)
      hdiv (raw.liftBucket b) y
    have hBase := hS.2 (ν.remaining q) source.1 source.2.2 j
    have hEq : (weighted ν a S hdiv W gridBit matchingBit).table q b y j =
        fun read =>
          let x := S.table (ν.remaining q) source.1 source.2.2 j read
          if q.val = ν.next then x * intBit ((W read).cellWeight source.2) matchingBit else x := rfl
    rw [hEq]
    by_cases hq : q.val = ν.next
    · simp only [hq, ite_true]
      have hWeight : ProbeProduct candidates 1 (fun read => intBit ((W read).cellWeight source.2) matchingBit) := by
        change ProbeProduct candidates 1 (fun read =>
          intBit ((P.matchingAt source.2).elim 0 fun m => ((W read).matching m).val) matchingBit)
        cases he : P.matchingAt source.2 with
        | none => simp only [Option.elim_none, intBit, Nat.zero_testBit, Bool.false_eq_true, ite_false]
                  exact ProbeProduct.zero
        | some m => simpa only [he, Option.elim_some] using hMatching m
      exact hBase.mul hWeight
    · simp only [hq, ite_false]
      exact hBase.mono (by change ν.round.val + 1 ≤ ν.round.val + 1 + 1; omega)

theorem products_value {candidates : List BitPointer} (hS : S.Products candidates)
    (addresses : Addresses k M m) (c : S.shape.Cell w) :
    ProbeProduct candidates (4 * (k + 1) ^ 2) (fun read => (S.eval read).value addresses c) := by
  let factors := fun (q : Remaining round) => S.table q c.bucket c.column (addresses q.val c.row.val)
  have hProd := ProbeProduct.prod Finset.univ factors (fun _ => round.val + 1)
    (fun q _ => hS.2 q c.bucket c.column (addresses q.val c.row.val))
  apply ((hS.1 c.bucket c.row).mul hProd).mono
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  have hCount : Fintype.card (Remaining round) ≤ k := by
    simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective
      (fun q : Remaining round => q.val) Subtype.val_injective)
  have hRound : round.val + 1 ≤ k := round.isLt
  have hMu := Nat.mul_le_mul round.isLt.le hRound
  have hT := Nat.mul_le_mul hCount hRound
  nlinarith

end ProbeState

end Obfuscation.FE1

end
