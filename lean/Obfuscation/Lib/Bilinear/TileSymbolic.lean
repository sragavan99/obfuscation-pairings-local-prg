module

public import Obfuscation.Defs.Bilinear.TileReadout
public import Obfuscation.Defs.Bilinear.Children
public import Obfuscation.Defs.Bilinear.Rebucket
public import Obfuscation.Lib.Bilinear.PartitionStructure

/-!
Outside Lean: Mathlib's products over finite types and lists (`Fintype.prod_equiv`,
`List.prod_ofFn`, `List.prod_append`, `Finset.prod_attach`, `Finset.sum_sort`), and Lean's
finite ordinal and list operations.

Checks the public labels of the initial and subtraction states and the readout words for
multipliers, direct cells, and private sums.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

abbrev TileArrayIndex (k M m : ℕ) := Fin k × Fin m × Fin M

namespace TileArrayIndex

variable {k M m : ℕ}

def code (p : TileArrayIndex k M m) : TileEntry := (p.1.val, p.2.1.val, p.2.2.val)

theorem code_valid (p : TileArrayIndex k M m) : p.code.Valid k M m := ⟨p.1.isLt, p.2.1.isLt, p.2.2.isLt⟩

theorem code_value (X : Arrays k M m) (p : TileArrayIndex k M m) :
    TileEntry.value X p.code = X p.1 p.2.1 p.2.2 := by
  unfold TileEntry.value
  exact dite_eq_left p.code_valid

end TileArrayIndex

def tileWordValue {k M m : ℕ} (X : Arrays k M m) (word : List (TileArrayIndex k M m)) : ℤ :=
  (word.map fun p => X p.1 p.2.1 p.2.2).prod

theorem tileWordValue_code {k M m : ℕ} (X : Arrays k M m) (word : List (TileArrayIndex k M m)) :
    ((word.map TileArrayIndex.code).map (TileEntry.value X)).prod = tileWordValue X word := by
  simp only [List.map_map, Function.comp_def, TileArrayIndex.code_value, tileWordValue]

theorem tileWordValue_append {k M m : ℕ} (X : Arrays k M m) (l r : List (TileArrayIndex k M m)) :
    tileWordValue X (l ++ r) = tileWordValue X l * tileWordValue X r := by
  simp only [tileWordValue, List.map_append, List.prod_append]

/-- Public column labels and the earlier array entries in each multiplier. -/
structure TileSymbolicState {k : ℕ} (M m : ℕ) (ν : Fin k) (B : ℕ) where
  shape : Shape M
  width_pos : 0 < B
  multiplier : ∀ b : shape.Bucket, shape.Row b.1 → List (TileArrayIndex k M m)
  multiplierLength : ∀ b i, (multiplier b i).length = ν.val
  column : shape.Bucket → Fin B → Fin M

namespace TileSymbolicState

variable {k M m B B' : ℕ} {ν : Fin k}

def eval (T : TileSymbolicState M m ν B) (X : Arrays k M m) : State M m ν B where
  shape := T.shape
  width_pos := T.width_pos
  multiplier b i := tileWordValue X (T.multiplier b i)
  table q b y a := X q.val a (T.column b y)

def root (hk : 0 < k) (hM : 0 < M) (hB : 0 < B) : TileSymbolicState M m (firstRound hk) B :=
  let dummy : Arrays k M m := fun _ _ _ => 0
  { shape := (State.root hk hM dummy).rebucketShape B
    width_pos := hB
    multiplier := fun _ _ => []
    multiplierLength := fun _ _ => rfl
    column := fun b y => rebucketColumn hB b.2.modNat y }

theorem eval_root (hk : 0 < k) (hM : 0 < M) (hB : 0 < B) (X : Arrays k M m) :
    (root hk hM hB).eval X = (State.root hk hM X).rebucket hB := rfl

def cross (τ : Step k) (a : Addresses k M m) (T : TileSymbolicState M m τ.round B)
    (P : Partition B) (hB' : 0 < B') : TileSymbolicState M m τ.next B' :=
  let raw := crossRawShape T.shape (a τ.round) P B'
  { shape := raw.reduce
    width_pos := hB'
    multiplier := fun b i =>
      let b₀ := raw.liftBucket b
      let d := crossRawBucket b₀
      let j := originalRow i
      let b' : T.shape.Bucket := ⟨d.1.1, d.2.1⟩
      T.multiplier b' j ++ [(τ.round, a τ.round j.val, T.column b' d.2.2.1)]
    multiplierLength := by
      intro b i
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      let d := crossRawBucket (raw.liftBucket b)
      let j := originalRow (buckets := fun h => T.shape.buckets h.1 * crossBucketsPerOriginal P B' h.2)
        (show raw.Row (raw.liftBucket b).1 from i)
      let b' : T.shape.Bucket := ⟨d.1.1, d.2.1⟩
      exact congrArg (· + 1) (T.multiplierLength b' j)
    column := fun b y =>
      let source := crossTableRecipe T.shape (a τ.round) P B' (raw.liftBucket b) y
      T.column source.1 source.2 }

theorem eval_cross (τ : Step k) (a : Addresses k M m) (T : TileSymbolicState M m τ.round B)
    (P : Partition B) (hB' : 0 < B') (X : Arrays k M m) :
    (T.cross τ a P hB').eval X = crossChildUsing τ a (T.eval X) P hB' := by
  unfold eval cross crossChildUsing State.reduce
  congr
  funext b i
  rw [tileWordValue_append]
  simp [tileWordValue]
  rfl

def remainingEquiv (ν : Fin k) : Fin (k - ν.val) ≃ Remaining ν where
  toFun i := ⟨⟨ν.val + i.val, by have := i.isLt; omega⟩, by change ν.val ≤ ν.val + i.val; omega⟩
  invFun q := ⟨q.val.val - ν.val, by
    have hq := q.val.isLt
    have hν : ν.val ≤ q.val.val := q.property
    omega⟩
  left_inv i := by
    apply Fin.ext
    change ν.val + i.val - ν.val = i.val
    omega
  right_inv q := by
    apply Subtype.ext
    apply Fin.ext
    change ν.val + (q.val.val - ν.val) = q.val.val
    have hν : ν.val ≤ q.val.val := q.property
    omega

def remainingWord (ν : Fin k) (addr : Fin k → Fin m) (col : Fin M) : List (TileArrayIndex k M m) :=
  List.ofFn fun i : Fin (k - ν.val) =>
    let q := (remainingEquiv ν i).val
    (q, addr q, col)

private theorem remainingWord_length (v : Fin k) (addr : Fin k → Fin m) (col : Fin M) :
    (remainingWord v addr col).length = k - v.val := List.length_ofFn

private theorem remainingWord_value (v : Fin k) (addr : Fin k → Fin m) (col : Fin M) (X : Arrays k M m) :
    tileWordValue X (remainingWord v addr col) = ∏ q : Remaining v, X q.val (addr q.val) col := by
  simp only [tileWordValue, remainingWord, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  exact Fintype.prod_equiv (remainingEquiv v) _ _ fun _ => rfl

def cellWord (T : TileSymbolicState M m ν B) (a : Addresses k M m) (c : T.shape.Cell B) :
    List (TileArrayIndex k M m) :=
  T.multiplier c.bucket c.row ++ remainingWord ν (fun q => a q c.row.val) (T.column c.bucket c.column)

theorem cellWord_length (T : TileSymbolicState M m ν B) (a : Addresses k M m) (c : T.shape.Cell B) :
    (T.cellWord a c).length = k := by
  simp only [cellWord, List.length_append, T.multiplierLength, remainingWord_length]
  omega

theorem cellWord_value (T : TileSymbolicState M m ν B) (a : Addresses k M m) (c : T.shape.Cell B)
    (X : Arrays k M m) : tileWordValue X (T.cellWord a c) = (T.eval X).value a c := by
  rw [cellWord, tileWordValue_append, remainingWord_value]
  rfl

def remainderWord (τ : Step k) (T : TileSymbolicState M m τ.round B) (a : Addresses k M m)
    (g : Grid T.shape (a τ.round) B) (x y : Fin B) : List (TileArrayIndex k M m) :=
  let i := g.group.row x
  T.multiplier g.bucket i ++ remainingWord τ.next (fun q => a q i.val) (T.column g.bucket y)

theorem remainderWord_length (τ : Step k) (T : TileSymbolicState M m τ.round B) (a : Addresses k M m)
    (g : Grid T.shape (a τ.round) B) (x y : Fin B) : (T.remainderWord τ a g x y).length ≤ k := by
  simp only [remainderWord, List.length_append, T.multiplierLength, remainingWord_length]
  have hNext : τ.next.val = τ.round.val + 1 := rfl
  omega

theorem remainderWord_value (τ : Step k) (T : TileSymbolicState M m τ.round B) (a : Addresses k M m)
    (g : Grid T.shape (a τ.round) B) (x y : Fin B) (X : Arrays k M m) :
    tileWordValue X (T.remainderWord τ a g x y) = remainder (T.eval X) a g x y := by
  rw [remainderWord, tileWordValue_append, remainingWord_value]
  rfl

end TileSymbolicState

end Obfuscation.Bilinear

end
