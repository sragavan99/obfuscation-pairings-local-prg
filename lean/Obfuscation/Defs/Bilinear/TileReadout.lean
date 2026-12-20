module

public import Obfuscation.Defs.Bilinear.State
public import Mathlib.Data.Matrix.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
Provenance: new-here — `cor:tile`.

The first list starts at 1 and then enumerates each array in round, address,
column order. The second list is specified by finite sums of finite products
of array entries. A sparse matrix code carries the indices of both lists and
the signed integer coefficient. The input code carries the dimension M in
unary and the address count and addresses in binary. The existence statement
uses a procedure that reads these public data at fixed k.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Cslib.Encoding

/-- Public input in width, address count and flat address table order. -/
abbrev TileInput := ℕ × ℕ × List ℕ

def tileInput {k M m : ℕ} (a : Addresses k M m) : TileInput :=
  (M, m, (List.finRange k).flatMap fun q => List.ofFn (fun i : Fin M => (a q i).val))

def tileInputEncoding : TileInput ↪ List Bool :=
  encProd Turing.MultiTapeTM.encUnary (encProd encNat (encList encNat))

/-- Array entry address in round, address and column order. -/
abbrev TileEntry := ℕ × ℕ × ℕ

/-- One second-list entry is a sum of products of array entries. -/
abbrev TileSum := List (List TileEntry)

abbrev TileMatrixCode := List (ℕ × ℕ × ℤ)

/-- Second-list expressions and matrices in lexicographic output-cell order. -/
abbrev TileOutput := List TileSum × List TileMatrixCode

def tileOutputEncoding : TileOutput ↪ List Bool :=
  let entry := encProd encNat (encProd encNat encNat)
  let term := encProd encNat (encProd encNat Turing.MultiTapeTM.encIntBin)
  encProd (encList (encList (encList entry))) (encList (encList term))

def tileFirstList {k M m : ℕ} (X : Arrays k M m) : List ℤ :=
  1 :: (List.finRange k).flatMap fun q =>
    (List.finRange m).flatMap fun a => List.ofFn (X q a)

abbrev TileEntry.Valid (k M m : ℕ) (p : TileEntry) : Prop :=
  p.1 < k ∧ p.2.1 < m ∧ p.2.2 < M

def TileEntry.value {k M m : ℕ} (X : Arrays k M m) (p : TileEntry) : ℤ :=
  if h : p.Valid k M m then
    X ⟨p.1, h.1⟩ ⟨p.2.1, h.2.1⟩ ⟨p.2.2, h.2.2⟩
  else 0

def TileOutput.Valid (k M m : ℕ) (out : TileOutput) : Prop :=
  (∀ s ∈ out.1, s.length ≤ M ∧ ∀ prod ∈ s, prod.length ≤ k ∧
    ∀ p ∈ prod, p.Valid k M m) ∧
  out.2.length = M ^ 2 ∧
  ∀ terms ∈ out.2, ∀ t ∈ terms, t.1 < 1 + k * m * M ∧ t.2.1 < out.1.length

def tileSecondList {k M m : ℕ} (X : Arrays k M m) (out : TileOutput) : List ℤ :=
  out.1.map (fun s => (s.map (fun p => (p.map (TileEntry.value X)).prod)).sum)

/-- Duplicate sparse entries contribute additively to their common matrix coefficient. -/
def tileMatrix {M n₁ n₂ : ℕ} (out : TileOutput) (i j : Fin M) :
    Matrix (Fin n₁) (Fin n₂) ℤ :=
  fun x y =>
    let terms := (out.2)[i.val * M + j.val]?.getD []
    ((terms.filter (fun t => t.1 == x.val && t.2.1 == y.val)).map (fun t => t.2.2)).sum

end Obfuscation.Bilinear

end
