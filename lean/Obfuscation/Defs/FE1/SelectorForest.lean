module

public import Obfuscation.Defs.FE1.DescentReadout
public import Obfuscation.Defs.FE1.SelectorLists

/-!
Provenance: new-here — `def:selector` and `lem:selector-realization`.

The weighted children use the same `ForestAddress` and `WeightInvocation` types
as the generalized descent. The invocation number names a guess, payload
bit, output component and inner term, and both weights are canonical residues.
The public coefficient readout sums the named child cells along the matching.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ} {F : def_pairing} {κ : ℕ} {old next : F.Desc κ}

abbrev SelectorInvocation (F : def_pairing) (κ r : ℕ) :=
  SelectorGuess r × SelectorPayloadBit F κ × Fin 2 × Fin 2

abbrev SelectorNodeGrid (s : Schedule k) (ν : Step k) (a : Addresses k M m) (sh : Shape M) :=
  Grid sh (a ν.round) (s.B M ν.round)

abbrev SelectorNodeMatching (M : ℕ) (s : Schedule k) (ν : Step k) :=
  ↥(roundPartition (M := M) s ν).matchings

def selectorNodeGridOrder (s : Schedule k) (ν : Step k) (a : Addresses k M m) (sh : Shape M) :
    List (SelectorNodeGrid s ν a sh) :=
  gridOrder sh (a ν.round) (s.B M ν.round)

def selectorNodeMatchingOrder (M : ℕ) (s : Schedule k) (ν : Step k) :
    List (SelectorNodeMatching M s ν) :=
  (roundPartition (M := M) s ν).matchingOrder.attach.map fun C => ⟨C.val, by
    exact List.mem_toFinset.mpr C.property⟩

def selectorInvocationEquiv (F : def_pairing) (κ r : ℕ) :
    SelectorInvocation F κ r ≃ Fin (selectorInvocationCount (F.elementLength .one κ)
      (F.elementLength .two κ) r) :=
  let digits : SelectorGuess r ≃ Fin (digitBase r * digitBase r) := finProdFinEquiv
  let components : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let tail := ((Equiv.refl (SelectorPayloadBit F κ)).prodCongr components).trans finProdFinEquiv
  ((digits.prodCongr tail).trans finProdFinEquiv).trans (finCongr (by
    simp only [selectorInvocationCount, weightedInvocations, SelectorPayloadLength,
      selectorPayloadLength, pow_two]
    ac_rfl))

def selectorWeightInvocation (s : Schedule k) (ν : Step k) (a : Addresses k M m) (sh : Shape M)
    (tape : SelectorCoins F κ old next (s.r M ν) (SelectorNodeGrid s ν a sh)
      (SelectorNodeMatching M s ν))
    (hP : F.order κ next < 2 ^ pBits) (invocation : SelectorInvocation F κ (s.r M ν)) :
    WeightInvocation s ν a sh pBits := by
  letI : NeZero (F.order κ next) := ⟨by
    have h := (F.orderFloor_ge_two κ).trans (F.orderFloor_le κ next)
    omega⟩
  let (guess, bit, out, inner) := invocation
  exact
    { grid := fun g =>
        let weight := tape.matrix bit g guess.1 out inner
        ⟨weight.val, weight.val_lt.trans hP⟩
      matching := fun c =>
        let weight := tape.column bit c guess.2 inner
        ⟨weight.val, weight.val_lt.trans hP⟩ }

def selectorForestWeightInvocation (s : Schedule k) (ν : Step k) (a : Addresses k M m) (sh : Shape M)
    (active : 0 < privateSumCount s ν a sh)
    (tape : SelectorCoins F κ old next (s.r M ν) (SelectorNodeGrid s ν a sh)
      (SelectorNodeMatching M s ν)) (hP : F.order κ next < 2 ^ pBits)
    (invocation : Fin (invocationCount s a (selectorInvocationRule s M (F.elementLength .one κ)
      (F.elementLength .two κ)) ν sh)) : WeightInvocation s ν a sh pBits :=
  let slot := (selectorInvocationEquiv F κ (s.r M ν)).symm
    (Fin.cast (by
      simp [invocationCount, Nat.ne_of_gt active, selectorInvocationRule, weightedInvocationRule])
      invocation)
  selectorWeightInvocation s ν a sh tape hP slot

/-- Look up this node's local slots inside a concatenated successor list. -/
def selectorSegmentSlots {A : Type} {n : ℕ} (start : ℕ) (slots : List A) (i : Fin n) : Option A :=
  if i.val < start then none else slots[i.val - start]?

/-- Extend a matrix of the base descent lists by zero on all appended slots. -/
def selectorExtendCoefficient {a b n₁ n₂ : ℕ} (mat : Matrix (Fin a) (Fin b) ℤ) :
    Matrix (Fin n₁) (Fin n₂) ℤ :=
  fun i j => if h : i.val < a ∧ j.val < b then mat ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

/-- The inherited child-cell matrix sum for one of the two inner terms. -/
def selectorWeightedCoefficient {n₁ n₂ : ℕ} (F : def_pairing) (κ : ℕ)
    (s : Schedule k) (ν : Step k) (a : Addresses k M m) (sh : Shape M)
    (address : ForestAddress roots pBits) (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (lookup : ForestAddress roots pBits → List ℕ → Matrix (Fin n₁) (Fin n₂) ℤ)
    (slot : SelectorOutputSlot F κ (s.r M ν) (SelectorNodeGrid s ν a sh)
      (SelectorNodeMatching M s ν)) (inner : Fin 2) : Matrix (Fin n₁) (Fin n₂) ℤ :=
  let (pair, guess, bit, out) := slot
  let invocation := (selectorInvocationEquiv F κ (s.r M ν)) (guess, bit, out, inner)
  fun i j => ∑ s₁ : Fin pBits, ∑ s₂ : Fin pBits, (2 : ℤ) ^ (s₁.val + s₂.val) *
    (∑ cell ∈ pair.2.val, (weightedCell s ν a sh hdiv pair.1 cell).elim 0 fun target =>
      lookup (address.child (.weighted invocation.val s₁ s₂)) target.code i j)

def selectorNodePrivateSum (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (sh : Shape M) (S : State M m ν.round (s.B M ν.round)) (hShape : S.shape = sh)
    (pair : SelectorNodeGrid s ν a sh × SelectorNodeMatching M s ν) : ℤ :=
  let grid := cast (congrArg (fun shape => SelectorNodeGrid s ν a shape) hShape.symm) pair.1
  privateSum (ν := ν) S a grid pair.2.val

/-- The public integer column. Earlier and later fields are other nodes' extras and padding. -/
def selectorNodeColumn (F : def_pairing) (κ : ℕ) (s : Schedule k) (ν : Step k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots pBits))
    (address : ForestAddress roots pBits) (sh : Shape M) (hdiv : s.B M ν.next ∣ s.B M ν.round)
    (earlier₁ later₁ earlier₂ later₂ : ℕ)
    (slot : SelectorOutputSlot F κ (s.r M ν) (SelectorNodeGrid s ν (a address.root) sh)
      (SelectorNodeMatching M s ν)) :
    let t := address.level + 1
    let L := descentLevelLayout s shapes t
    let maps := descentLevelAddresses s a shapes t
    let grids := selectorNodeGridOrder s ν (a address.root) sh
    let matchings := selectorNodeMatchingOrder M s ν
    QuadForm ℤ (L.firstCount m + (earlier₁ + ((selectorLeftOrder F κ (s.r M ν) grids matchings).length + later₁)))
      (L.secondCount s maps + (earlier₂ + ((selectorRightOrder F κ (s.r M ν) grids matchings).length + later₂))) :=
  let t := address.level + 1
  let L := descentLevelLayout s shapes t
  let maps := descentLevelAddresses s a shapes t
  let grids := selectorNodeGridOrder s ν (a address.root) sh
  let matchings := selectorNodeMatchingOrder M s ν
  let read := fun addr code => selectorExtendCoefficient (descentLevelCoefficient s a shapes t addr code)
  let left := selectorSegmentSlots (L.firstCount m + earlier₁)
    (selectorLeftOrder F κ (s.r M ν) grids matchings)
  let right := selectorSegmentSlots (L.secondCount s maps + earlier₂)
    (selectorRightOrder F κ (s.r M ν) grids matchings)
  selectorColumn (selectorWeightedCoefficient F κ s ν (a address.root) sh address hdiv read slot)
    left right slot

/-- Issue one quadratic key per output component, in the public column order. -/
def selectorNodeKeys {G C : Type} {r u v : ℕ} {d : F.Desc κ}
    (msk : QuadMasterKey F κ d u v) (grids : List G) (matchings : List C)
    (form : SelectorOutputSlot F κ r G C → QuadForm ℤ u v) : List (QuadKeyColumn F κ d) :=
  let quad := def_quad_scheme F κ u v
  (selectorOutputOrder F κ r grids matchings).map fun slot => quad.key msk (fun i => form slot i)

end Obfuscation.FE1

end
