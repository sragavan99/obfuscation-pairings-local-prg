/-
Adapted from the TCSlib modules `TCSlib.Cryptography.Pairing.MatrixDH.Defs`
and `TCSlib.Cryptography.Pairing.MatrixDH.Linear`.
Copyright (c) 2026 TCSlib contributors. Licensed under Apache-2.0.
-/

module

public import Obfuscation.Defs.Indist
public import Obfuscation.Defs.Pairing
public import Cslib.Probability.PMF
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability
open scoped NNReal

/-- The source groups are the two sides in the one-sided assumptions. -/
inductive SourceSide where
  | one
  | two
  deriving DecidableEq

/-- View a source side as one of the three groups of a pairing. -/
def SourceSide.groupSide : SourceSide → PairingSide
  | .one => .one
  | .two => .two

/-- Number of bits used by a row-major matrix of fixed-width entries. -/
abbrev groupMatrixLength (F : def_pairing) (κ : ℕ) (s : PairingSide) (l d : ℕ) : ℕ :=
  l * d * F.elementLength s κ

/-- Serialize a matrix row by row, giving each encoded group element a block of known width. -/
def encodeGroupMatrix (F : def_pairing) (κ : ℕ) (s : PairingSide) (Γ : F.Desc κ)
    {l d : ℕ} (M : Matrix (Fin l) (Fin d) (F.Carrier s κ Γ)) :
    def_bits (groupMatrixLength F κ s l d) :=
  fun wire =>
    let (entry, bit) := finProdFinEquiv.symm wire
    let (row, col) := finProdFinEquiv.symm entry
    F.encode s κ Γ (M row col) bit

theorem encodeGroupMatrix_injective (F : def_pairing) (κ : ℕ) (s : PairingSide) (Γ : F.Desc κ)
    (l d : ℕ) :
    Function.Injective (encodeGroupMatrix F κ s Γ (l := l) (d := d)) := by
  intro A B h
  funext i j
  apply (F.format κ).encode_injective
  funext bit
  simpa only [encodeGroupMatrix, Equiv.symm_apply_apply] using
    congrFun h (finProdFinEquiv (finProdFinEquiv (i, j), bit))

/-- Count the description, base matrix and response matrix in one source. -/
def mddhLength (F : def_pairing) (κ : ℕ) (s : SourceSide) (k l d : ℕ) : ℕ :=
  F.descriptionLength κ +
    (groupMatrixLength F κ s.groupSide l k + groupMatrixLength F κ s.groupSide l d)

/-- Count the description and the two copies of each matrix in the two sources. -/
def bilateralLength (F : def_pairing) (κ k l d : ℕ) : ℕ :=
  F.descriptionLength κ +
    ((groupMatrixLength F κ .one l k + groupMatrixLength F κ .two l k) +
      (groupMatrixLength F κ .one l d + groupMatrixLength F κ .two l d))

/-- A challenge before applying the generator embeddings. The field depends on the description. -/
structure MDDHChallenge (F : def_pairing) (κ k l d : ℕ) where
  desc : F.Desc κ
  matrix : Matrix (Fin l) (Fin k) (F.Scalar κ desc)
  response : Matrix (Fin l) (Fin d) (F.Scalar κ desc)

/-- Serialize the one-sided MDDH challenge in the specified source. -/
def encodeMDDHChallenge (F : def_pairing) (κ : ℕ) (s : SourceSide) (k l d : ℕ)
    (X : MDDHChallenge F κ k l d) : def_bits (mddhLength F κ s k l d) :=
  bitsAppend (F.encodeDesc κ X.desc)
    (bitsAppend
      (encodeGroupMatrix F κ s.groupSide X.desc (def_bracket F s.groupSide κ X.desc X.matrix))
      (encodeGroupMatrix F κ s.groupSide X.desc (def_bracket F s.groupSide κ X.desc X.response)))

/-- Serialize the bilateral challenge using the same scalar matrix and response in both sources. -/
def encodeBilateralChallenge (F : def_pairing) (κ k l d : ℕ) (X : MDDHChallenge F κ k l d) :
    def_bits (bilateralLength F κ k l d) :=
  bitsAppend (F.encodeDesc κ X.desc) (bitsAppend
    (bitsAppend
      (encodeGroupMatrix F κ .one X.desc (def_bracket F .one κ X.desc X.matrix))
      (encodeGroupMatrix F κ .two X.desc (def_bracket F .two κ X.desc X.matrix)))
    (bitsAppend
      (encodeGroupMatrix F κ .one X.desc (def_bracket F .one κ X.desc X.response))
      (encodeGroupMatrix F κ .two X.desc (def_bracket F .two κ X.desc X.response))))

theorem bracketElement_injective (F : def_pairing) (s : PairingSide) (κ : ℕ) (Γ : F.Desc κ) :
    Function.Injective (bracketElement F s κ Γ) := by
  cases s
  · exact F.family.G₀.smul_generator_injective (F.publicDesc κ Γ)
  · exact F.family.G₁.toFamily.smul_generator_injective (F.publicDesc κ Γ)
  · exact F.family.GT.toFamily.smul_generator_injective (F.publicDesc κ Γ)

theorem def_bracket_injective (F : def_pairing) (s : PairingSide) (κ : ℕ) (Γ : F.Desc κ)
    {ι ι' : Type} :
    Function.Injective (def_bracket F s κ Γ (ι := ι) (ι' := ι')) := by
  intro A B h
  funext i j
  exact bracketElement_injective F s κ Γ (congrFun (congrFun h i) j)

private theorem appendFields_eq {n m : ℕ} {u u' : def_bits n} {v v' : def_bits m}
    (h : bitsAppend u v = bitsAppend u' v') : u = u' ∧ v = v' :=
  Prod.mk.inj ((Fin.appendEquiv n m).injective h)

theorem encodeMDDHChallenge_injective (F : def_pairing) (κ : ℕ) (s : SourceSide) (k l d : ℕ) :
    Function.Injective (encodeMDDHChallenge F κ s k l d) := by
  intro X Y h
  rcases X with ⟨Γ, M, R⟩
  rcases Y with ⟨Γ', M', R'⟩
  obtain ⟨hDesc, hMat⟩ := appendFields_eq h
  have e : Γ = Γ' := (F.format κ).encodeDesc_injective hDesc
  subst Γ'
  obtain ⟨hBase, hResponse⟩ := appendFields_eq hMat
  have eM : M = M' := def_bracket_injective F _ κ Γ
    (encodeGroupMatrix_injective F κ _ Γ _ _ hBase)
  have eR : R = R' := def_bracket_injective F _ κ Γ
    (encodeGroupMatrix_injective F κ _ Γ _ _ hResponse)
  subst M'
  subst R'
  rfl

theorem encodeBilateralChallenge_injective (F : def_pairing) (κ k l d : ℕ) :
    Function.Injective (encodeBilateralChallenge F κ k l d) := by
  intro X Y h
  rcases X with ⟨Γ, M, R⟩
  rcases Y with ⟨Γ', M', R'⟩
  obtain ⟨hDesc, hMat⟩ := appendFields_eq h
  have e : Γ = Γ' := (F.format κ).encodeDesc_injective hDesc
  subst Γ'
  obtain ⟨hBase, hResponse⟩ := appendFields_eq hMat
  have eM : M = M' := def_bracket_injective F .one κ Γ
    (encodeGroupMatrix_injective F κ .one Γ _ _ (appendFields_eq hBase).1)
  have eR : R = R' := def_bracket_injective F .one κ Γ
    (encodeGroupMatrix_injective F κ .one Γ _ _ (appendFields_eq hResponse).1)
  subst M'
  subst R'
  rfl

/-- The diagonal-plus-ones matrix for structured k-Lin. -/
def klinMatrix {p k : ℕ} (diagonal : Fin k → ZMod p) : Matrix (Fin (k + 1)) (Fin k) (ZMod p) :=
  fun i j => if i.val = k then 1 else if i.val = j.val then diagonal j else 0

/-- In the real game multiply by an independent uniform matrix of coefficients. The ideal
response is an independent uniform matrix of the output shape. -/
def mddhResponse {p k l : ℕ} [NeZero p] (M : Matrix (Fin l) (Fin k) (ZMod p))
    (d : ℕ) (real : Bool) : PMF (Matrix (Fin l) (Fin d) (ZMod p)) :=
  if real then
    (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod p))).map (M * ·)
  else PMF.uniformOfFintype _

/-- Sample the public group description before drawing any matrices over its field. -/
def mddhSample (F : def_pairing) (κ k l d : ℕ)
    (base : (Γ : F.Desc κ) → PMF (Matrix (Fin l) (Fin k) (F.Scalar κ Γ)))
    (real : Bool) : PMF (MDDHChallenge F κ k l d) :=
  (F.setup κ).bind fun Γ => (base Γ).bind fun M =>
    (mddhResponse M d real).map fun R => ⟨Γ, M, R⟩

/-- Uniform base matrices in the scalar field of the sampled group. -/
def uniformMDDHBase (F : def_pairing) (κ k l : ℕ) (Γ : F.Desc κ) :
    PMF (Matrix (Fin l) (Fin k) (F.Scalar κ Γ)) :=
  PMF.uniformOfFintype _

/-- Structured k-Lin bases with independent uniform diagonal entries. -/
def klinBase (F : def_pairing) (κ k : ℕ) (Γ : F.Desc κ) :
    PMF (Matrix (Fin (k + 1)) (Fin k) (F.Scalar κ Γ)) :=
  (PMF.uniformOfFintype (Fin k → F.Scalar κ Γ)).map klinMatrix

/-- The uniform-matrix game in one source group. -/
def mddhLaw (F : def_pairing) (κ : ℕ) (s : SourceSide) (k l d : ℕ) (real : Bool) :
    BitLaw (mddhLength F κ s k l d) :=
  (mddhSample F κ k l d (uniformMDDHBase F κ k l) real).map
    (encodeMDDHChallenge F κ s k l d)

/-- The structured k-Lin game in one source group. -/
def klinLaw (F : def_pairing) (κ : ℕ) (s : SourceSide) (k : ℕ) (real : Bool) :
    BitLaw (mddhLength F κ s k (k + 1) 1) :=
  (mddhSample F κ k (k + 1) 1 (klinBase F κ k) real).map
    (encodeMDDHChallenge F κ s k (k + 1) 1)

/-- The uniform-matrix bilateral game. -/
def bilateralLaw (F : def_pairing) (κ k l d : ℕ) (real : Bool) :
    BitLaw (bilateralLength F κ k l d) :=
  (mddhSample F κ k l d (uniformMDDHBase F κ k l) real).map
    (encodeBilateralChallenge F κ k l d)

/-- The structured bilateral k-Lin game, which at dimension two is GJLS21's DLIN game. -/
def bilateralKLinLaw (F : def_pairing) (κ k : ℕ) (real : Bool) :
    BitLaw (bilateralLength F κ k (k + 1) 1) :=
  (mddhSample F κ k (k + 1) 1 (klinBase F κ k) real).map
    (encodeBilateralChallenge F κ k (k + 1) 1)

/-- Concrete security of the structured bilateral k-Lin game. -/
def bilateralKLinSecure (F : def_pairing) (κ k t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps (bilateralKLinLaw F κ k true) (bilateralKLinLaw F κ k false)

/-- circuit-size overhead for the structured-base change and the uniform width and column changes.

The challenge term covers the bilateral input even when the reduction starts at width `k + 1`.
Each matrix entry needs at most `k + 1` multiply-adds in a width change, and each unchanged
response column uses at most `k` more multiply-adds per row. The product counts these operations,
encoded zero and generator calls, and fixed-coin samples in both sources. Each scalar sample uses
the public order and a schoolbook product of a fixed `(2b + 1)`-bit word with a `b`-bit order. -/
def mddhReductionOverhead (F : def_pairing) (κ k l d : ℕ) : ℕ :=
  bilateralLength F κ k (max l (k + 1)) (max d 1) +
    128 * (l + 1) * (k + d + 2) ^ 2 *
      (F.gateBound κ + 1024 * (F.scalarLength κ + 1) ^ 2 + 1)

/-- Statistical slack in turning the structured base into a uniform matrix. -/
def structuredMDDHSlack (F : def_pairing) (κ k : ℕ) : ℝ≥0 :=
  ((2 * k + 1 : ℕ) : ℝ≥0) / (F.orderFloor κ : ℝ≥0)

/-- Statistical slack per column change, from the two rank events in the width lift. -/
def uniformMDDHSlack (F : def_pairing) (κ : ℕ) : ℝ≥0 :=
  2 / ((F.orderFloor κ : ℝ≥0) - 1)

/-- Budget for the two pairings and equality test distinguishing bilateral one-Lin.
An XNOR uses two NOTs, two ANDs and one OR, and the conjunction adds at most one
AND per target bit. At three units per gate with its incidences, one output port and its
incidence, and the bilateral challenge's input ports, this fits the stated charge. -/
def bilateralOneLinBudget (F : def_pairing) (κ : ℕ) : ℕ :=
  2 * F.gateBound κ + bilateralLength F κ 1 2 1 + 32 * (F.elementLength .target κ + 1)

end Obfuscation

end
