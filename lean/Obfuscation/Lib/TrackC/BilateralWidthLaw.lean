module

public import Obfuscation.Lib.TrackC.BilateralRank
public import Obfuscation.Lib.TrackC.QuadExactSampling
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public noncomputable section

namespace Obfuscation

open Cslib.Crypto Cslib.Probability
open scoped NNReal Matrix

/-- The fixed-coin tape for a common w-by-three multiplier. -/
abbrev WidthCoins (P : def_pairing) (κ w : ℕ) :=
  Fin w × Fin 3 → Fin (2 ^ (2 * P.scalarLength κ))

def widthCoinLaw (P : def_pairing) (κ w : ℕ) : PMF (WidthCoins P κ w) :=
  PMF.pi (fun _ : Fin w × Fin 3 => quadScalarCoinLaw (P.scalarLength κ))

@[expose] def widthCoinMatrix (P : def_pairing) (κ w : ℕ) (d : P.Desc κ) (coin : WidthCoins P κ w) :
    Matrix (Fin w) (Fin 3) (P.Scalar κ d) :=
  fun i j => quadScalarFromCoin (P.order κ d) (coin (i, j))

theorem widthCoinLaw_map (P : def_pairing) (κ w : ℕ) (d : P.Desc κ) :
    (widthCoinLaw P κ w).map (widthCoinMatrix P κ w d) = PMF.uniformOfFintype _ := by
  let e : ((Fin w × Fin 3) → P.Scalar κ d) ≃ Matrix (Fin w) (Fin 3) (P.Scalar κ d) :=
    Equiv.curry _ _ _
  unfold widthCoinLaw
  rw [show widthCoinMatrix P κ w d = e ∘
      (fun coin ij => quadScalarFromCoin (P.order κ d) (coin ij)) from rfl, ← PMF.map_comp,
    quadScalarCoinLaw_uniform_array _ _ (P.format κ |>.orderFits d).le,
    PMF.uniformOfFintype_map_equiv]

/-- In column serialization, the width change is a common left multiplication. -/
@[expose] def widthTransport {P : def_pairing} {κ w : ℕ} (X : MDDHChallenge P κ 2 3 1)
    (R : Matrix (Fin w) (Fin 3) (P.Scalar κ X.desc)) : MDDHChallenge P κ 2 w 1 :=
  ⟨X.desc, R * X.matrix, R * X.response⟩

def widthTransportLaw (P : def_pairing) (κ w : ℕ) (real : Bool) :
    PMF (MDDHChallenge P κ 2 w 1) :=
  (mddhSample P κ 2 3 1 (uniformMDDHBase P κ 2 3) real).bind fun X =>
    (PMF.uniformOfFintype _).map (widthTransport (w := w) X)

theorem widthTransportLaw_eq_coin_bind (P : def_pairing) (κ w : ℕ) (real : Bool) :
    widthTransportLaw P κ w real = (widthCoinLaw P κ w).bind fun coin =>
      (mddhSample P κ 2 3 1 (uniformMDDHBase P κ 2 3) real).map fun X =>
        widthTransport X (widthCoinMatrix P κ w X.desc coin) := by
  unfold widthTransportLaw
  simp only [PMF.map]
  rw [PMF.bind_comm]
  congr 1
  funext X
  rw [← widthCoinLaw_map P κ w X.desc, PMF.bind_map]
  rfl

private def splitColumns (K : Type) (w : ℕ) :
    Matrix (Fin w) (Fin 3) K ≃ (Matrix (Fin w) (Fin 2) K × Matrix (Fin w) (Fin 1) K) where
  toFun A := (A.submatrix id (Fin.castAdd 1), A.submatrix id (Fin.natAdd 2 : Fin 1 → Fin 3))
  invFun BC := fun i => Fin.append (BC.1 i) (BC.2 i)
  left_inv := by
    intro A
    ext i j
    cases j using Fin.addCases <;> simp
  right_inv := by
    rintro ⟨B, C⟩
    ext i j <;> simp [Matrix.submatrix]

private theorem uniformSplitColumns_bind (K : Type) [Field K] [Fintype K] (w : ℕ)
    {α : Type} (f : Matrix (Fin w) (Fin 2) K → Matrix (Fin w) (Fin 1) K → PMF α) :
    (PMF.uniformOfFintype _).bind
        (fun A => f ((splitColumns K w A).1) ((splitColumns K w A).2)) =
      (PMF.uniformOfFintype _).bind fun B => (PMF.uniformOfFintype _).bind (f B) := by
  rw [show (fun A => f ((splitColumns K w A).1) ((splitColumns K w A).2)) =
      (fun (BC : Matrix (Fin w) (Fin 2) K × Matrix (Fin w) (Fin 1) K) => f BC.1 BC.2)
        ∘ splitColumns K w from rfl,
    ← PMF.bind_map, PMF.uniformOfFintype_map_equiv, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

private def squareChallenge (P : def_pairing) (κ w : ℕ) (d : P.Desc κ) (real : Bool)
    (A : Matrix (Fin w) (Fin 3) (P.Scalar κ d))
    (S : Matrix (Fin 2) (Fin 1) (P.Scalar κ d)) : MDDHChallenge P κ 2 w 1 :=
  let BC := splitColumns (P.Scalar κ d) w A
  ⟨d, BC.1, if real then BC.1 * S else BC.2⟩

private theorem mddhSample_eq_square (P : def_pairing) (κ w : ℕ) (real : Bool) :
    mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) real =
      (P.setup κ).bind fun d =>
        (PMF.uniformOfFintype _).bind fun A =>
          (PMF.uniformOfFintype _).map (squareChallenge P κ w d real A) := by
  unfold mddhSample
  congr 1
  funext d
  unfold squareChallenge uniformMDDHBase
  rw [uniformSplitColumns_bind (P.Scalar κ d) w (fun B C =>
    (PMF.uniformOfFintype _).map fun S : Matrix (Fin 2) (Fin 1) (P.Scalar κ d) =>
      MDDHChallenge.mk d B (if real then B * S else C))]
  congr 1
  funext B
  cases real
  · simp only [mddhResponse, Bool.false_eq_true, ↓reduceIte]
    have h (C : Matrix (Fin w) (Fin 1) (P.Scalar κ d)) :
        (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 1) (P.Scalar κ d))).map
          (fun _ => MDDHChallenge.mk d B C) = PMF.pure (MDDHChallenge.mk d B C) :=
      PMF.map_const _ _
    simp_rw [h]
    rfl
  · simp [mddhResponse, PMF.map_comp, Function.comp_def]

private theorem widthTransport_squareChallenge (P : def_pairing) (κ w : ℕ) (d : P.Desc κ)
    (real : Bool) (A : Matrix (Fin 3) (Fin 3) (P.Scalar κ d))
    (S : Matrix (Fin 2) (Fin 1) (P.Scalar κ d)) (R : Matrix (Fin w) (Fin 3) (P.Scalar κ d)) :
    widthTransport (squareChallenge P κ 3 d real A S) R = squareChallenge P κ w d real (R * A) S := by
  have hsub {n : ℕ} (f : Fin n → Fin 3) :
      R * A.submatrix id f = (R * A).submatrix id f := by
    ext i j
    rfl
  cases real with
  | false =>
    change MDDHChallenge.mk d (R * A.submatrix id (Fin.castAdd 1))
      (R * A.submatrix id (Fin.natAdd 2 : Fin 1 → Fin 3)) = MDDHChallenge.mk d
      ((R * A).submatrix id (Fin.castAdd 1)) ((R * A).submatrix id (Fin.natAdd 2 : Fin 1 → Fin 3))
    rw [hsub, hsub]
  | true =>
    change MDDHChallenge.mk d (R * A.submatrix id (Fin.castAdd 1))
      (R * (A.submatrix id (Fin.castAdd 1) * S)) = MDDHChallenge.mk d
      ((R * A).submatrix id (Fin.castAdd 1)) (((R * A).submatrix id (Fin.castAdd 1)) * S)
    rw [← Matrix.mul_assoc, hsub]

private def rightMulEquiv {K : Type} [Field K] {w : ℕ}
    (A : Matrix (Fin 3) (Fin 3) K) (hA : A.det ≠ 0) :
    Matrix (Fin w) (Fin 3) K ≃ Matrix (Fin w) (Fin 3) K where
  toFun R := R * A
  invFun R := R * A⁻¹
  left_inv R := by
    change (R * A) * A⁻¹ = R
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  right_inv R := by
    change (R * A⁻¹) * A = R
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]

/-- The exact width-transport sampler and the desired challenge at width w have
advantage at most one singularity charge against any Boolean observation. -/
theorem widthTransportLaw_advantage (P : def_pairing) (κ w : ℕ) (real : Bool)
    (test : MDDHChallenge P κ 2 w 1 → Bool) :
    Game.advantage ((widthTransportLaw P κ w real).map test)
      ((mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) real).map test) ≤
      quadSingularSlack P κ := by
  unfold widthTransportLaw
  simp only [mddhSample_eq_square, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  apply Game.advantage_bind_le_of_support
  intro d hd
  let : Fact (P.order κ d).Prime := ⟨P.family.G₀.prime_order (P.publicDesc κ d)⟩
  let realG (A : Matrix (Fin 3) (Fin 3) (P.Scalar κ d)) : Game :=
    (PMF.uniformOfFintype _).bind fun S =>
      (PMF.uniformOfFintype _).map fun R =>
        test (widthTransport (squareChallenge P κ 3 d real A S) R)
  let idealG : Game :=
    (PMF.uniformOfFintype _).bind fun A =>
      (PMF.uniformOfFintype _).map fun S => test (squareChallenge P κ w d real A S)
  change Game.advantage ((PMF.uniformOfFintype _).bind realG) idealG ≤ quadSingularSlack P κ
  rw [← PMF.bind_const (PMF.uniformOfFintype (Matrix (Fin 3) (Fin 3) (P.Scalar κ d))) idealG]
  refine (uniformMatrixThree_advantage_le realG (fun _ => idealG) ?_).trans ?_
  · intro A hA
    have law := PMF.uniformOfFintype_map_equiv (rightMulEquiv (w := w) A hA)
    have h (S : Matrix (Fin 2) (Fin 1) (P.Scalar κ d)) :
        (PMF.uniformOfFintype _).map (fun R => test (squareChallenge P κ w d real (R * A) S)) =
        (PMF.uniformOfFintype _).map (fun B => test (squareChallenge P κ w d real B S)) := by
      have h := congrArg (fun ν : PMF _ => ν.map (fun B => test (squareChallenge P κ w d real B S))) law
      simpa only [PMF.map_comp, Function.comp_def, rightMulEquiv, Equiv.coe_fn_mk] using h
    calc
      realG A = (PMF.uniformOfFintype _).bind (fun S => (PMF.uniformOfFintype _).map
          (fun R => test (squareChallenge P κ w d real (R * A) S))) := by
        unfold realG
        congr 1
        funext S
        congr 1
        funext R
        exact congrArg test (widthTransport_squareChallenge P κ w d real A S R)
      _ = (PMF.uniformOfFintype _).bind (fun S => (PMF.uniformOfFintype _).map
          (fun B => test (squareChallenge P κ w d real B S))) := by
        congr 1
        exact funext h
      _ = idealG := by
        unfold idealG
        simp only [PMF.map]
        exact PMF.bind_comm _ _ _
  · simpa only [ZMod.card] using quadSingularSlack_ge_supported P κ hd

end Obfuscation

end
