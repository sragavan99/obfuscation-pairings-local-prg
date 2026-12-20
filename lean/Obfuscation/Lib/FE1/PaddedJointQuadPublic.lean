module

public import Obfuscation.Lib.FE1.PaddedJointQuadPacking
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Algebra.BigOperators.Fin

/-!
Checks the uniform native quadratic public-key words, with the exact order of
the description and the five public matrices in `quadEncodePublicKey`.
Outside Lean: cslib-frontier's `binary_sum`, `binary_mul'`, `mapConst`, and
`listGetDWithInput`, Mathlib's `Fin.sum_univ_three` and `Matrix.mul_apply`,
and Lean's `List.ofFn_fin_append`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem jointQuadA0_polyTime {α : Type} {enc : α ↪ List Bool} {draws : α → List ℕ} {i j : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => jointQuadA0 (draws a) (i a) (j a)) enc encNat :=
  listGetDWithInput hDraws (unary_add' (unary_mul' hi (const 3)) hj) 0

theorem jointQuadA1_polyTime {α : Type} {enc : α ↪ List Bool} {draws : α → List ℕ} {u i j : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hu : ComputableInPolyTime u enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => jointQuadA1 (draws a) (u a) (i a) (j a)) enc encNat :=
  listGetDWithInput hDraws (unary_add' (unary_add' (const 6) (unary_mul' hi hu)) hj) 0

theorem jointQuadA2_polyTime {α : Type} {enc : α ↪ List Bool} {draws : α → List ℕ} {u v i j : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => jointQuadA2 (draws a) (u a) (v a) (i a) (j a)) enc encNat :=
  listGetDWithInput hDraws
    (unary_add' (unary_add' (unary_add' (const 6) (unary_mul' (const 2) hu)) (unary_mul' hi hv)) hj) 0

theorem jointQuadW0_polyTime {α : Type} {enc : α ↪ List Bool} {draws : α → List ℕ} {u v i j : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => jointQuadW0 (draws a) (u a) (v a) (i a) (j a)) enc encNat :=
  let left := unary_mul' (const 2) hu
  let right := unary_mul' (const 2) hv
  let start := unary_add' (unary_add' (const 6) left) right
  listGetDWithInput hDraws (unary_add' (unary_add' start (unary_mul' hi (unary_add' right left))) hj) 0

def jointQuadA0W0 (draws : List ℕ) (u v i j : ℕ) : ℕ :=
  ((List.range 3).map fun k => jointQuadA0 draws i k * jointQuadW0 draws u v k j).sum

theorem jointQuadA0W0_polyTime {α : Type} {enc : α ↪ List Bool} {draws : α → List ℕ} {u v i j : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => jointQuadA0W0 (draws a) (u a) (v a) (i a) (j a)) enc encNat :=
  binary_sum.comp (mapConst (List.range 3) fun k _ =>
    binary_mul' (jointQuadA0_polyTime hDraws hi (const k)) (jointQuadW0_polyTime hDraws hu hv (const k) hj))

abbrev JointQuadPublicInput := (ℕ × List Bool) × ℕ × ℕ × List ℕ

abbrev jointQuadPublicInputEncoding : JointQuadPublicInput ↪ List Bool :=
  encProd (encProd encUnary encBits) (encProd encUnary (encProd encUnary (encList encNat)))

def jointQuadPublicWord (F : def_pairing) (p : JointQuadPublicInput) : List Bool :=
  let (κ, D) := p.1
  let (u, v, draws) := p.2
  D ++ (jointQuadMatrixWord 2 3 fun i j => jointQuadBracket F .one κ D (jointQuadA0 draws i j)) ++
    (jointQuadMatrixWord 2 (2 * v + 2 * u) fun i j => jointQuadBracket F .one κ D (jointQuadA0W0 draws u v i j)) ++
    (jointQuadMatrixWord 2 u fun i j => jointQuadBracket F .one κ D (jointQuadA1 draws u i j)) ++
    (jointQuadMatrixWord 2 u fun i j => jointQuadBracket F .two κ D (jointQuadA1 draws u i j)) ++
    (jointQuadMatrixWord 2 v fun i j => jointQuadBracket F .two κ D (jointQuadA2 draws u v i j))

theorem jointQuadPublicWord_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (jointQuadPublicWord F) jointQuadPublicInputEncoding encBits := by
  let p := id' (encIn := jointQuadPublicInputEncoding)
  let entryInput := fst (encProd jointQuadPublicInputEncoding encUnary) encUnary
  let data := entryInput.fst'
  let i := entryInput.snd'
  let j := snd (encProd jointQuadPublicInputEncoding encUnary) encUnary
  let draws := data.snd'.snd'.snd'
  let κ := data.fst'.fst'
  let D := data.fst'.snd'
  let u := data.snd'.fst'
  let v := data.snd'.snd'.fst'
  let left := p.snd'.fst'
  let right := p.snd'.snd'.fst'
  have a0 := jointQuadMatrixWord_polyTime (enc := jointQuadPublicInputEncoding) (const 2) (const 3)
    (jointQuadBracket_polyTime valid .one κ D (jointQuadA0_polyTime draws i j))
  have a0w0 := jointQuadMatrixWord_polyTime (enc := jointQuadPublicInputEncoding) (const 2)
    (unary_add' (unary_mul' (const 2) right) (unary_mul' (const 2) left))
    (jointQuadBracket_polyTime valid .one κ D (jointQuadA0W0_polyTime draws u v i j))
  have a1One := jointQuadMatrixWord_polyTime (enc := jointQuadPublicInputEncoding) (const 2) left
    (jointQuadBracket_polyTime valid .one κ D (jointQuadA1_polyTime draws u i j))
  have a1Two := jointQuadMatrixWord_polyTime (enc := jointQuadPublicInputEncoding) (const 2) left
    (jointQuadBracket_polyTime valid .two κ D (jointQuadA1_polyTime draws u i j))
  have a2 := jointQuadMatrixWord_polyTime (enc := jointQuadPublicInputEncoding) (const 2) right
    (jointQuadBracket_polyTime valid .two κ D (jointQuadA2_polyTime draws u v i j))
  exact ((((p.fst'.snd'.bitsAppend a0).bitsAppend a0w0).bitsAppend a1One).bitsAppend a1Two).bitsAppend a2

section Native

variable {C : Configuration} {I : Instance} {o : ℕ}

def SetupPlan.jointQuadPublicInput (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool) : JointQuadPublicInput :=
  ((C.groupIndex I, List.ofFn (C.pairing.encodeDesc (C.groupIndex I) (S.groups t))),
    S.plan.firstWidth t, S.plan.secondWidth t, jointQuadScalarDraws (S.jointQuadDrawInput t tail))

theorem SetupPlan.jointQuadA0W0_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool)
    (i : Fin 2) (j : Fin (2 * S.plan.secondWidth t + 2 * S.plan.firstWidth t)) :
    (jointQuadA0W0 (jointQuadScalarDraws (S.jointQuadDrawInput t tail)) (S.plan.firstWidth t) (S.plan.secondWidth t)
      i.val j.val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
      ((S.setupTape t tail).a₀ * (S.setupTape t tail).w₀) i ((quadStackIndexEquiv _ _).symm j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  unfold jointQuadA0W0
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.cast_add,
    Nat.cast_mul, add_assoc]
  have hA (k : Fin 3) := S.jointQuadA0_eq t tail i k
  have hW (k : Fin 3) := S.jointQuadW0_eq t tail k ((quadStackIndexEquiv _ _).symm j)
  simp only [Equiv.apply_symm_apply] at hW
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (hA 0) (hW 0))
    (congrArg₂ (· + ·) (congrArg₂ (· * ·) (hA 1) (hW 1)) (congrArg₂ (· * ·) (hA 2) (hW 2)))

theorem SetupPlan.jointQuadPublicWord_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool) :
    jointQuadPublicWord C.pairing (S.jointQuadPublicInput t tail) =
      List.ofFn (quadEncodePublicKey (S.quadMaster t tail).publicKey) := by
  let κ := C.groupIndex I
  let d := S.groups t
  let s := S.setupTape t tail
  let draws := jointQuadScalarDraws (S.jointQuadDrawInput t tail)
  let u := S.plan.firstWidth t
  let v := S.plan.secondWidth t
  let D := List.ofFn (C.pairing.encodeDesc κ d)
  have ha0 := jointQuadMatrixWord_eq C.pairing .one κ d (def_bracket C.pairing .one κ d s.a₀)
    (fun i j => jointQuadBracket C.pairing .one κ D (jointQuadA0 draws i j))
    (fun i j => by rw [jointQuadBracket_eq, S.jointQuadA0_eq]; rfl)
  have ha0w0 := jointQuadMatrixWord_eq C.pairing .one κ d
    (fun i j => def_bracket C.pairing .one κ d (s.a₀ * s.w₀) i ((quadStackIndexEquiv u v).symm j))
    (fun i j => jointQuadBracket C.pairing .one κ D (jointQuadA0W0 draws u v i j))
    (fun i j => by rw [jointQuadBracket_eq, S.jointQuadA0W0_eq]; rfl)
  have ha1 (side : PairingSide) := jointQuadMatrixWord_eq C.pairing side κ d (def_bracket C.pairing side κ d s.a₁)
    (fun i j => jointQuadBracket C.pairing side κ D (jointQuadA1 draws u i j))
    (fun i j => by rw [jointQuadBracket_eq, S.jointQuadA1_eq]; rfl)
  have ha2 := jointQuadMatrixWord_eq C.pairing .two κ d (def_bracket C.pairing .two κ d s.a₂)
    (fun i j => jointQuadBracket C.pairing .two κ D (jointQuadA2 draws u v i j))
    (fun i j => by rw [jointQuadBracket_eq, S.jointQuadA2_eq]; rfl)
  unfold jointQuadPublicWord SetupPlan.jointQuadPublicInput quadEncodePublicKey
  dsimp only
  simp only [κ, d, draws, u, v, D] at ha0 ha0w0 ha1 ha2
  rw [ha0, ha0w0, ha1 .one, ha1 .two, ha2]
  simp only [bitsAppend, List.ofFn_fin_append, List.append_assoc]
  rfl

end Native

end Obfuscation.FE1

end
