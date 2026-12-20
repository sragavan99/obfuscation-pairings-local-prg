module

public import Obfuscation.Lib.FE1.PaddedJointGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD

/-!
Checks the polynomial-time scalar draws for the native quadratic setup
and their row-major correspondence with `SetupPlan.setupTape`.
Outside Lean: cslib-frontier's `binary_mod'`, `mapWithInput`, `bitsToNat`,
and `BitString.lsbValue_ofFn`, and Mathlib's `ZMod.natCast_mod`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev JointQuadDrawInput := (ℕ × ℕ × ℕ × ℕ) × List Bool

abbrev jointQuadDrawInputEncoding : JointQuadDrawInput ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary (encProd encUnary encNat))) encBits

def jointQuadScalarCount (u v : ℕ) : ℕ := 6 + 2 * u + 2 * v + 3 * (2 * v + 2 * u)

theorem jointQuadScalarCount_polyTime {α : Type} {enc : α ↪ List Bool} {u v : α → ℕ}
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun a => jointQuadScalarCount (u a) (v a)) enc encUnary :=
  let left := unary_mul' (const 2) hu
  let right := unary_mul' (const 2) hv
  unary_add' (unary_add' (unary_add' (const 6) left) right) (unary_mul' (const 3) (unary_add' right left))

def jointQuadScalarDraw (p : JointQuadDrawInput × ℕ) : ℕ :=
  let width := p.1.1.2.2.1
  ofBits (List.ofFn (tapeWord width (p.2 * width) p.1.2)) % p.1.1.2.2.2

theorem jointQuadScalarDraw_polyTime :
    ComputableInPolyTime jointQuadScalarDraw (encProd jointQuadDrawInputEncoding encUnary) encNat := by
  let p := id' (encIn := encProd jointQuadDrawInputEncoding encUnary)
  let width := p.fst'.fst'.snd'.snd'.fst'
  let modulus := p.fst'.fst'.snd'.snd'.snd'
  have word := tapeWord_polyTime p.fst'.snd' width (unary_mul' p.snd' width)
  exact binary_mod' (bitsToNat.comp word) modulus

def jointQuadScalarDraws (p : JointQuadDrawInput) : List ℕ :=
  (List.range (jointQuadScalarCount p.1.1 p.1.2.1)).map fun j => jointQuadScalarDraw (p, j)

theorem jointQuadScalarDraws_polyTime :
    ComputableInPolyTime jointQuadScalarDraws jointQuadDrawInputEncoding (encList encNat) := by
  let p := id' (encIn := jointQuadDrawInputEncoding)
  exact mapWithInput (range.comp (jointQuadScalarCount_polyTime p.fst'.fst' p.fst'.snd'.fst'))
    jointQuadScalarDraw_polyTime

def jointQuadA0 (draws : List ℕ) (i j : ℕ) : ℕ := draws.getD (i * 3 + j) 0

def jointQuadA1 (draws : List ℕ) (u i j : ℕ) : ℕ := draws.getD (6 + i * u + j) 0

def jointQuadA2 (draws : List ℕ) (u v i j : ℕ) : ℕ := draws.getD (6 + 2 * u + i * v + j) 0

def jointQuadW0 (draws : List ℕ) (u v i j : ℕ) : ℕ :=
  draws.getD (6 + 2 * u + 2 * v + i * (2 * v + 2 * u) + j) 0

section Native

variable {C : Configuration} {I : Instance} {o : ℕ}

def SetupPlan.jointQuadDrawInput (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool) : JointQuadDrawInput :=
  ((S.plan.firstWidth t, S.plan.secondWidth t, C.scalarTapeWidth I, C.pairing.order (C.groupIndex I) (S.groups t)),
    tail.drop (S.levelTapeStart t))

private theorem jointQuadDraw_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool)
    (j : ℕ) (hj : j < S.quadScalarCount t) :
    ((jointQuadScalarDraws (S.jointQuadDrawInput t tail)).getD j 0 : C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
      modPDraw (tapeWord (C.scalarTapeWidth I) (S.levelTapeStart t + j * C.scalarTapeWidth I) tail) := by
  let p := S.jointQuadDrawInput t tail
  change j < jointQuadScalarCount p.1.1 p.1.2.1 at hj
  have hj' : j < (jointQuadScalarDraws p).length := by
    simpa only [jointQuadScalarDraws, List.length_map, List.length_range] using hj
  have get : (jointQuadScalarDraws p).getD j 0 = jointQuadScalarDraw (p, j) := by
    rw [List.getD_eq_getElem _ _ hj']
    simp only [jointQuadScalarDraws, List.getElem_map, List.getElem_range]
  rw [show jointQuadScalarDraws (S.jointQuadDrawInput t tail) = jointQuadScalarDraws p from rfl, get]
  change ((ofBits (List.ofFn (tapeWord (C.scalarTapeWidth I) (j * C.scalarTapeWidth I) (tail.drop (S.levelTapeStart t)))) %
    C.pairing.order (C.groupIndex I) (S.groups t) : ℕ) :
      ZMod (C.pairing.order (C.groupIndex I) (S.groups t))) = _
  have slice : tapeWord (C.scalarTapeWidth I) (j * C.scalarTapeWidth I) (tail.drop (S.levelTapeStart t)) =
      tapeWord (C.scalarTapeWidth I) (S.levelTapeStart t + j * C.scalarTapeWidth I) tail := by
    simp only [tapeWord, List.drop_drop]
  rw [slice, ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn, ZMod.natCast_mod]
  rfl

private theorem jointQuadRowAddress_lt {m n : ℕ} (i : Fin m) (j : Fin n) : i.val * n + j.val < m * n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have hj := j.isLt
  omega

theorem SetupPlan.jointQuadA0_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool)
    (i : Fin 2) (j : Fin 3) :
    (jointQuadA0 (jointQuadScalarDraws (S.jointQuadDrawInput t tail)) i.val j.val :
      C.pairing.Scalar (C.groupIndex I) (S.groups t)) = (S.setupTape t tail).a₀ i j := by
  apply jointQuadDraw_eq
  change _ < jointQuadScalarCount (S.plan.firstWidth t) (S.plan.secondWidth t)
  unfold jointQuadScalarCount
  have h := jointQuadRowAddress_lt i j
  omega

theorem SetupPlan.jointQuadA1_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool)
    (i : Fin 2) (j : Fin (S.plan.firstWidth t)) :
    (jointQuadA1 (jointQuadScalarDraws (S.jointQuadDrawInput t tail)) (S.plan.firstWidth t) i.val j.val :
      C.pairing.Scalar (C.groupIndex I) (S.groups t)) = (S.setupTape t tail).a₁ i j := by
  apply jointQuadDraw_eq
  change _ < jointQuadScalarCount (S.plan.firstWidth t) (S.plan.secondWidth t)
  unfold jointQuadScalarCount
  have h := jointQuadRowAddress_lt i j
  omega

theorem SetupPlan.jointQuadA2_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool)
    (i : Fin 2) (j : Fin (S.plan.secondWidth t)) :
    (jointQuadA2 (jointQuadScalarDraws (S.jointQuadDrawInput t tail)) (S.plan.firstWidth t) (S.plan.secondWidth t)
      i.val j.val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = (S.setupTape t tail).a₂ i j := by
  apply jointQuadDraw_eq
  change _ < jointQuadScalarCount (S.plan.firstWidth t) (S.plan.secondWidth t)
  unfold jointQuadScalarCount
  have h := jointQuadRowAddress_lt i j
  omega

theorem SetupPlan.jointQuadW0_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool)
    (i : Fin 3) (j : QuadStackIndex (S.plan.firstWidth t) (S.plan.secondWidth t)) :
    (jointQuadW0 (jointQuadScalarDraws (S.jointQuadDrawInput t tail)) (S.plan.firstWidth t) (S.plan.secondWidth t)
      i.val (quadStackIndexEquiv _ _ j).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = (S.setupTape t tail).w₀ i j := by
  apply jointQuadDraw_eq
  change _ < jointQuadScalarCount (S.plan.firstWidth t) (S.plan.secondWidth t)
  unfold jointQuadScalarCount
  have h := jointQuadRowAddress_lt i (quadStackIndexEquiv _ _ j)
  omega

end Native

end Obfuscation.FE1

end
