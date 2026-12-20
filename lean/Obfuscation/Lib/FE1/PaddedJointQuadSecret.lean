module

public import Obfuscation.Lib.FE1.PaddedJointQuadPublic
public import Obfuscation.Lib.FE1.PaddedDecryptGroup
import Obfuscation.Lib.FE1.PublicWorkQuadFields
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.OfFn

/-!
Checks uniform evaluation of the two identity blocks of the native quadratic
form and serialization of the resulting source-two key columns.
Outside Lean: cslib-frontier's `binary_sum`, `binary_mul'`, `mapWithInput`,
`List.getD_flatMap_ofFn`, `List.sum_map_range`, and Mathlib's
`Fintype.sum_sum_type`, `Fintype.sum_prod_type`, `Finset.sum_ite_eq`,
`Finset.sum_smul`, `Nat.cast_list_sum` and `ZMod.natCast_zmod_val`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

def jointQuadFormEntry (form : List ℕ) (v i j : ℕ) : ℕ := form.getD (i * v + j) 0

private theorem jointQuadFormEntry_polyTime {α : Type} {enc : α ↪ List Bool}
    {form : α → List ℕ} {v i j : α → ℕ}
    (hForm : ComputableInPolyTime form enc (encList encNat)) (hv : ComputableInPolyTime v enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => jointQuadFormEntry (form a) (v a) (i a) (j a)) enc encNat :=
  listGetDWithInput hForm (unary_add' (unary_mul' hi hv) hj) 0

private theorem jointQuadRangeSum_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {f : α × ℕ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hf : ComputableInPolyTime f (encProd enc encUnary) encNat) :
    ComputableInPolyTime (fun a => ((List.range (n a)).map fun j => f (a, j)).sum) enc encNat :=
  binary_sum.comp (mapWithInput (range.comp hn) hf)

def jointQuadHFLeft (draws form : List ℕ) (u v a j : ℕ) : ℕ :=
  ((List.range u).map fun i => jointQuadFormEntry form v i j * jointQuadA1 draws u a i).sum

def jointQuadHFRight (draws form : List ℕ) (u v i a : ℕ) : ℕ :=
  ((List.range v).map fun j => jointQuadFormEntry form v i j * jointQuadA2 draws u v a j).sum

private theorem jointQuadHFLeft_polyTime {α : Type} {enc : α ↪ List Bool}
    {draws form : α → List ℕ} {u v a j : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hForm : ComputableInPolyTime form enc (encList encNat))
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => jointQuadHFLeft (draws x) (form x) (u x) (v x) (a x) (j x)) enc encNat :=
  let env := fst enc encUnary
  let i := snd enc encUnary
  jointQuadRangeSum_polyTime hu (binary_mul'
    (jointQuadFormEntry_polyTime (hForm.comp env) (hv.comp env) i (hj.comp env))
    (jointQuadA1_polyTime (hDraws.comp env) (hu.comp env) (ha.comp env) i))

private theorem jointQuadHFRight_polyTime {α : Type} {enc : α ↪ List Bool}
    {draws form : α → List ℕ} {u v i a : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hForm : ComputableInPolyTime form enc (encList encNat))
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => jointQuadHFRight (draws x) (form x) (u x) (v x) (i x) (a x)) enc encNat :=
  let env := fst enc encUnary
  let j := snd enc encUnary
  jointQuadRangeSum_polyTime hv (binary_mul'
    (jointQuadFormEntry_polyTime (hForm.comp env) (hv.comp env) (hi.comp env) j)
    (jointQuadA2_polyTime (hDraws.comp env) (hu.comp env) (hv.comp env) (ha.comp env) j))

def jointQuadSecretExponent (draws form : List ℕ) (u v r : ℕ) : ℕ :=
  ((List.range 2).map fun a => ((List.range v).map fun j =>
    jointQuadW0 draws u v r (a * v + j) * jointQuadHFLeft draws form u v a j).sum).sum +
  ((List.range u).map fun i => ((List.range 2).map fun a =>
    jointQuadW0 draws u v r (2 * v + 2 * i + a) * jointQuadHFRight draws form u v i a).sum).sum

theorem jointQuadSecretExponent_polyTime {α : Type} {enc : α ↪ List Bool}
    {draws form : α → List ℕ} {u v r : α → ℕ}
    (hDraws : ComputableInPolyTime draws enc (encList encNat)) (hForm : ComputableInPolyTime form enc (encList encNat))
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => jointQuadSecretExponent (draws x) (form x) (u x) (v x) (r x)) enc encNat := by
  let outer := fst enc encUnary
  let inner := fst (encProd enc encUnary) encUnary
  let env := inner.fst'
  let first := inner.snd'
  let last := snd (encProd enc encUnary) encUnary
  let u' := hu.comp env
  let v' := hv.comp env
  let r' := hr.comp env
  let draws' := hDraws.comp env
  let form' := hForm.comp env
  let leftIndex := unary_add' (unary_mul' first v') last
  let rightIndex := unary_add' (unary_add' (unary_mul' (const 2) v') (unary_mul' (const 2) first)) last
  have left := jointQuadRangeSum_polyTime (hv.comp outer) (binary_mul'
    (jointQuadW0_polyTime draws' u' v' r' leftIndex) (jointQuadHFLeft_polyTime draws' form' u' v' first last))
  have right := jointQuadRangeSum_polyTime (const 2) (binary_mul'
    (jointQuadW0_polyTime draws' u' v' r' rightIndex) (jointQuadHFRight_polyTime draws' form' u' v' first last))
  exact binary_add' (jointQuadRangeSum_polyTime (const 2) left) (jointQuadRangeSum_polyTime hu right)

abbrev JointQuadSecretInput := JointQuadPublicInput × ℕ × List (List ℤ)

abbrev jointQuadSecretInputEncoding : JointQuadSecretInput ↪ List Bool :=
  encProd jointQuadPublicInputEncoding (encProd encNat (encList (encList encIntBin)))

def jointQuadSecretWord (F : def_pairing) (p : JointQuadSecretInput) : List Bool :=
  let (κ, D) := p.1.1
  let (u, v, draws) := p.1.2
  let (order, forms) := p.2
  jointQuadMatrixWord forms.length 3 fun col r => jointQuadBracket F .two κ D
    (jointQuadSecretExponent draws ((forms.getD col []).map fun z => paddedDecryptResidue z order) u v r)

theorem jointQuadSecretWord_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (jointQuadSecretWord F) jointQuadSecretInputEncoding encBits := by
  let p := id' (encIn := jointQuadSecretInputEncoding)
  let entryEncoding := encProd (encProd jointQuadSecretInputEncoding encUnary) encUnary
  let input := fst (encProd jointQuadSecretInputEncoding encUnary) encUnary
  let j := snd (encProd jointQuadSecretInputEncoding encUnary) encUnary
  let data := input.fst'
  let args := data.fst'
  let env := fst entryEncoding encIntBin
  let orders := data.snd'.fst'
  have column := listGetDWithInput data.snd'.snd' input.snd' []
  have residues := mapWithInput (f := fun (p : (JointQuadSecretInput × ℕ) × ℕ) z =>
      paddedDecryptResidue z p.1.1.2.1)
    column (paddedDecryptResidue_polyTime (snd entryEncoding encIntBin) (orders.comp env))
  have exponent := jointQuadSecretExponent_polyTime args.snd'.snd'.snd' residues args.snd'.fst' args.snd'.snd'.fst' j
  exact jointQuadMatrixWord_polyTime ((length_list _).comp p.snd'.snd') (const 3)
    (jointQuadBracket_polyTime valid .two args.fst'.fst' args.fst'.snd' exponent)

section Native

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem jointQuadCastRangeSum {R : Type} [AddCommMonoidWithOne R] (n : ℕ) (f : ℕ → ℕ) :
    (↑((List.range n).map f).sum : R) = ∑ i : Fin n, (f i.val : R) := by
  rw [Nat.cast_list_sum, List.map_map, List.sum_map_range]
  rfl

def jointQuadFormWord {u v : ℕ} (f : QuadForm ℤ u v) : List ℤ :=
  (List.finRange u).flatMap fun i => List.ofFn fun j => f (i, j)

private theorem jointQuadFormEntry_eq {u v : ℕ} (f : QuadForm ℤ u v) (order : ℕ) [NeZero order]
    (i : Fin u) (j : Fin v) :
    (jointQuadFormEntry ((jointQuadFormWord f).map (fun z => paddedDecryptResidue z order)) v i.val j.val : ZMod order) =
      (f (i, j) : ZMod order) := by
  unfold jointQuadFormEntry jointQuadFormWord
  rw [List.map_flatMap]
  simp only [List.map_ofFn]
  rw [List.getD_flatMap_ofFn, Function.comp_apply, paddedDecryptResidue_eq, ZMod.natCast_zmod_val]

private theorem jointQuadSecretExponent_group {F : def_pairing} {κ : ℕ} {d : F.Desc κ} {u v : ℕ}
    (tape : QuadSetupTape (F.Scalar κ d) u v) (draws form : List ℕ) (f : QuadForm (F.Scalar κ d) u v)
    (hForm : ∀ (i : Fin u) (j : Fin v), (jointQuadFormEntry form v i.val j.val : F.Scalar κ d) = f (i, j))
    (hA1 : ∀ (a : Fin 2) (i : Fin u), (jointQuadA1 draws u a.val i.val : F.Scalar κ d) = tape.a₁ a i)
    (hA2 : ∀ (a : Fin 2) (j : Fin v), (jointQuadA2 draws u v a.val j.val : F.Scalar κ d) = tape.a₂ a j)
    (hW : ∀ (r : Fin 3) (x : QuadStackIndex u v),
      (jointQuadW0 draws u v r.val (quadStackIndexEquiv u v x).val : F.Scalar κ d) = tape.w₀ r x)
    (r : Fin 3) :
    bracketElement F .two κ d (jointQuadSecretExponent draws form u v r.val : F.Scalar κ d) =
      (def_quad_scheme F κ u v).key ⟨quadPublicKey F κ d tape, tape.w₀⟩ f r := by
  let pk := quadPublicKey F κ d tape
  let g := F.generator .two κ d
  let hf := quadEncodedHF pk f
  have bracket1 (a : Fin 2) (i : Fin u) : pk.a₁Two a i = tape.a₁ a i • g := rfl
  have bracket2 (a : Fin 2) (j : Fin v) : pk.a₂ a j = tape.a₂ a j • g := rfl
  have left (a : Fin 2) (j : Fin v) : hf (.inl (a, j)) =
      (jointQuadHFLeft draws form u v a.val j.val : F.Scalar κ d) • g := by
    simp only [hf, quadEncodedHF, Fintype.sum_prod_type, quadH, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, jointQuadHFLeft, jointQuadCastRangeSum, Nat.cast_mul]
    simp only [bracket1, ← mul_smul, ← Finset.sum_smul]
    apply congrArg (· • g)
    apply Finset.sum_congr rfl
    intro i _
    rw [hForm i j, hA1 a i]
  have right (i : Fin u) (a : Fin 2) : hf (.inr (i, a)) =
      (jointQuadHFRight draws form u v i.val a.val : F.Scalar κ d) • g := by
    simp only [hf, quadEncodedHF, Fintype.sum_prod_type, quadH, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, jointQuadHFRight, jointQuadCastRangeSum, Nat.cast_mul]
    simp only [bracket2, ← mul_smul, ← Finset.sum_smul]
    apply congrArg (· • g)
    apply Finset.sum_congr rfl
    intro j _
    rw [hForm i j, hA2 a j]
  change (jointQuadSecretExponent draws form u v r.val : F.Scalar κ d) • g =
    ∑ j : QuadStackIndex u v, tape.w₀ r j • hf j
  simp only [jointQuadSecretExponent, Nat.cast_add, jointQuadCastRangeSum, Nat.cast_mul,
    Fintype.sum_sum_type, Fintype.sum_prod_type, left, right, ← mul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    rw [← quadStackIndexEquiv_left_val, hW]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [← quadStackIndexEquiv_right_val, hW]

theorem SetupPlan.jointQuadSecretExponent_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool)
    (f : QuadForm ℤ (S.plan.firstWidth t) (S.plan.secondWidth t)) (r : Fin 3) :
    bracketElement C.pairing .two (C.groupIndex I) (S.groups t)
      (jointQuadSecretExponent (jointQuadScalarDraws (S.jointQuadDrawInput t tail))
        ((jointQuadFormWord f).map (fun z => paddedDecryptResidue z (C.pairing.order (C.groupIndex I) (S.groups t))))
        (S.plan.firstWidth t) (S.plan.secondWidth t) r.val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
      (def_quad_scheme C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t)).key
        (S.quadMaster t tail) (fun ij => (f ij : C.pairing.Scalar (C.groupIndex I) (S.groups t))) r := by
  let q := C.pairing.order (C.groupIndex I) (S.groups t)
  have : NeZero q := ⟨(C.pairing.family.G₀.prime_order (C.pairing.publicDesc (C.groupIndex I) (S.groups t))).ne_zero⟩
  exact jointQuadSecretExponent_group (S.setupTape t tail) _ _ (fun ij => f ij)
    (jointQuadFormEntry_eq f q) (S.jointQuadA1_eq t tail) (S.jointQuadA2_eq t tail) (S.jointQuadW0_eq t tail) r

def SetupPlan.jointQuadSecretInput (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool) : JointQuadSecretInput :=
  (S.jointQuadPublicInput t tail, C.pairing.order (C.groupIndex I) (S.groups t), List.ofFn fun col : Fin (S.plan.columns t) =>
    jointQuadFormWord (S.plan.coefficient (C.rows I S.wirings) S.sharing t col))

theorem SetupPlan.jointQuadSecretWord_eq (S : SetupPlan C I o) (t : Fin C.levels) (tail : List Bool) :
    jointQuadSecretWord C.pairing (S.jointQuadSecretInput t tail) = List.ofFn ((S.issue tail).keys t) := by
  let κ := C.groupIndex I
  let d := S.groups t
  let u := S.plan.firstWidth t
  let v := S.plan.secondWidth t
  let D := List.ofFn (C.pairing.encodeDesc κ d)
  let draws := jointQuadScalarDraws (S.jointQuadDrawInput t tail)
  let order := C.pairing.order κ d
  let forms : Fin (S.plan.columns t) → QuadForm ℤ u v := S.plan.coefficient (C.rows I S.wirings) S.sharing t
  let M : Matrix (Fin (S.plan.columns t)) (Fin 3) (C.pairing.Carrier .two κ d) := fun col =>
    (def_quad_scheme C.pairing κ u v).key (S.quadMaster t tail) (fun ij => forms col ij)
  let L := List.ofFn (jointQuadFormWord ∘ forms)
  have hLength : L.length = S.plan.columns t := List.length_ofFn
  change jointQuadMatrixWord L.length 3 _ = List.ofFn (encodeGroupMatrix C.pairing κ .two d M)
  rw [hLength]
  apply jointQuadMatrixWord_eq
  intro col r
  have hGet : L.getD col.val [] = jointQuadFormWord (forms col) := by
    simp [L, List.getD_eq_getElem?_getD, col.isLt]
  change jointQuadBracket C.pairing .two κ D
    (jointQuadSecretExponent draws ((L.getD col.val []).map fun z => paddedDecryptResidue z order) u v r.val) = _
  rw [hGet, jointQuadBracket_eq, S.jointQuadSecretExponent_eq]

end Native

end Obfuscation.FE1

end
