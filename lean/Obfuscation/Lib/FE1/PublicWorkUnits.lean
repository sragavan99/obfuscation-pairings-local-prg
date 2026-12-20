module

public import Obfuscation.Lib.FE1.PublicWorkDimensionBounds
import Obfuscation.Lib.FE1.ShortSideBounds
import Obfuscation.Proofs.lem_short_side

/-!
Checks that the elementary public-work charges admit one degree in Y
chosen before the parameter H.
Outside Lean: Mathlib's Polynomial.eval_eq_sum, Polynomial.le_natDegree_of_ne_zero,
Finset.sum_mul, and the monotonicity of natural powers.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling

def publicWorkUnits (C : Configuration) (I : Instance) : List ℕ :=
  [C.levels, C.generator.arity, 2 ^ C.generator.arity,
    C.shares I, C.matrixTypes I, C.rootBlocks I, C.groupIndex I, C.scalarTapeWidth I, C.orderBits I,
    wB (C.scalarTapeWidth I), C.extendedWidth I, C.padBits I,
    C.implementation.resources.eval (C.groupIndex I + 1),
    rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity,
    SPRG.logLength (C.nativeLength I),
    SPRG.logLength (C.nativeLength I) ^ C.constants.tapeExponent, I.word.length]

/-- The common charge dominating the elementary widths and resource factors. -/
def publicWorkUnit (C : Configuration) (I : Instance) : ℕ :=
  1 + (publicWorkUnits C I).sum

theorem publicWorkUnit_pos (C : Configuration) (I : Instance) : 0 < publicWorkUnit C I := by
  unfold publicWorkUnit
  omega

theorem le_publicWorkUnit {C : Configuration} {I : Instance} {x : ℕ}
    (hx : x ∈ publicWorkUnits C I) : x ≤ publicWorkUnit C I :=
  (List.le_sum_of_mem hx).trans (Nat.le_add_left _ _)

private theorem eval_natPolynomial_le (p : Polynomial ℕ) {x : ℕ} (hx : 0 < x) :
    p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum (x := x), Polynomial.eval_eq_sum (x := 1)]
  simp only [Polynomial.sum, one_pow, mul_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun n hn =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hn)))

private theorem list_sum_le {xs : List ℕ} {a : ℕ} (h : ∀ x ∈ xs, x ≤ a) :
    xs.sum ≤ xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    rw [Nat.add_comm (xs.length * a)]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem publicWork_unit_bound (B : SPRG.Family) (c : ℚ) (capacityFloor tapeExponent : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (hFloor : 32 ≤ capacityFloor) (hjP : 6 ≤ jP) :
    ∃ degree : ℕ, ∀ H : ℕ, minimumRootDegree B c ≤ H →
      ∃ coefficient : ℕ, 0 < coefficient ∧
        let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
        ∀ I : Instance, C.ValidInstance I →
          publicWorkUnit C I ≤ coefficient * (I.innerY B c C.constants) ^ degree := by
  obtain ⟨E, _, hShort⟩ := lem_short_side B c capacityFloor tapeExponent P jP hB hP hc hFloor hjP
  let d := 4 * jP
  let large := 4 * E + 16 * jP + 17
  let degree := large + 2 * d + d * P.resources.natDegree + tapeExponent + 6
  refine ⟨degree, fun H hH => ?_⟩
  let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
  let Shape := { I : Instance // C.ValidInstance I }
  let Y (s : Shape) := s.val.innerY B c C.constants
  have hY (s : Shape) : 0 < Y s := s.val.innerY_pos B c C.constants
  obtain ⟨A, _, hBounds⟩ := hShort H hH
  have getShort (s : Shape) := hBounds s.val s.property.1 s.property.2.1 s.property.2.2.1
  have groupIndex : ShortSideBound Y d (fun s => C.groupIndex s.val) :=
    ⟨A, fun s => (getShort s).2.1 _ List.mem_cons_self⟩
  have scalarTapeWidth : ShortSideBound Y d (fun s => C.scalarTapeWidth s.val) :=
    ⟨A, fun s => (getShort s).2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  have orderBits : ShortSideBound Y d (fun s => C.orderBits s.val) :=
    ⟨A, fun s => (getShort s).2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have matrixB : ShortSideBound Y d (fun s => wB (C.scalarTapeWidth s.val)) :=
    ⟨A, fun s => (getShort s).2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
  have extended : ShortSideBound Y (2 * d) (fun s => C.extendedWidth s.val) := by
    refine ⟨A, fun s => ?_⟩
    change C.extendedWidth s.val ≤ A * Y s ^ (2 * d)
    have h := (getShort s).2.2.1 (C.extendedWidth s.val) List.mem_cons_self
    rw [show 2 * d = 8 * jP by dsimp [d]; omega]
    exact h
  have pad : ShortSideBound Y (2 * d) (fun s => C.padBits s.val) :=
    extended.value_mono (fun _ => Nat.le_add_left _ _)
  have shares : ShortSideBound Y 5 (fun s => C.shares s.val) := ⟨1, fun s => by
    simp only [one_mul, Configuration.shares, Configuration.sharingIndex,
      Instance.sharingIndex_succ, Instance.shareCount, Y, C, le_refl]⟩
  have types : ShortSideBound Y large (fun s => C.matrixTypes s.val) :=
    ⟨A, fun s => (getShort s).2.2.2.2.2.2.2 _ List.mem_cons_self⟩
  have rootBlocks : ShortSideBound Y (5 + 2 * d) (fun s => C.rootBlocks s.val) :=
    (shares.mul extended).add_const hY 1
  have rootTemplates : ShortSideBound Y large (fun s =>
      templateCount (C.gridLog s.val) (C.scalarTapeWidth s.val) (C.groupW s.val)
        (C.sharingIndex s.val) (C.formulaBound s.val)) :=
    ⟨A, fun s => (getShort s).2.2.2.2.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  have roots : ShortSideBound Y large (fun s =>
      rootCount (C.gridLog s.val) (C.scalarTapeWidth s.val) (C.groupW s.val)
        (C.sharingIndex s.val) (C.formulaBound s.val) C.generator.arity) := by
    simpa only [rootCount, Nat.mul_comm] using rootTemplates.scale_mul (2 ^ (6 * C.generator.arity))
  have resource : ShortSideBound Y (d * P.resources.natDegree)
      (fun s => P.resources.eval (C.groupIndex s.val + 1)) :=
    (((groupIndex.add_const hY 1).pow P.resources.natDegree).scale_mul (P.resources.eval 1)).value_mono
      (fun s => eval_natPolynomial_le P.resources (Nat.succ_pos (C.groupIndex s.val)))
  have seedLog : ShortSideBound Y 1 (fun s => SPRG.logLength (C.nativeLength s.val)) :=
    ⟨H + 2, fun s => by simpa only [pow_one] using publicWork_logLength_le C s.val s.property⟩
  have seedPow : ShortSideBound Y tapeExponent (fun s =>
      SPRG.logLength (C.nativeLength s.val) ^ tapeExponent) := by
    simpa only [one_mul] using seedLog.pow tapeExponent
  have word : ShortSideBound Y 1 (fun s => s.val.word.length) :=
    ⟨19 + 4 * H, fun s => by simpa only [pow_one] using publicWork_instanceWord_le C s.val s.property⟩
  let charges : List (ℕ × (Shape → ℕ)) :=
    [(0, fun _ => C.levels), (0, fun _ => C.generator.arity), (0, fun _ => 2 ^ C.generator.arity),
      (5, fun s => C.shares s.val), (large, fun s => C.matrixTypes s.val),
      (5 + 2 * d, fun s => C.rootBlocks s.val), (d, fun s => C.groupIndex s.val),
      (d, fun s => C.scalarTapeWidth s.val), (d, fun s => C.orderBits s.val),
      (d, fun s => wB (C.scalarTapeWidth s.val)), (2 * d, fun s => C.extendedWidth s.val),
      (2 * d, fun s => C.padBits s.val), (d * P.resources.natDegree, fun s => P.resources.eval (C.groupIndex s.val + 1)),
      (large, fun s => rootCount (C.gridLog s.val) (C.scalarTapeWidth s.val) (C.groupW s.val)
        (C.sharingIndex s.val) (C.formulaBound s.val) C.generator.arity),
      (1, fun s => SPRG.logLength (C.nativeLength s.val)),
      (tapeExponent, fun s => SPRG.logLength (C.nativeLength s.val) ^ tapeExponent),
      (1, fun s => s.val.word.length)]
  have hCharges (row : ℕ × (Shape → ℕ)) (hr : row ∈ charges) :
      ShortSideBound Y row.1 row.2 := by
    simp only [charges, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact ShortSideBound.constant C.levels
    · exact ShortSideBound.constant C.generator.arity
    · exact ShortSideBound.constant (2 ^ C.generator.arity)
    · exact shares
    · exact types
    · exact rootBlocks
    · exact groupIndex
    · exact scalarTapeWidth
    · exact orderBits
    · exact matrixB
    · exact extended
    · exact pad
    · exact resource
    · exact roots
    · exact seedLog
    · exact seedPow
    · exact word
  obtain ⟨a, ha, hA⟩ := ShortSideBound.commonCoefficient charges hCharges
  have hDegree (row : ℕ × (Shape → ℕ)) (hr : row ∈ charges) : row.1 ≤ degree := by
    simp only [charges, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> dsimp only [degree] <;> omega
  refine ⟨17 * a + 1, by omega, fun I shape => ?_⟩
  let s : Shape := ⟨I, shape⟩
  have hMem (value : ℕ) (hv : value ∈ publicWorkUnits C I) :
      value ≤ a * Y s ^ degree := by
    have hv' : value ∈ charges.map (fun r => r.2 s) := hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv'
    exact (hA r hr s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hY s) (hDegree r hr)))
  have hSum := list_sum_le hMem
  change (publicWorkUnits C I).sum ≤ 17 * (a * Y s ^ degree) at hSum
  change 1 + (publicWorkUnits C I).sum ≤ (17 * a + 1) * Y s ^ degree
  rw [Nat.add_mul, one_mul, Nat.mul_assoc]
  have hPos : 1 ≤ Y s ^ degree := Nat.pow_pos (hY s)
  omega

end Obfuscation.FE1

end
