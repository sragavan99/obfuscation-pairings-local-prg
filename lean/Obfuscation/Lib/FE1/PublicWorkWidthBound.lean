module

public import Obfuscation.Lib.FE1.PublicWorkFieldScale
import Obfuscation.Lib.FE1.PublicWorkMassBound
import Obfuscation.Lib.FE1.Dimensions
import Obfuscation.Proofs.def_instruction_list

/-!
Checks the uniform-in-H bounds for the actual public key, ciphertext, and
encryption tape widths of lem:public-work.
Outside Lean: Mathlib's Nat.le_ceil, Real.rpow_natCast,
Real.rpow_le_rpow_of_exponent_le, and the natural power and real cast laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

private def fieldScaleDegree (C : Configuration) (unitDegree massDegree : ℕ) : ℕ :=
  3 * unitDegree + massDegree + 2 * C.constants.functionRootDegree

private def fieldScaleCoefficient (unit mass : ℕ) : ℕ :=
  100 * unit ^ 3 * (1 + mass) + unit + mass + 1

private def fieldDegree (C : Configuration) (unitDegree massDegree : ℕ) : ℕ :=
  fieldScaleDegree C unitDegree massDegree * (4 * C.levels + 4)

private def fieldCoefficient (C : Configuration) (unit mass : ℕ) : ℕ :=
  (400 + C.levels + 4 * (C.levels + 1) ^ 2 + 210 ^ C.levels) *
    fieldScaleCoefficient unit mass ^ (4 * C.levels + 4)

private def instructionWordCoefficient (C : Configuration) (unit mass unitDegree massDegree : ℕ) : ℕ :=
  (12 + 7 * (4 * (C.levels + 1) ^ 2)) *
    (2 * (fieldCoefficient C unit mass + fieldDegree C unitDegree massDegree) + 3)

private theorem instructionFieldScale_le {C : Configuration} {I : Instance} (valid : C.Valid)
    (shape : C.ValidInstance I) (P : PublicPlan C I) (correct : P.InstructionsCorrect)
    {unit mass unitDegree massDegree : ℕ}
    (hUnit : publicWorkUnit C I ≤ unit * (I.innerY C.generator C.compression C.constants) ^ unitDegree)
    (hMass : P.instructions.publicWorkMass ≤
      mass * (I.innerY C.generator C.compression C.constants) ^ (massDegree + 2 * C.constants.functionRootDegree)) :
    publicWorkFieldBound C I P.instructions ≤ fieldCoefficient C unit mass *
      (I.innerY C.generator C.compression C.constants) ^ fieldDegree C unitDegree massDegree := by
  let Y := I.innerY C.generator C.compression C.constants
  let H := C.constants.functionRootDegree
  let D := fieldScaleDegree C unitDegree massDegree
  let A := fieldScaleCoefficient unit mass
  let X := A * Y ^ D
  let N := C.matrixSide I * C.nativeLength I
  let ins := P.instructions
  have hY := I.innerY_pos C.generator C.compression C.constants
  have hM : C.matrixSide I ≤ Y ^ H := publicWork_matrixSide_le C I shape
  have hN : N ≤ Y ^ (2 * H) := by
    rw [Nat.mul_comm 2 H, pow_mul, pow_two]
    exact Nat.mul_le_mul hM ((publicWork_nativeLength_le_matrixSide C I).trans hM)
  have hCount : N + ins.publicWorkMass ≤ (1 + mass) * Y ^ (massDegree + 2 * H) := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (hN.trans (Nat.pow_le_pow_right hY (by omega))) hMass
  have hUx : publicWorkUnit C I ≤ X :=
    hUnit.trans (Nat.mul_le_mul (by dsimp [A, fieldScaleCoefficient]; omega)
      (Nat.pow_le_pow_right hY (by dsimp [D, fieldScaleDegree]; omega)))
  have hMx : C.matrixSide I ≤ X := hM.trans (by
    change Y ^ H ≤ A * Y ^ D
    have hDeg : H ≤ D := by dsimp [H, D, fieldScaleDegree]; omega
    simpa only [one_mul] using (Nat.mul_le_mul (show 1 ≤ A by dsimp [A, fieldScaleCoefficient]; omega)
      (Nat.pow_le_pow_right hY hDeg)))
  have hMassX : ins.publicWorkMass ≤ X :=
    hMass.trans (Nat.mul_le_mul (by dsimp [A, fieldScaleCoefficient]; omega)
      (Nat.pow_le_pow_right hY (by dsimp [D, fieldScaleDegree]; omega)))
  have hTape := publicWork_tapeWidth_le_unit valid P correct
  have hTapeX : ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤ X := by
    refine hTape.trans ?_
    calc
      _ ≤ 100 * (unit * Y ^ unitDegree) ^ 3 * ((1 + mass) * Y ^ (massDegree + 2 * H)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUnit 3)) hCount
      _ = (100 * unit ^ 3 * (1 + mass)) * Y ^ D := by
        dsimp only [D, fieldScaleDegree, H]
        rw [mul_pow, ← pow_mul, show 3 * unitDegree + massDegree + 2 * C.constants.functionRootDegree =
          unitDegree * 3 + (massDegree + 2 * C.constants.functionRootDegree) by omega, pow_add]
        ring
      _ ≤ X := Nat.mul_le_mul_right _ (by dsimp [A, fieldScaleCoefficient]; omega)
  refine (publicWorkFieldBound_le valid ins hUx hMx hMassX hTapeX).trans_eq ?_
  unfold fieldCoefficient fieldDegree
  change _ * (A * Y ^ D) ^ (4 * C.levels + 4) = _
  rw [mul_pow, pow_mul, Nat.mul_assoc]

private theorem publicWork_widthBounds_at {C : Configuration} {I : Instance} (valid : C.Valid)
    (shape : C.ValidInstance I) (hk : 0 < C.levels) (wirings : C.CompiledWirings I)
    {unit mass unitDegree massDegree : ℕ}
    (hUnit : publicWorkUnit C I ≤ unit * (I.innerY C.generator C.compression C.constants) ^ unitDegree)
    (hMass : ((publicPlan C I (C.rows I wirings) hk).instructions.publicWorkMass : ℝ) ≤
      (mass : ℝ) * (I.innerY C.generator C.compression C.constants : ℝ) ^ massDegree *
        (C.matrixSide I : ℝ) ^ (2 - gamma C.generator)) :
    let ins := (publicPlan C I (C.rows I wirings) hk).instructions
    let bound :=
      ((4835 * unit ^ 4 * (mass + 1) + instructionWordCoefficient C unit mass unitDegree massDegree * mass : ℕ) : ℝ) *
        (I.innerY C.generator C.compression C.constants : ℝ) ^ (4 * unitDegree + massDegree + 1) *
          (C.matrixSide I : ℝ) ^ (2 - gamma C.generator)
    (ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) : ℝ) ≤ bound ∧
      (Ciphertext.wordWidth C I ins : ℝ) ≤ bound ∧
        ∀ pk : PublicKey C I, pk.instructions = ins → (pk.word.length : ℝ) ≤ bound := by
  let Y := I.innerY C.generator C.compression C.constants
  let H := C.constants.functionRootDegree
  let U := publicWorkUnit C I
  let N := C.matrixSide I * C.nativeLength I
  let P := publicPlan C I (C.rows I wirings) hk
  let ins := P.instructions
  let work := ins.publicWorkMass
  let Mpow := (C.matrixSide I : ℝ) ^ (2 - gamma C.generator)
  let d := 4 * unitDegree + massDegree + 1
  let w := instructionWordCoefficient C unit mass unitDegree massDegree
  let rate := 4835 * unit ^ 4 * (mass + 1)
  let bound := ((rate + w * mass : ℕ) : ℝ) * (Y : ℝ) ^ d * Mpow
  have correct : P.InstructionsCorrect := (def_instruction_list C I valid shape hk wirings).1
  have hY : 1 ≤ Y := I.innerY_pos C.generator C.compression C.constants
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hM : (1 : ℝ) ≤ C.matrixSide I := by exact_mod_cast (show 1 ≤ C.matrixSide I from Nat.two_pow_pos _)
  have hMpow0 : 0 ≤ Mpow := by positivity
  have hMpow : Mpow ≤ (C.matrixSide I : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hM
    have h := (gamma_bounds C.generator valid.1.1).1
    norm_num
    exact h.le
  have hM2 : (C.matrixSide I : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) ^ (2 * H) := by
    rw [Nat.mul_comm 2 H, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast publicWork_matrixSide_le C I shape
  have hMassNat : work ≤ mass * Y ^ (massDegree + 2 * H) := by
    have hWork : (work : ℝ) ≤ (mass : ℝ) * (Y : ℝ) ^ (massDegree + 2 * H) := calc
      _ ≤ (mass : ℝ) * (Y : ℝ) ^ massDegree * Mpow := hMass
      _ ≤ (mass : ℝ) * (Y : ℝ) ^ massDegree * (Y : ℝ) ^ (2 * H) :=
        mul_le_mul_of_nonneg_left (hMpow.trans hM2) (by positivity)
      _ = _ := by rw [pow_add, mul_assoc]
    exact_mod_cast hWork
  have hField := instructionFieldScale_le valid shape P correct hUnit hMassNat
  have hLog := natFieldWidth_le_of_le_pow hY hField
  have hWord : ins.word.length ≤ w * Y * work := by
    refine (publicWork_instruction_word_le C I _ hk correct).trans ?_
    change (12 + 7 * (4 * (C.levels + 1) ^ 2)) * natFieldWidth (publicWorkFieldBound C I ins) * work ≤ _
    calc
      _ ≤ (12 + 7 * (4 * (C.levels + 1) ^ 2)) *
          ((2 * (fieldCoefficient C unit mass + fieldDegree C unitDegree massDegree) + 3) * Y) * work :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLog)
      _ = _ := by unfold w instructionWordCoefficient; ring
  have hN : (N : ℝ) ≤ Mpow := by
    simpa only [N, Nat.cast_mul] using publicWork_matrix_native_le C I shape
  have hYMass : 1 ≤ (Y : ℝ) ^ massDegree := one_le_pow₀ hy
  have hCombined : ((N + work : ℕ) : ℝ) ≤ ((mass + 1 : ℕ) : ℝ) * ((Y : ℝ) ^ massDegree * Mpow) := by
    push_cast
    calc
      _ ≤ Mpow + (mass : ℝ) * (Y : ℝ) ^ massDegree * Mpow := add_le_add hN hMass
      _ ≤ (Y : ℝ) ^ massDegree * Mpow + (mass : ℝ) * (Y : ℝ) ^ massDegree * Mpow :=
        add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hYMass hMpow0) le_rfl
      _ = _ := by ring
  have hUnitR : (U : ℝ) ≤ (unit : ℝ) * (Y : ℝ) ^ unitDegree := by exact_mod_cast hUnit
  have hYpow : (Y : ℝ) ^ (unitDegree * 4 + massDegree) ≤ (Y : ℝ) ^ d :=
    pow_le_pow_right₀ hy (by dsimp [d]; omega)
  have hBase : ((4835 * U ^ 4 * (N + work) : ℕ) : ℝ) ≤ (rate : ℝ) * (Y : ℝ) ^ d * Mpow := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ ((4835 : ℕ) : ℝ) * ((unit : ℝ) * (Y : ℝ) ^ unitDegree) ^ 4 *
          (((mass + 1 : ℕ) : ℝ) * ((Y : ℝ) ^ massDegree * Mpow)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hUnitR _) (by positivity))
          hCombined (by positivity) (by positivity)
      _ = (rate : ℝ) * (Y : ℝ) ^ (unitDegree * 4 + massDegree) * Mpow := by
        rw [mul_pow, ← pow_mul, pow_add]
        unfold rate
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYpow (by positivity)) hMpow0
  have hWordR : (ins.word.length : ℝ) ≤ ((w * mass : ℕ) : ℝ) * (Y : ℝ) ^ d * Mpow := by
    have hW : (ins.word.length : ℝ) ≤ (w : ℝ) * Y * work := by exact_mod_cast hWord
    calc
      _ ≤ (w : ℝ) * Y * work := hW
      _ ≤ (w : ℝ) * Y * ((mass : ℝ) * (Y : ℝ) ^ massDegree * Mpow) :=
        mul_le_mul_of_nonneg_left hMass (by positivity)
      _ = ((w * mass : ℕ) : ℝ) * (Y : ℝ) ^ (massDegree + 1) * Mpow := by
        rw [pow_succ, Nat.cast_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (show massDegree + 1 ≤ d by dsimp [d]; omega)) (by positivity)) hMpow0
  have hBaseBound : (rate : ℝ) * (Y : ℝ) ^ d * Mpow ≤ bound := by
    dsimp only [bound]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) hMpow0
  have hUPos : 1 ≤ U := publicWorkUnit_pos C I
  change (ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) : ℝ) ≤ bound ∧
    (Ciphertext.wordWidth C I ins : ℝ) ≤ bound ∧ _
  refine ⟨?_, ?_, fun pk hp => ?_⟩
  · have ht : ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤
        4835 * U ^ 4 * (N + work) := (publicWork_tapeWidth_le_unit valid P correct).trans
      (Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right hUPos (by decide : 3 ≤ 4)))).trans
        (by omega)))
    exact (show (_ : ℝ) ≤ (_ : ℕ) by exact_mod_cast ht).trans (hBase.trans hBaseBound)
  · have ht : Ciphertext.wordWidth C I ins ≤ 4835 * U ^ 4 * (N + work) :=
      (publicWork_ciphertextWidth_le_unit valid P correct).trans
        (Nat.mul_le_mul_right _ (show 2072 * U ^ 4 ≤ 4835 * U ^ 4 by omega))
    exact (show (_ : ℝ) ≤ (_ : ℕ) by exact_mod_cast ht).trans (hBase.trans hBaseBound)
  · have active : ∀ t, ∀ S ∈ (pk.instructions.levels t).selectors, 0 < S.triples := by
      rw [hp]
      exact correct.selectors_triples_pos
    have hpk := publicWork_keyLength_le_unit valid pk active
    rw [hp] at hpk
    have hpkR : (pk.word.length : ℝ) ≤ ((4835 * U ^ 4 * (N + work) : ℕ) : ℝ) + ins.word.length := by
      exact_mod_cast hpk
    refine hpkR.trans ((add_le_add hBase hWordR).trans_eq ?_)
    change _ = bound
    unfold bound
    push_cast
    ring

theorem publicWork_widthBounds (B : SPRG.Family) (c : ℚ) (capacityFloor tapeExponent : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (hFloor : 32 ≤ capacityFloor) (hjP : 6 ≤ jP)
    (hTape : B.costExponent ≤ tapeExponent) :
    ∃ degree : ℕ, ∀ H : ℕ, minimumRootDegree B c ≤ H →
      ∃ coefficient : ℝ, 0 < coefficient ∧
        let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
        ∀ I : Instance, C.ValidInstance I → ∀ (hk : 0 < C.levels) (wirings : C.CompiledWirings I),
          let ins := (publicPlan C I (C.rows I wirings) hk).instructions
          let bound := coefficient * (I.innerY B c C.constants : ℝ) ^ degree *
            (C.matrixSide I : ℝ) ^ (2 - gamma B)
          (ins.tapeWidth F (C.groupIndex I) (C.scalarTapeWidth I) : ℝ) ≤ bound ∧
            (Ciphertext.wordWidth C I ins : ℝ) ≤ bound ∧
              ∀ pk : PublicKey C I, pk.instructions = ins → (pk.word.length : ℝ) ≤ bound := by
  obtain ⟨dUnit, hUnit⟩ := publicWork_unit_bound B c capacityFloor tapeExponent P jP hB hP hc hFloor hjP
  obtain ⟨dMass, hMass⟩ :=
    publicWork_instructionMass_bound B c capacityFloor tapeExponent P jP hB hP hc hFloor hjP hTape
  refine ⟨4 * dUnit + dMass + 1, fun H hH => ?_⟩
  let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
  have valid : C.Valid := ⟨hB, hP, hjP, hTape⟩
  obtain ⟨a, ha, hA⟩ := hUnit H hH
  obtain ⟨b, _, hG⟩ := hMass H hH
  let q := ⌈b⌉₊
  refine ⟨((4835 * a ^ 4 * (q + 1) + instructionWordCoefficient C a q dUnit dMass * q : ℕ) : ℝ),
    by positivity, fun I shape hk wirings => ?_⟩
  refine publicWork_widthBounds_at valid shape hk wirings (hA I shape) ?_
  exact (hG I shape.1 shape.2.1 shape.2.2.1 _ hk).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (by positivity)) (by positivity))

end Obfuscation.FE1

end
