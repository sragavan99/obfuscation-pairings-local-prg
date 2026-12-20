module

public import Obfuscation.Lib.FE1.PublicWorkFieldBounds
import Obfuscation.Proofs.lem_dims

/-!
Checks the binary-field, seed-prefix, and wiring charges in public work.
Outside Lean: Mathlib's Nat.clog_le_of_le_pow, Nat.log_le_clog,
Nat.lt_two_pow_self, Real.sq_sqrt, and natural power monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem WordParser

theorem publicWork_nativeLength_le_matrixSide (C : Configuration) (I : Instance) :
    C.nativeLength I ≤ C.matrixSide I := by
  rw [Configuration.matrixSide, Configuration.gridLog, I.routingWidth_eq C.generator C.compression C.constants]
  unfold Configuration.nativeLength Instance.nativeLength Instance.matrixWidth
  exact Nat.pow_le_pow_right (by unfold Instance.outputBase nextPowerOfTwo; positivity) (by omega)

theorem publicWork_matrixSide_le (C : Configuration) (I : Instance)
    (shape : C.ValidInstance I) :
    C.matrixSide I ≤ (I.innerY C.generator C.compression C.constants) ^ C.constants.functionRootDegree := by
  rw [Configuration.matrixSide, Configuration.gridLog, I.routingWidth_eq C.generator C.compression C.constants]
  exact (lem_dims C.generator C.compression C.constants I shape).2.2.1

theorem publicWork_message_security_le (C : Configuration) (I : Instance) :
    I.messageWidth ≤ I.innerY C.generator C.compression C.constants ∧
      I.security ≤ I.innerY C.generator C.compression C.constants := by
  unfold Instance.innerY Instance.innerYAtDepth nextPowerOfTwo
  exact ⟨(show I.messageWidth ≤ _ by omega).trans (Nat.le_pow_clog (by decide) _),
    (show I.security ≤ _ by omega).trans (Nat.le_pow_clog (by decide) _)⟩

theorem publicWork_cap_le (C : Configuration) (I : Instance) (shape : C.ValidInstance I) :
    I.functionCap ≤ (C.matrixSide I) ^ 2 := by
  have h := (lem_dims C.generator C.compression C.constants I shape).1
  rw [← I.routingWidth_eq] at h
  have hRoot := Real.sqrt_nonneg (I.functionCap : ℝ)
  have hSq := pow_le_pow_left₀ hRoot (show Real.sqrt I.functionCap ≤ C.matrixSide I by linarith) 2
  rw [Real.sq_sqrt (by positivity)] at hSq
  exact_mod_cast hSq

/-- Taking binary length eliminates the exponent of the input polynomial. -/
theorem natFieldWidth_le_of_le_pow {n a Y degree : ℕ} (hY : 0 < Y)
    (hn : n ≤ a * Y ^ degree) :
    natFieldWidth n ≤ (2 * (a + degree) + 3) * Y := by
  have hYpow : Y ≤ 2 ^ Y := Nat.lt_two_pow_self.le
  have haPow : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
  have hp : n ≤ 2 ^ ((a + degree) * Y) := calc
    _ ≤ a * Y ^ degree := hn
    _ ≤ (2 ^ a) * (2 ^ Y) ^ degree := Nat.mul_le_mul haPow (Nat.pow_le_pow_left hYpow _)
    _ = 2 ^ (a + Y * degree) := by rw [pow_add, pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul, Nat.mul_comm degree Y]
      have ha : a ≤ a * Y := by simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ Y from hY)
      omega
  have hLog : n.log2 ≤ (a + degree) * Y := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow hp)
  unfold natFieldWidth
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem publicWork_logLength_le (C : Configuration) (I : Instance) (shape : C.ValidInstance I) :
    SPRG.logLength (C.nativeLength I) ≤
      (C.constants.functionRootDegree + 2) * I.innerY C.generator C.compression C.constants := by
  let Y := I.innerY C.generator C.compression C.constants
  let H := C.constants.functionRootDegree
  have hY := I.innerY_pos C.generator C.compression C.constants
  have h : C.nativeLength I ≤ Y ^ H :=
    (publicWork_nativeLength_le_matrixSide C I).trans (publicWork_matrixSide_le C I shape)
  have hPow : Y ^ H ≤ (2 ^ Y) ^ H := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hPowPos : 0 < (2 ^ Y) ^ H := by positivity
  have hLog : SPRG.logLength (C.nativeLength I) ≤ H * Y + 2 := by
    unfold SPRG.logLength
    apply Nat.clog_le_of_le_pow
    rw [pow_add, Nat.mul_comm H Y, pow_mul]
    change C.nativeLength I + 2 ≤ (2 ^ Y) ^ H * 4
    omega
  change _ ≤ (H + 2) * Y
  rw [Nat.add_mul]
  omega

theorem publicWork_instanceWord_le (C : Configuration) (I : Instance) (shape : C.ValidInstance I) :
    I.word.length ≤ (19 + 4 * C.constants.functionRootDegree) * I.innerY C.generator C.compression C.constants := by
  let Y := I.innerY C.generator C.compression C.constants
  let H := C.constants.functionRootDegree
  have hY := I.innerY_pos C.generator C.compression C.constants
  have hSmall := publicWork_message_security_le C I
  have hSecurity : I.security ≤ 1 * Y ^ 1 := by simpa only [pow_one, one_mul] using hSmall.2
  have hMessage : I.messageWidth ≤ 1 * Y ^ 1 := by simpa only [pow_one, one_mul] using hSmall.1
  have hCap : I.functionCap ≤ 1 * Y ^ (2 * H) := by
    rw [one_mul, Nat.mul_comm 2 H, pow_mul]
    exact (publicWork_cap_le C I shape).trans (Nat.pow_le_pow_left (publicWork_matrixSide_le C I shape) _)
  have field (n : ℕ) (d : ℕ) (h : n ≤ 1 * Y ^ d) :
      (natWord n).length ≤ (2 * (1 + d) + 3) * Y :=
    (natWord_length_le_fieldWidth (le_refl n)).trans (natFieldWidth_le_of_le_pow hY h)
  have h₁ := field I.security 1 hSecurity
  have h₂ := field I.messageWidth 1 hMessage
  have h₃ := field I.functionCap (2 * H) hCap
  unfold Instance.word
  simp only [List.length_append]
  change _ ≤ (19 + 4 * H) * Y
  rw [Nat.add_mul, Nat.mul_assoc]
  rw [show (2 * (1 + 2 * H) + 3) * Y = 5 * Y + 4 * (H * Y) by ring] at h₃
  omega

def publicWorkSeedCoefficient (C : Configuration) (I : Instance) : ℕ :=
  C.shares I * C.matrixTypes I * SPRG.logLength (C.nativeLength I) ^ C.constants.tapeExponent

theorem publicWork_encryptionPrefixWidth_le (C : Configuration) (I : Instance) :
    C.encryptionPrefixWidth I ≤
      (C.padBits I + C.shares I * C.extendedWidth I) +
        publicWorkSeedCoefficient C I * (C.matrixSide I * C.nativeLength I) := by
  have hShare : C.sharingIndex I ≤ C.shares I := Nat.le_succ _
  unfold Configuration.encryptionPrefixWidth Configuration.inputSplitWidth Configuration.seedBlockCount
    Configuration.seedTapeWidth SPRG.tapeLength publicWorkSeedCoefficient
  calc
    _ ≤ (C.padBits I + C.shares I * C.extendedWidth I) +
        C.shares I * C.matrixTypes I * C.matrixSide I *
          (C.nativeLength I * SPRG.logLength (C.nativeLength I) ^ C.constants.tapeExponent) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hShare) _) _
    _ = _ := by ring

def publicWorkWiringCoefficient (C : Configuration) (I : Instance) : ℕ :=
  C.shares I * (2 * SPRG.logLength (C.nativeLength I) ^ C.constants.tapeExponent +
    C.generator.arity * SPRG.logLength (C.nativeLength I) + 2 ^ C.generator.arity)

theorem publicWork_wiringWidth_le (C : Configuration) (I : Instance) :
    C.shares I * C.wiringWidth I ≤
      publicWorkWiringCoefficient C I * (C.matrixSide I * C.nativeLength I) := by
  let m := C.nativeLength I
  let M := C.matrixSide I
  let L := SPRG.logLength m
  let d := C.generator.arity
  let e := C.constants.tapeExponent
  have hm : 1 ≤ m := C.nativeLength_pos I
  have hM : 1 ≤ M := Nat.two_pow_pos _
  have hA : SPRG.addressWidth m ≤ L := Nat.clog_mono (by decide) (le_refl _) (by omega)
  have hFramed : SPRG.publicFieldLength m e ≤ 2 * (m * L ^ e) := by
    unfold SPRG.publicFieldLength SPRG.framedWidth SPRG.tapeLength
    change Nat.clog 2 (m * L ^ e + 1) + m * L ^ e ≤ _
    have hClog : Nat.clog 2 (m * L ^ e + 1) ≤ m * L ^ e :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    omega
  have hPublic : SPRG.publicFieldLength m e ≤ (2 * L ^ e) * (M * m) := by
    calc
      _ ≤ 2 * (m * L ^ e) := hFramed
      _ ≤ M * (2 * (m * L ^ e)) := by
        simpa only [one_mul] using (Nat.mul_le_mul_right (2 * (m * L ^ e)) hM)
      _ = _ := by ring
  have hSlots : SPRG.slotWiringLength m d M ≤ (d * L + 2 ^ d) * (M * m) := by
    unfold SPRG.slotWiringLength SPRG.rowWidth
    calc
      _ ≤ M * (d * L + 2 ^ d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _)
      _ ≤ (M * (d * L + 2 ^ d)) * m := by
        simpa only [mul_one] using (Nat.mul_le_mul_left (M * (d * L + 2 ^ d)) hm)
      _ = _ := by ring
  change C.shares I * (SPRG.publicFieldLength m e + SPRG.slotWiringLength m d M) ≤
    (C.shares I * (2 * L ^ e + d * L + 2 ^ d)) * (M * m)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (2 * L ^ e) * (M * m) + (d * L + 2 ^ d) * (M * m) := Nat.add_le_add hPublic hSlots
    _ = _ := by ring

theorem publicWork_matrix_native_le (C : Configuration) (I : Instance) (shape : C.ValidInstance I) :
    (C.matrixSide I : ℝ) * C.nativeLength I ≤ (C.matrixSide I : ℝ) ^ (2 - gamma C.generator) := by
  rw [Configuration.matrixSide, Configuration.gridLog, I.routingWidth_eq C.generator C.compression C.constants]
  exact (lem_dims C.generator C.compression C.constants I shape).2.2.2.2.2.1

theorem publicWork_one_le_matrix_native (C : Configuration) (I : Instance) :
    1 ≤ (C.matrixSide I : ℝ) * C.nativeLength I := by
  have h : 1 ≤ C.matrixSide I * C.nativeLength I :=
    Nat.mul_pos (Nat.two_pow_pos _) (C.nativeLength_pos I)
  exact_mod_cast h

end Obfuscation.FE1

end
