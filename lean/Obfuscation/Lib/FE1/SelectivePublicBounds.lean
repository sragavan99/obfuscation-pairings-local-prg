module

public import Obfuscation.Lib.FE1.PublicWorkWidthBound
import Obfuscation.Lib.FE1.ShortSideBounds
import Obfuscation.Lib.FE1.PublicWorkMassBound
import Obfuscation.Lib.FE1.Dimensions
import Obfuscation.Proofs.lem_short_side

/-!
Checks polynomial majorants in Y for native public dimensions. These bounds
apply uniformly to the plans produced from all compiled index wirings.
Outside Lean: Mathlib's `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_natCast`,
`Nat.le_ceil`, `Finset.sum_le_sum`, and the natural power and cast laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Routing Sharing ExpGarbling

variable {C : Configuration} {I : Instance}

/-- Convert a bound with the sublinear grid factor to a polynomial in Y. -/
theorem nat_le_grid_monomial (valid : C.Valid) (shape : C.ValidInstance I)
    {a : ℝ} (ha : 0 ≤ a) {d x : ℕ}
    (h : (x : ℝ) ≤ a * (I.innerY C.generator C.compression C.constants : ℝ) ^ d *
      (C.matrixSide I : ℝ) ^ (2 - gamma C.generator)) :
    x ≤ ⌈a⌉₊ * I.innerY C.generator C.compression C.constants ^ (d + 2 * C.constants.functionRootDegree) := by
  let Y := I.innerY C.generator C.compression C.constants
  let H := C.constants.functionRootDegree
  have hM : (1 : ℝ) ≤ C.matrixSide I := by exact_mod_cast Nat.two_pow_pos (C.gridLog I)
  have hPower : (C.matrixSide I : ℝ) ^ (2 - gamma C.generator) ≤
      (C.matrixSide I : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hM
    have hGamma := (gamma_bounds C.generator valid.1.1).1
    norm_num
    exact hGamma.le
  have grid : (C.matrixSide I : ℝ) ^ (2 : ℕ) ≤ (Y : ℝ) ^ (2 * H) := by
    rw [Nat.mul_comm, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast publicWork_matrixSide_le C I shape
  suffices hReal : (x : ℝ) ≤ ((⌈a⌉₊ * I.innerY C.generator C.compression C.constants ^
      (d + 2 * C.constants.functionRootDegree) : ℕ) : ℝ) by exact_mod_cast hReal
  push_cast
  change (x : ℝ) ≤ (⌈a⌉₊ : ℝ) * (Y : ℝ) ^ (d + 2 * H)
  calc
    _ ≤ a * (Y : ℝ) ^ d * (C.matrixSide I : ℝ) ^ (2 - gamma C.generator) := h
    _ ≤ a * (Y : ℝ) ^ d * (Y : ℝ) ^ (2 * H) := by gcongr; exact hPower.trans grid
    _ = a * (Y : ℝ) ^ (d + 2 * H) := by rw [pow_add, mul_assoc]
    _ ≤ _ := by gcongr; exact Nat.le_ceil a

/-- A monomial bounds the public key, ciphertext, and encryption-tape widths. -/
theorem exists_publicWidth_monomial (valid : C.Valid) (hc : 0 < C.compression)
    (floor : 32 ≤ C.constants.capacityFloor)
    (hH : minimumRootDegree C.generator C.compression ≤ C.constants.functionRootDegree) :
    ∃ a d : ℕ, ∀ I, C.ValidInstance I → ∀ (hk : 0 < C.levels) (wires : C.CompiledWirings I),
      let ins := (publicPlan C I (C.rows I wires) hk).instructions
      let bound := a * I.innerY C.generator C.compression C.constants ^ d
      ins.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) ≤ bound ∧
      Ciphertext.wordWidth C I ins ≤ bound ∧
      ∀ pk : PublicKey C I, pk.instructions = ins → pk.word.length ≤ bound := by
  obtain ⟨d, h⟩ := publicWork_widthBounds C.generator C.compression C.constants.capacityFloor
    C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor
    valid.2.2.1 valid.2.2.2
  obtain ⟨a, ha, widths⟩ := h C.constants.functionRootDegree hH
  refine ⟨⌈a⌉₊, d + 2 * C.constants.functionRootDegree, fun I shape hk wires => ?_⟩
  obtain ⟨hTape, hCipher, hKey⟩ := widths I shape hk wires
  exact ⟨nat_le_grid_monomial valid shape ha.le hTape,
    nat_le_grid_monomial valid shape ha.le hCipher,
    fun pk hp => nat_le_grid_monomial valid shape ha.le (hKey pk hp)⟩

/-- The aggregate and emitted root columns count all grid cells. -/
theorem exists_rootColumns_monomial (valid : C.Valid) (hc : 0 < C.compression)
    (floor : 32 ≤ C.constants.capacityFloor)
    (hH : minimumRootDegree C.generator C.compression ≤ C.constants.functionRootDegree) :
    ∃ (a d : ℕ), ∀ I, C.ValidInstance I →
      C.rootColumns I ≤ a * I.innerY C.generator C.compression C.constants ^ d := by
  obtain ⟨e, _, h⟩ := lem_short_side C.generator C.compression C.constants.capacityFloor
    C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor valid.2.2.1
  obtain ⟨a, _, short⟩ := h C.constants.functionRootDegree hH
  let d := 4 * e + 16 * C.groupExponent + 17
  let H := C.constants.functionRootDegree
  refine ⟨2 * a, 2 * H + d, fun I shape => ?_⟩
  let Y := I.innerY C.generator C.compression C.constants
  have hy : 0 < Y := I.innerY_pos ..
  have bounds := short I shape.1 shape.2.1 shape.2.2.1
  have hA : AM (C.gridLog I) (C.scalarTapeWidth I) ≤ a * Y ^ d :=
    (bounds.2.2.2.1 _ List.mem_cons_self).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by dsimp [d]; omega)))
  have hE : emittedTemplates (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I) ≤ a * Y ^ d :=
    bounds.2.2.2.2.2.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hM : C.matrixSide I ≤ Y ^ H := publicWork_matrixSide_le C I shape
  unfold Configuration.rootColumns rootColumnCount
  calc
    _ ≤ (Y ^ H * Y ^ H) * (a * Y ^ d + a * Y ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul hM hM) (Nat.add_le_add hE hA)
    _ = (2 * a) * Y ^ (2 * H + d) := by rw [pow_add Y (2 * H), Nat.mul_comm 2 H, pow_mul, pow_two]; ring

/-- Uniform polynomial mass for the public instruction list, regardless of wiring. -/
theorem exists_instructionMass_monomial (valid : C.Valid) (hc : 0 < C.compression)
    (floor : 32 ≤ C.constants.capacityFloor)
    (hH : minimumRootDegree C.generator C.compression ≤ C.constants.functionRootDegree) :
    ∃ a d : ℕ, ∀ I, C.ValidInstance I → ∀ rows : C.Rows I, ∀ hk : 0 < C.levels,
      (publicPlan C I rows hk).instructions.publicWorkMass ≤
        a * I.innerY C.generator C.compression C.constants ^ d := by
  obtain ⟨d, h⟩ := publicWork_instructionMass_bound C.generator C.compression C.constants.capacityFloor
    C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor
    valid.2.2.1 valid.2.2.2
  obtain ⟨a, ha, mass⟩ := h C.constants.functionRootDegree hH
  exact ⟨⌈a⌉₊, d + 2 * C.constants.functionRootDegree, fun I shape rows hk =>
    nat_le_grid_monomial valid shape ha.le (mass I shape.1 shape.2.1 shape.2.2.1 rows hk)⟩

end Obfuscation.FE1

end
