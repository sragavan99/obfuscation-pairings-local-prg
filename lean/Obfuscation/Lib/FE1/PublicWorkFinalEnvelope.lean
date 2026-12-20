module

public import Obfuscation.Lib.FE1.PublicWorkWidthBound
import Obfuscation.Lib.FE1.PublicWorkMassBound
import Obfuscation.Lib.FE1.Dimensions

/-!
Outside Lean: Mathlib's `Real.one_le_rpow`, finite natural powers and
monotonicity of multiplication.
Checks a common exponent and coefficient for the three serialized widths
and the encryption circuit's input ports, output ports, and gate budget.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

theorem publicWork_finalEnvelope (B : SPRG.Family) (c : ℚ) (capacityFloor tapeExponent : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (hFloor : 32 ≤ capacityFloor) (hjP : 6 ≤ jP)
    (hTape : B.costExponent ≤ tapeExponent) (A e : ℕ) :
    ∃ degree : ℕ, ∀ H : ℕ, minimumRootDegree B c ≤ H →
      ∃ coefficient : ℝ, 0 < coefficient ∧
        let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
        ∀ (I : Instance), C.ValidInstance I → ∀ (hk : 0 < C.levels) (wirings : C.CompiledWirings I),
          let ins := (publicPlan C I (C.rows I wirings) hk).instructions
          let tape := ins.tapeWidth F (C.groupIndex I) (C.scalarTapeWidth I)
          let ct := Ciphertext.wordWidth C I ins
          let bound := coefficient * (I.innerY B c C.constants : ℝ) ^ degree *
            (C.matrixSide I : ℝ) ^ (2 - gamma B)
          (tape : ℝ) ≤ bound ∧ (ct : ℝ) ≤ bound ∧
          (∀ pk : PublicKey C I, pk.instructions = ins → (pk.word.length : ℝ) ≤ bound) ∧
          ∀ z : ℕ, z ≤ I.messageWidth + tape + 2 * ct +
              A * publicWorkUnit C I ^ e * (C.matrixSide I * C.nativeLength I + ins.publicWorkMass) →
            (z : ℝ) ≤ bound := by
  obtain ⟨dWidth, widths⟩ := publicWork_widthBounds B c capacityFloor tapeExponent P jP
    hB hP hc hFloor hjP hTape
  obtain ⟨dUnit, units⟩ := publicWork_unit_bound B c capacityFloor tapeExponent P jP hB hP hc hFloor hjP
  obtain ⟨dMass, masses⟩ := publicWork_instructionMass_bound B c capacityFloor tapeExponent P jP
    hB hP hc hFloor hjP hTape
  let d := max dWidth (max 1 (dUnit * e + dMass))
  refine ⟨d, fun H hH => ?_⟩
  obtain ⟨w, hw, hWidths⟩ := widths H hH
  obtain ⟨u, _, hUnits⟩ := units H hH
  obtain ⟨m, hm, hMasses⟩ := masses H hH
  let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
  let rate : ℝ := (A : ℝ) * (u : ℝ) ^ e * (m + 1)
  let coef : ℝ := 3 * w + 1 + rate
  have rate_nonneg : 0 ≤ rate := by dsimp [rate]; positivity
  have coef_pos : 0 < coef := by dsimp [coef]; linarith
  refine ⟨coef, coef_pos, fun I shape hk wirings => ?_⟩
  let ins := (publicPlan C I (C.rows I wirings) hk).instructions
  let tape := ins.tapeWidth F (C.groupIndex I) (C.scalarTapeWidth I)
  let ct := Ciphertext.wordWidth C I ins
  let U := publicWorkUnit C I
  let N := C.matrixSide I * C.nativeLength I
  let Y : ℝ := I.innerY B c C.constants
  let Mpow : ℝ := (C.matrixSide I : ℝ) ^ (2 - gamma B)
  let scale := Y ^ d * Mpow
  have hYN : 1 ≤ I.innerY B c C.constants := I.innerY_pos B c C.constants
  have hY : 1 ≤ Y := by
    change (1 : ℝ) ≤ (I.innerY B c C.constants : ℝ)
    exact_mod_cast hYN
  have hM : 1 ≤ Mpow := by
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ C.matrixSide I from Nat.two_pow_pos _)
    · have gamma := gamma_bounds B hB.1
      linarith only [gamma.2.1, gamma.2.2]
  have hM0 := zero_le_one.trans hM
  have hY0 := zero_le_one.trans hY
  have hScale : 0 ≤ scale := mul_nonneg (pow_nonneg hY0 _) hM0
  have lift (degree : ℕ) (hDegree : degree ≤ d) (k : ℝ) (hk : 0 ≤ k) :
      k * Y ^ degree * Mpow ≤ k * scale := by
    unfold scale
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY hDegree) hk) hM0
  obtain ⟨hTape, hCt, hKey⟩ := hWidths I shape hk wirings
  have w_le : w ≤ coef := by dsimp [coef]; linarith
  have width_lift {x : ℕ} (hx : (x : ℝ) ≤ w * Y ^ dWidth * Mpow) : (x : ℝ) ≤ w * scale :=
    hx.trans (lift dWidth (le_max_left ..) w hw.le)
  have tapeBound : (tape : ℝ) ≤ w * scale := width_lift hTape
  have ctBound : (ct : ℝ) ≤ w * scale := width_lift hCt
  have keyBound (pk : PublicKey C I) (hp : pk.instructions = ins) : (pk.word.length : ℝ) ≤ w * scale :=
    width_lift (hKey pk hp)
  change (tape : ℝ) ≤ coef * Y ^ d * Mpow ∧ (ct : ℝ) ≤ coef * Y ^ d * Mpow ∧
    (∀ pk : PublicKey C I, pk.instructions = ins → (pk.word.length : ℝ) ≤ coef * Y ^ d * Mpow) ∧
    ∀ z : ℕ, z ≤ I.messageWidth + tape + 2 * ct + A * U ^ e * (N + ins.publicWorkMass) →
      (z : ℝ) ≤ coef * Y ^ d * Mpow
  rw [mul_assoc coef]
  refine ⟨tapeBound.trans (mul_le_mul_of_nonneg_right w_le hScale),
    ctBound.trans (mul_le_mul_of_nonneg_right w_le hScale),
    fun pk hp => (keyBound pk hp).trans (mul_le_mul_of_nonneg_right w_le hScale), ?_⟩
  intro z hz
  have msg : (I.messageWidth : ℝ) ≤ scale := by
    have msgY : (I.messageWidth : ℝ) ≤ Y := Nat.cast_le.mpr (publicWork_message_security_le C I).1
    have dPos : 1 ≤ d := (le_max_left 1 _).trans (le_max_right _ _)
    have hPower : Y ≤ Y ^ d := by simpa only [pow_one] using pow_le_pow_right₀ hY dPos
    exact (msgY.trans hPower).trans (le_mul_of_one_le_right (pow_nonneg hY0 _) hM)
  have hN : (N : ℝ) ≤ Mpow := by
    simpa only [N, Nat.cast_mul] using publicWork_matrix_native_le C I shape
  have hMass : (ins.publicWorkMass : ℝ) ≤ m * Y ^ dMass * Mpow :=
    hMasses I shape.1 shape.2.1 shape.2.2.1 (C.rows I wirings) hk
  have hCounts : ((N + ins.publicWorkMass : ℕ) : ℝ) ≤ (m + 1) * Y ^ dMass * Mpow := by
    have grow : Mpow ≤ Y ^ dMass * Mpow := le_mul_of_one_le_left hM0 (one_le_pow₀ hY)
    push_cast
    calc
      _ ≤ Y ^ dMass * Mpow + m * Y ^ dMass * Mpow := add_le_add (hN.trans grow) hMass
      _ = _ := by ring
  have hUnit : (U : ℝ) ≤ (u : ℝ) * Y ^ dUnit := by
    have h : (U : ℝ) ≤ ((u * (I.innerY B c C.constants) ^ dUnit : ℕ) : ℝ) := Nat.cast_le.mpr (hUnits I shape)
    simpa only [Y, Nat.cast_mul, Nat.cast_pow] using h
  have increment : ((A * U ^ e * (N + ins.publicWorkMass) : ℕ) : ℝ) ≤ rate * scale := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (A : ℝ) * ((u : ℝ) * Y ^ dUnit) ^ e * ((m + 1) * Y ^ dMass * Mpow) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hUnit _) (by positivity))
          hCounts (by positivity) (by positivity)
      _ = rate * Y ^ (dUnit * e + dMass) * Mpow := by
        rw [mul_pow, ← pow_mul, pow_add]
        unfold rate
        ring
      _ ≤ rate * scale := lift _ ((le_max_right 1 _).trans (le_max_right _ _)) rate rate_nonneg
  have hzR : (z : ℝ) ≤ ((I.messageWidth + tape + 2 * ct : ℕ) : ℝ) +
      ((A * U ^ e * (N + ins.publicWorkMass) : ℕ) : ℝ) := by exact_mod_cast hz
  have ports : ((I.messageWidth + tape + 2 * ct : ℕ) : ℝ) =
      (I.messageWidth : ℝ) + tape + 2 * ct := by push_cast; rfl
  rw [ports] at hzR
  refine hzR.trans ?_
  calc
    _ ≤ scale + w * scale + 2 * (w * scale) + rate * scale :=
      add_le_add (add_le_add (add_le_add msg tapeBound)
        (mul_le_mul_of_nonneg_left ctBound (by positivity))) increment
    _ = coef * scale := by unfold coef; ring

end Obfuscation.FE1

end
