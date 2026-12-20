module

public import Obfuscation.Lib.FE1.PublicWorkConstruction
import Obfuscation.Lib.FE1.ShortSideBounds
import Obfuscation.Lib.FE1.Dimensions
import Obfuscation.Lib.FE1.PRFSecurity
import Obfuscation.Lib.CompilerProof.TwoStageSecurity
import Obfuscation.Proofs.lem_short_side

/-!
Outside Lean: Mathlib's `Real.one_le_rpow`, natural-power and cast laws.
Checks the uniform-in-H exponent for the base lists, omissions and selector
mass of the public instruction lists.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Sharing

theorem publicWork_instructionMass_bound
    (B : SPRG.Family) (compression : ℚ) (capacityFloor tapeExponent : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ)
    (generator : B.Valid) (pairing : P.Valid) (compression_pos : 0 < compression)
    (floor : 32 ≤ capacityFloor) (group_min : 6 ≤ jP) (tape : B.costExponent ≤ tapeExponent) :
    ∃ E : ℕ, ∀ H : ℕ, minimumRootDegree B compression ≤ H →
      ∃ coefficient : ℝ, 0 < coefficient ∧
        ∀ (I : Instance), 0 < I.security → 0 < I.messageWidth →
          0 < I.functionCap →
          let C : Configuration := ⟨B, F, P, compression, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
          ∀ (rows : C.Rows I) (hk : 0 < C.levels),
            ((publicPlan C I rows hk).instructions.publicWorkMass : ℝ) ≤
              coefficient * (I.innerY B compression C.constants : ℝ) ^ E *
                (C.matrixSide I : ℝ) ^ (2 - gamma B) := by
  obtain ⟨dP, resource⟩ := poly_eval_le_pow P.resources
  obtain ⟨dEncoding, _, hshort⟩ :=
    lem_short_side B compression capacityFloor tapeExponent P jP generator pairing compression_pos floor group_min
  let k := levelCount B
  let d := 4 * jP
  let dGroup := d * dP
  let dTemplate := 4 * dEncoding + 16 * jP + 17
  let dForest := dGroup + d * 2
  let E := dGroup + dTemplate + dForest * (k - 1)
  refine ⟨E, fun H hH => ?_⟩
  let C : Configuration := ⟨B, F, P, compression, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
  let valid : C.Valid := ⟨generator, pairing, group_min, tape⟩
  let Shape := { I : Instance // C.ValidInstance I }
  let Y (s : Shape) := s.val.innerY B compression C.constants
  let κ (s : Shape) := C.groupIndex s.val
  let Pp (s : Shape) := C.orderBits s.val
  let template (s : Shape) := templateCount (C.gridLog s.val) (C.scalarTapeWidth s.val)
    (C.groupW s.val) (C.sharingIndex s.val) (C.formulaBound s.val)
  have yPos (s : Shape) : 0 < Y s := s.val.innerY_pos ..
  obtain ⟨coef, _, bounds⟩ := hshort H hH
  have hκ : ShortSideBound Y d κ := ⟨coef, fun s =>
    (bounds s.val s.property.1 s.property.2.1 s.property.2.2.1).2.1 _ List.mem_cons_self⟩
  have hPp : ShortSideBound Y d Pp := ⟨coef, fun s =>
    (bounds s.val s.property.1 s.property.2.1 s.property.2.2.1).2.1 _
      (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have hTemplate : ShortSideBound Y dTemplate template := ⟨coef, fun s => by
    have h := (bounds s.val s.property.1 s.property.2.1 s.property.2.2.1).2.2.2.2.2.2.2
    exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  let len (side : PairingSide) (s : Shape) := F.elementLength side (κ s)
  have hLen (side : PairingSide) : ShortSideBound Y dGroup (len side) := by
    apply ((hκ.add_const yPos 2).pow dP).value_mono
    intro s
    have hLength := (pairing.2.2.2.2.2.2.1 (κ s)).2.2.2.2 side
    exact hLength.trans (((evalNatPolynomial_monotone P.resources) (by omega : κ s + 1 ≤ κ s + 2)).trans
      (resource (κ s + 2) (by omega)))
  let A (s : Shape) := listFactor (len .one s) (len .two s)
  let R (s : Shape) := forestFactor (len .one s) (len .two s) (Pp s)
  have hA : ShortSideBound Y dGroup A := by
    have temp := (((hLen .two).add ((hLen .one).scale_mul 2)).add_const yPos 3).scale_mul 2
    simpa only [A, listFactor, payloadLength, payloadShareLength, Nat.add_comm 1] using temp.add_const yPos 1
  have hR : ShortSideBound Y dForest R := by
    have temp := ((hA.mul (hPp.pow 2)).scale_mul 16).add_const yPos 8
    simpa only [R, forestFactor, Nat.add_comm 8, Nat.mul_assoc] using temp
  let massCoeff (s : Shape) := totalLengthConstant k * (2 ^ k * ((A s * template s) * R s ^ (k - 1)))
  have hProduct : ShortSideBound Y E massCoeff :=
    (((hA.mul hTemplate).mul (hR.pow (k - 1))).scale_mul (2 ^ k)).scale_mul (totalLengthConstant k)
  obtain ⟨Q, hQ⟩ := hProduct
  refine ⟨((1 + k + (1 + k) * (6 * k + Q) : ℕ) : ℝ), by positivity, ?_⟩
  intro I security message cap
  let shape : C.ValidInstance I := ⟨security, message, cap, generator.1, generator.2.1,
    compression_pos, floor, hH⟩
  dsimp only
  intro rows hk
  let c := publicWork_construction valid shape rows
  let s : Shape := ⟨I, shape⟩
  let Mpow := (C.matrixSide I : ℝ) ^ (2 - gamma B)
  have hMpow : 1 ≤ Mpow := by
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ C.matrixSide I from Nat.two_pow_pos _)
    · have h := gamma_bounds B generator.1
      linarith only [h.2.1, h.2.2]
  have hy : (1 : ℝ) ≤ (Y s : ℝ) ^ E := by
    exact_mod_cast Nat.one_le_pow E (Y s) (yPos s)
  have hbase : 1 ≤ (Y s : ℝ) ^ E * Mpow :=
    one_le_mul_of_one_le_of_one_le hy hMpow
  have hProductReal : (massCoeff s : ℝ) ≤ Q * (Y s : ℝ) ^ E := by exact_mod_cast hQ s
  have listBound : c.listLengthBound ≤ ((6 * k + Q : ℕ) : ℝ) * ((Y s : ℝ) ^ E * Mpow) := by
    have eq : c.listLengthBound = 6 * (k : ℝ) + (massCoeff s : ℝ) * Mpow := by
      have h := publicWork_listLengthBound_eq valid shape rows
      change c.listLengthBound =
        6 * (k : ℝ) + (totalLengthConstant k : ℝ) * (A s : ℝ) *
          ((template s * 2 ^ k : ℕ) : ℝ) * (R s : ℝ) ^ (k - 1) * Mpow at h
      rw [h]
      dsimp only [massCoeff]
      push_cast
      ring
    calc
      _ = 6 * (k : ℝ) + (massCoeff s : ℝ) * Mpow := eq
      _ ≤ 6 * (k : ℝ) * ((Y s : ℝ) ^ E * Mpow) + (Q * (Y s : ℝ) ^ E) * Mpow :=
        add_le_add (le_mul_of_one_le_right (by positivity) hbase)
          (mul_le_mul_of_nonneg_right hProductReal (zero_le_one.trans hMpow))
      _ = _ := by push_cast; ring
  have hm := publicWork_instructionMass valid shape rows hk
  change ((publicPlan C I rows hk).instructions.publicWorkMass : ℝ) ≤
    ((1 + k + (1 + k) * (6 * k + Q) : ℕ) : ℝ) * (Y s : ℝ) ^ E * Mpow
  change ((publicPlan C I rows hk).instructions.publicWorkMass : ℝ) ≤
    1 + k + (1 + k) * c.listLengthBound at hm
  calc
    _ ≤ 1 + k + (1 + k) * c.listLengthBound := hm
    _ ≤ (1 + k) * ((Y s : ℝ) ^ E * Mpow) +
        (1 + k) * (((6 * k + Q : ℕ) : ℝ) * ((Y s : ℝ) ^ E * Mpow)) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hbase)
        (mul_le_mul_of_nonneg_left listBound (by positivity))
    _ = _ := by push_cast; ring

end Obfuscation.FE1

end
