module

public import Obfuscation.Statements.lem_node_costs
public import Obfuscation.Proofs.lem_costs
public import Obfuscation.Proofs.lem_descent_terminates
public import Obfuscation.Proofs.lem_digit_facts
public import Obfuscation.Proofs.lem_schedule

/-!
Outside Lean: Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_add`).

Proof of `lem_node_costs`, specializing the storage bounds and combining the four selector charges.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

private theorem selectorCharges_le (ℓ₁ ℓ₂ r G C : ℕ) (hZ : 0 < G * C)
    (hD : 2 ≤ digitBase r) (he : 2 * digitExponent r < payloadLength ℓ₁ ℓ₂) :
    ((selectorCharges ℓ₁ ℓ₂ r G C).total : ℝ) ≤
      (79 / 2 : ℝ) * (payloadLength ℓ₁ ℓ₂ : ℝ) * (digitBase r : ℝ) * (G * C : ℕ) := by
  let D : ℝ := digitBase r
  let L : ℝ := payloadLength ℓ₁ ℓ₂
  let e : ℝ := digitExponent r
  let Z : ℝ := (G * C : ℕ)
  have hG : 0 < G := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hZ; omega
  have hC : 0 < C := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hZ; omega
  have hGZ : (G : ℝ) ≤ Z := by
    dsimp [Z]
    exact_mod_cast (show G ≤ G * C by simpa only [Nat.mul_one] using Nat.mul_le_mul_left G hC)
  have hCZ : (C : ℝ) ≤ Z := by
    dsimp [Z]
    exact_mod_cast (show C ≤ G * C by simpa only [Nat.one_mul] using Nat.mul_le_mul_right C hG)
  have hDr : 2 ≤ D := by
    dsimp [D]
    exact_mod_cast hD
  have hL : 1 ≤ L := by
    dsimp [L]
    exact_mod_cast (show 1 ≤ payloadLength ℓ₁ ℓ₂ by unfold payloadLength; omega)
  have her : 2 * e ≤ L := by
    dsimp [e, L]
    exact_mod_cast he.le
  have hDZ : 0 ≤ D * Z := by dsimp [D, Z]; positivity
  have hLZ : 0 ≤ L * Z := by dsimp [L, Z]; positivity
  have hLD : 0 ≤ L * D := by dsimp [L, D]; positivity
  have h1 := mul_le_mul_of_nonneg_right hL hDZ
  have h2 := mul_le_mul_of_nonneg_right hDr hLZ
  have h3 := mul_le_mul_of_nonneg_right her (show 0 ≤ Z by dsimp [Z]; positivity)
  have hfield : 4 * (G : ℝ) + 2 * C ≤ 6 * Z := by linarith only [hGZ, hCZ]
  have h4 := mul_le_mul_of_nonneg_left hfield hLD
  unfold selectorCharges
  dsimp only
  rw [ite_eq_right hZ.ne']
  simp only [SelectorCharges.total, selectorFieldDrawCount, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  change D * ((G : ℝ) * C) + 32 * L * D * ((G : ℝ) * C) + 2 * e * ((G : ℝ) * C) +
    L * D * (4 * G + 2 * C) ≤ (79 / 2 : ℝ) * L * D * ((G : ℝ) * C)
  have hz : (G : ℝ) * C = Z := (Nat.cast_mul G C).symm
  rw [hz]
  linarith only [h1, h2, h3, h4]

theorem lem_node_costs : Statements.lem_node_costs := by
  intro k M m α c hd
  let s := c.schedule
  have hSchedule := lem_schedule k M m α c.setup
  have hT : s.ChargeBound α c.setup.rounds_pos := hSchedule.2.2.2.1.1
  let hA : s.Admissible := hSchedule.2.2.1.1
  have hPopulated : s.Populated M m c.setup.rounds_pos := hSchedule.2.2.2.2.2 hd
  have hbits : 0 < c.pBits := by
    have ⟨lo, hi⟩ := c.groupOrder_bounds (firstRound c.setup.rounds_pos)
    by_contra! h
    rw [show c.pBits = 0 by omega] at hi
    simp only [pow_zero] at hi
    omega
  refine ⟨hA, fun X weights hX => ⟨?_, ?_⟩⟩
  · intro node hn hN
    have hinv := (lem_descent_terminates c.setup s hA c.rootCount c.pBits
      c.rootAddresses hbits c.invocationRule weights X hX).1 node hn
    obtain ⟨hA', hDigits⟩ := lem_digit_facts c hd
    let a := c.rootAddresses node.address.root
    have hcost := lem_costs c.setup s a hA hPopulated hT
    dsimp only
    constructor
    · intro v hr
      have he := hDigits X weights hX node hn v hr
      rcases node with ⟨round, addr, S⟩
      dsimp only at hr hN hinv he a hcost ⊢
      subst round
      let D := digitBase (s.r M v)
      let L := payloadLength c.encodingLength₁ c.encodingLength₂
      let A := listFactor c.encodingLength₁ c.encodingLength₂
      refine ⟨storageCount_partition s v a S.shape, ?_, ?_⟩
      · have hzero : (0 : ℝ) ≤ 2 * (M : ℝ) ^ (s.rho v / 2) := by positivity
        exact (hcost.1 v S hinv.1 hinv.2.2.1 hN 0 hzero).1
      · intro hZ
        obtain ⟨hD, _, hsize, hEdigit, hLA⟩ := he hZ
        have hbound := (hcost.1 v S hinv.1 hinv.2.2.1 hN D hsize).2
        refine ⟨hbound.1, selectorCharges_le c.encodingLength₁ c.encodingLength₂ (s.r M v)
          (gridCount s v a S.shape) (matchingCount s v M) hZ hD hEdigit, ?_⟩
        change (79 / 2 : ℝ) * (L : ℝ) * (D : ℝ) * (privateSumCount s v a S.shape : ℝ) <
          (79 / 2 : ℝ) * ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) + 4) * (A : ℝ) *
            ((M : ℝ) ^ (-s.gammaAt v.round) * S.cellCount)
        have hcoeff : (0 : ℝ) < (79 / 2 : ℝ) * L := by dsimp [L, payloadLength]; positivity
        have hh := mul_lt_mul_of_pos_left (hbound.1.trans_le hbound.2) hcoeff
        change (79 / 2 : ℝ) * (L : ℝ) * (D : ℝ) * _ <
          (79 / 2 : ℝ) * ((2 : ℝ) ^ (1 + 7 / 128 : ℝ) + 4) * (L : ℝ) * _
        linarith only [hh]
    · intro hr
      rcases node with ⟨round, addr, S⟩
      dsimp only at hr hN hinv a hcost ⊢
      subst round
      exact hcost.2 S hinv.1 hinv.2.2.1 hN
  · intro v
    have hγ := (hSchedule.2.2.1.2.2 v).2
    have hγ' : s.gammaAt v - s.rhoBarBefore v = s.gamma := by unfold Schedule.gammaAt; ring
    refine ⟨hγ, hγ', ?_⟩
    have hM : (0 : ℝ) < M := by exact_mod_cast c.setup.rows_pos
    rw [← Real.rpow_add hM]
    congr 1
    linarith only [hγ']

end Obfuscation

end
