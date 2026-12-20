module

public import Obfuscation.Lib.FE1.PublicWorkPrefix
public import Obfuscation.Lib.FE1.PublicWorkWeightBudget

/-!
Checks the gate charge of the pre-level encryption circuit, from the seed
samplers through the preliminary selector weights.
Outside Lean: Mathlib's `Polynomial.eval_eq_sum`, `Polynomial.mem_support_iff`,
`Polynomial.le_natDegree_of_ne_zero`, `Finset.sum_le_sum`, and natural power
monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Circuits ExpGarbling ScalarArithmetic SelectorNetwork

variable {C : Configuration} {I : Instance}

def encryptionBaseDegree (Q : InputParity) (P : ProductCircuits) (Er Em Es : ℕ) : ℕ :=
  max (LevelInput.budgetDegree P Er Em Es) (1 + Q.gatePolynomial.natDegree)

def prefixGateCoeff (Q : InputParity) (Kr Er : ℕ) : ℕ :=
  15 + 3 * Q.gatePolynomial.eval 1 + 2 * (Kr * 9 ^ Er)

private theorem seedCharge_le (C : Configuration) (I : Instance) :
    C.seedBlockCount I * (C.seedTapeWidth I + 2) ≤
      (3 * publicWorkUnit C I ^ 3) * (C.matrixSide I * C.nativeLength I) := by
  let U := publicWorkUnit C I
  let N := C.nativeLength I
  have hShares : C.shares I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hTypes : C.matrixTypes I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hTape : SPRG.logLength N ^ C.constants.tapeExponent ≤ U :=
    le_publicWorkUnit (by simp [N, publicWorkUnits])
  have hNU : 1 ≤ N * U := Nat.mul_pos (C.nativeLength_pos I) (publicWorkUnit_pos C I)
  have seedWidth : C.seedTapeWidth I + 2 ≤ 3 * (N * U) := by
    change N * SPRG.logLength N ^ C.constants.tapeExponent + 2 ≤ _
    have bound := Nat.mul_le_mul_left N hTape
    omega
  calc
    _ ≤ (U * U * C.matrixSide I) * (3 * (N * U)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hShares hTypes)) seedWidth
    _ = _ := by change _ = 3 * U ^ 3 * (C.matrixSide I * N); ring

private theorem evalPoly_le {a U : ℕ} (p : Polynomial ℕ) (ha : a ≤ U) (hU : 1 ≤ U) :
    p.eval a ≤ p.eval 1 * U ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum (x := a), Polynomial.eval_eq_sum (x := 1)]
  simp only [one_pow, mul_one, Polynomial.sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ha i).trans
    (Nat.pow_le_pow_right hU (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi))))

private theorem parityCharge_le (C : Configuration) (I : Instance) (Q : InputParity) :
    C.extendedWidth I * circuitGateCost (Q.circuit (C.sharingIndex I)) ≤
      (3 * Q.gatePolynomial.eval 1) * publicWorkUnit C I ^ (1 + Q.gatePolynomial.natDegree) := by
  let U := publicWorkUnit C I
  let p := Q.gatePolynomial
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hShares : C.shares I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hIndex : C.sharingIndex I ≤ U := (Nat.le_succ _).trans hShares
  have hExt : C.extendedWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  calc
    _ ≤ U * (3 * p.eval (C.sharingIndex I)) := Nat.mul_le_mul hExt (Q.gateCost_le _)
    _ ≤ U * (3 * (p.eval 1 * U ^ p.natDegree)) :=
      Nat.mul_le_mul_left U (Nat.mul_le_mul_left 3 (evalPoly_le p hIndex hU))
    _ = _ := by change _ = (3 * p.eval 1) * U ^ (1 + p.natDegree); rw [Nat.pow_add, pow_one]; ring

namespace PrefixFits

variable {pk : PublicKey C I} (h : PrefixFits pk)

theorem power_gateCost (valid : C.Valid) (Q : InputParity) (R : ScalarFamily)
    {Kr Er d : ℕ} (hDegree : max 3 (max (1 + Q.gatePolynomial.natDegree) (1 + Er)) ≤ d)
    (hReduce : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (R a) ≤ Kr * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Er) :
    (h.power Q R).gateCost ≤ (prefixGateCoeff Q Kr Er * publicWorkUnit C I ^ d) *
      (C.matrixSide I * C.nativeLength I) := by
  let U := publicWorkUnit C I
  let N := C.matrixSide I * C.nativeLength I
  let A := 3 * Q.gatePolynomial.eval 1
  let B := Kr * 9 ^ Er
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hN : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos _) (C.nativeLength_pos I)
  have hd₃ : 3 ≤ d := (le_max_left ..).trans hDegree
  have hd₂ : 2 ≤ d := (by decide : 2 ≤ 3).trans hd₃
  have hd₁ : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd₂
  have hdParity : 1 + Q.gatePolynomial.natDegree ≤ d :=
    (le_max_left ..).trans ((le_max_right ..).trans hDegree)
  have hdReduce : 1 + Er ≤ d := (le_max_right ..).trans ((le_max_right ..).trans hDegree)
  have grow (a : ℕ) {e : ℕ} (he : e ≤ d) : a * U ^ e ≤ (a * U ^ d) * N :=
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hU he)).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (a * U ^ d) hN)
  have hSeed : h.seeds.gateCost ≤ (3 * U ^ d) * N :=
    (gateCost_seedBatch pk valid h.coins h.tape).trans
      ((seedCharge_le C I).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hU hd₃))))
  have hConst : h.constants.gateCost = h.seeds.gateCost + 2 := gateCost_constantBatch _
  have hShare : (h.shares Q).gateCost = h.constants.gateCost +
      C.extendedWidth I * circuitGateCost (Q.circuit (C.sharingIndex I)) := gateCost_shareBatch Q _ _ _
  have hConstBound : 2 ≤ (2 * U ^ d) * N := by simpa only [pow_zero, mul_one] using grow 2 (Nat.zero_le d)
  have hShareBound : C.extendedWidth I * circuitGateCost (Q.circuit (C.sharingIndex I)) ≤ (A * U ^ d) * N :=
    (parityCharge_le C I Q).trans (grow A hdParity)
  have hPower := gateCost_powerBBatch R valid (pk.quad ⟨0, h.root⟩).group hReduce
    (h.shares Q) h.padFits (base (h.starts_shares Q).bound)
  have powerAdd : 2 * U * (Kr * (9 * U) ^ Er + U + 4) ≤ ((2 * B + 10) * U ^ d) * N := calc
    _ = (2 * B) * U ^ (1 + Er) + 2 * U ^ 2 + 8 * U := by
      rw [Nat.mul_pow, Nat.pow_add, pow_one]
      unfold B
      ring
    _ ≤ ((2 * B) * U ^ d) * N + (2 * U ^ d) * N + (8 * U ^ d) * N :=
      Nat.add_le_add (Nat.add_le_add (grow (2 * B) hdReduce) (grow 2 hd₂))
        (by simpa only [pow_one] using grow 8 hd₁)
    _ = _ := by ring
  change _ ≤ ((15 + A + 2 * B) * U ^ d) * N
  calc
    _ ≤ (h.shares Q).gateCost + 2 * U * (Kr * (9 * U) ^ Er + U + 4) := hPower
    _ ≤ (3 * U ^ d) * N + (2 * U ^ d) * N + (A * U ^ d) * N + ((2 * B + 10) * U ^ d) * N := by
      rw [hShare, hConst]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSeed hConstBound) hShareBound) powerAdd
    _ = _ := by ring

theorem network_gateCost (valid : C.Valid) (Q : InputParity) (P : LevelPrograms)
    {Kr Er Km Em Ks Es : ℕ}
    (hReduce : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.reduce a) ≤ Kr * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Er)
    (hSelect : P.selectors.SizeBounds Ks Es)
    (active : ∀ t, ∀ S ∈ (pk.instructions.levels t).selectors, 0 < S.triples) :
    let d := encryptionBaseDegree Q P.products Er Em Es
    let A := prefixGateCoeff Q Kr Er + LevelInput.budgetCoeff P.products Kr Er Km Em Ks Es
    (h.network Q P).gateCost ≤ A * publicWorkUnit C I ^ d *
      (C.matrixSide I * C.nativeLength I + pk.instructions.publicWorkMass) := by
  let dL := LevelInput.budgetDegree P.products Er Em Es
  let d := encryptionBaseDegree Q P.products Er Em Es
  let A := prefixGateCoeff Q Kr Er
  let B := LevelInput.budgetCoeff P.products Kr Er Km Em Ks Es
  let N := C.matrixSide I * C.nativeLength I
  let M := pk.instructions.publicWorkMass
  let U := publicWorkUnit C I
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hdL : dL ≤ d := le_max_left ..
  have hEr : Er ≤ max (max Er Em) (max (2 * P.products.gatePolynomial.natDegree) Es) :=
    (le_max_left Er Em).trans (le_max_left ..)
  have hd₃ : 3 ≤ d := (show 3 ≤ dL by unfold dL LevelInput.budgetDegree; omega).trans hdL
  have hdParity : 1 + Q.gatePolynomial.natDegree ≤ d := le_max_right ..
  have hdReduce : 1 + Er ≤ d := (show 1 + Er ≤ dL by unfold dL LevelInput.budgetDegree; omega).trans hdL
  have hPower : (h.power Q P.reduce).gateCost ≤ (A * U ^ d) * N :=
    h.power_gateCost valid Q P.reduce (max_le hd₃ (max_le hdParity hdReduce)) hReduce
  have hWeights : 110 * U * primitiveBudget Ks Es U ≤ B * U ^ d :=
    (LevelInput.weightsRate_le_monomial P.products Kr Er Km Em Ks Es U hU).trans
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hU hdL))
  calc
    _ ≤ (h.power Q P.reduce).gateCost + (110 * U * primitiveBudget Ks Es U) * M :=
      weightNetwork_cost_publicWork valid hSelect pk active (h.power Q P.reduce) tapePower
    _ ≤ A * U ^ d * N + B * U ^ d * M := Nat.add_le_add hPower (Nat.mul_le_mul_right M hWeights)
    _ ≤ _ := by
      change _ ≤ (A + B) * U ^ d * (N + M)
      simp only [Nat.add_mul, Nat.mul_add]
      omega

end PrefixFits

end Obfuscation.FE1.PublicWorkNetwork

end
