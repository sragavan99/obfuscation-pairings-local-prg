module

public import Obfuscation.Lib.FE1.PublicWorkPrefixBudget
public import Obfuscation.Lib.FE1.PublicWorkLevelLoop

/-!
Checks the circuit gate budget obtained by adding the charges of the
encryption levels after the network prefix.
Outside Lean: Lean's natural induction and multiplication inequalities.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Circuits ScalarArithmetic SelectorNetwork

variable {C : Configuration} {I : Instance}

def encryptionGateDegree (Q : InputParity) (P : ProductCircuits) (Er Em Es : ℕ) : ℕ :=
  1 + encryptionBaseDegree Q P Er Em Es

def encryptionGateCoeff (Q : InputParity) (P : ProductCircuits) (Kr Er Km Em Ks Es : ℕ) : ℕ :=
  prefixGateCoeff Q Kr Er + 3 * LevelInput.budgetCoeff P Kr Er Km Em Ks Es

theorem LevelInput.gateCost_increment {n input : ℕ} (A : LevelInput C I n)
    (valid : C.Valid) (Q : InputParity) (P : LevelPrograms)
    (pk : PublicKey C I) (t : Fin C.levels) (plan : PublicPlan C I)
    (correct : plan.InstructionsCorrect) (hIns : pk.instructions = plan.instructions)
    {Kr Er Km Em Ks Es : ℕ}
    (hReduce : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.reduce a) ≤ Kr * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Er)
    (hMultiply : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.multiply a) ≤ Km * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Em)
    (hSelect : P.selectors.SizeBounds Ks Es) (N : Network input n) :
    let d := encryptionBaseDegree Q P.products Er Em Es
    let coeff := LevelInput.budgetCoeff P.products Kr Er Km Em Ks Es
    (A.network P pk t N).gateCost ≤ N.gateCost + (2 * coeff * publicWorkUnit C I ^ d) * pk.instructions.publicWorkMass := by
  let dL := LevelInput.budgetDegree P.products Er Em Es
  let d := encryptionBaseDegree Q P.products Er Em Es
  let B := LevelInput.budgetCoeff P.products Kr Er Km Em Ks Es
  let U := publicWorkUnit C I
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hRate := LevelInput.gateRate_le_monomial P.products Kr Er Km Em Ks Es U hU
  have hd : dL ≤ d := le_max_left ..
  have hGrow : B * U ^ dL ≤ B * U ^ d := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hU hd)
  refine (A.gateCost_publicWork P pk t valid plan correct hIns hReduce hMultiply hSelect N).trans ?_
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul (hRate.trans hGrow) (levelMass_le pk.instructions t)).trans_eq (by ring)

namespace LevelLoop

theorem run_gateCost (valid : C.Valid) (Q : InputParity) (P : LevelPrograms)
    (pk : PublicKey C I) (plan : PublicPlan C I) (correct : plan.InstructionsCorrect)
    (hIns : pk.instructions = plan.instructions) {Kr Er Km Em Ks Es : ℕ}
    (hReduce : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.reduce a) ≤ Kr * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Er)
    (hMultiply : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.multiply a) ≤ Km * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Em)
    (hSelect : P.selectors.SizeBounds Ks Es) {input : ℕ} (count t : ℕ)
    (fits : t + count ≤ C.levels) {n : ℕ} (N : Network input n) (A : LevelInput C I n) :
    let d := encryptionBaseDegree Q P.products Er Em Es
    let B := LevelInput.budgetCoeff P.products Kr Er Km Em Ks Es
    (run P pk count t fits N A).network.gateCost ≤ N.gateCost +
      count * (2 * B * publicWorkUnit C I ^ d * pk.instructions.publicWorkMass) := by
  let d := encryptionBaseDegree Q P.products Er Em Es
  let B := LevelInput.budgetCoeff P.products Kr Er Km Em Ks Es
  let cap := 2 * B * publicWorkUnit C I ^ d * pk.instructions.publicWorkMass
  change _ ≤ N.gateCost + count * cap
  induction count generalizing t n with
  | zero => simp [run]
  | succ count ih =>
    let pos : Fin C.levels := ⟨t, by omega⟩
    let M := A.network P pk pos N
    let A' := A.advance P N pk pos
    change (run P pk count (t + 1) (by omega) M A').network.gateCost ≤ _
    have hStep : M.gateCost ≤ N.gateCost + cap :=
      A.gateCost_increment valid Q P pk pos plan correct hIns hReduce hMultiply hSelect N
    exact (ih (t + 1) (by omega) M A').trans
      ((Nat.add_le_add_right hStep _).trans_eq (by rw [Nat.succ_mul]; omega))

/-- Gate charge of the prefix followed by all encryption levels. -/
theorem run_gateCost_all (valid : C.Valid) (Q : InputParity) (P : LevelPrograms)
    (pk : PublicKey C I) (plan : PublicPlan C I) (correct : plan.InstructionsCorrect)
    (hIns : pk.instructions = plan.instructions) (h : PrefixFits pk) {Kr Er Km Em Ks Es : ℕ}
    (hReduce : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.reduce a) ≤ Kr * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Er)
    (hMultiply : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.multiply a) ≤ Km * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Em)
    (hSelect : P.selectors.SizeBounds Ks Es) :
    (run P pk C.levels 0 (Nat.zero_add _).le (h.network Q P) h.levelInput).network.gateCost ≤
      encryptionGateCoeff Q P.products Kr Er Km Em Ks Es *
        publicWorkUnit C I ^ encryptionGateDegree Q P.products Er Em Es *
        (C.matrixSide I * C.nativeLength I + pk.instructions.publicWorkMass) := by
  let U := publicWorkUnit C I
  let d := encryptionBaseDegree Q P.products Er Em Es
  let A := prefixGateCoeff Q Kr Er
  let B := LevelInput.budgetCoeff P.products Kr Er Km Em Ks Es
  let N := C.matrixSide I * C.nativeLength I
  let M := pk.instructions.publicWorkMass
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hLevels : C.levels ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hPow : U ^ d ≤ U ^ (1 + d) := Nat.pow_le_pow_right hU (by omega)
  have active (t : Fin C.levels) (S : SelectionInstructions) (hS : S ∈ (pk.instructions.levels t).selectors) :
      0 < S.triples := correct.selectors_triples_pos t S (hIns ▸ hS)
  have hPrefix : (h.network Q P).gateCost ≤ (A + B) * U ^ d * (N + M) :=
    h.network_gateCost valid Q P (Km := Km) (Em := Em) hReduce hSelect active
  calc
    _ ≤ (h.network Q P).gateCost + C.levels * (2 * B * U ^ d * M) :=
      run_gateCost valid Q P pk plan correct hIns hReduce hMultiply hSelect C.levels 0 _ _ _
    _ ≤ (A + B) * U ^ (1 + d) * (N + M) + U * (2 * B * U ^ d * M) :=
      Nat.add_le_add (hPrefix.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPow)))
        (Nat.mul_le_mul_right _ hLevels)
    _ = (A + B) * U ^ (1 + d) * (N + M) + (2 * B) * U ^ (1 + d) * M := by
      rw [Nat.pow_add, pow_one]
      ring
    _ ≤ _ := by
      change _ ≤ (A + 3 * B) * U ^ (1 + d) * (N + M)
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left M N)) _).trans_eq (by ring)

end LevelLoop

end Obfuscation.FE1.PublicWorkNetwork

end
