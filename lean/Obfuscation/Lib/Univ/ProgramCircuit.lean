module

public import Obfuscation.Lib.Univ.TableCircuit

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

private def normalizationCost (S n o : ℕ) : ℕ :=
  1 + decodeRegisterCodeCost S n o + (2 * S + o) + registerSiteCost S n o +
    (registerDemandCost S n o + registerTableCost S n o)

private theorem normalizeRegisters_synthesis (S n o : ℕ) :
    RegisterSynthesis (inputs (codeLength S n o))
      (routerFields (normalizedRegisterDemands (S := S) (n := n) (o := o)) ∪
        listRegisterWires (normalizedRegisterTables (S := S) (n := n) (o := o))) (normalizationCost S n o) := by
  let width := compilerRegisterWidth S n o
  let m := codeLength S n o
  let zero : RegisterFn m width := fun _ => 0
  let s := inputs m ∪ {zero}
  let A := registerCodeWires S n o
  let R := requestSourceWires S n o
  let T := registerSiteWires S n o
  have hDecode : RegisterSynthesis s A (decodeRegisterCodeCost S n o) :=
    (decodeRegisterCode_synthesis S n o).mono Set.subset_union_left Set.Subset.rfl le_rfl
  have hReq : RegisterSynthesis (s ∪ A) R (2 * S + o) :=
    (requestSourceWires_synthesis S n o).mono Set.subset_union_right Set.Subset.rfl le_rfl
  have hSites : RegisterSynthesis (s ∪ (A ∪ R)) T (registerSiteCost S n o) :=
    registerSite_synthesis (fun _ h => Or.inr (Or.inr h)) (Or.inl (Or.inr rfl))
  let Z := s ∪ ((A ∪ R) ∪ T)
  have hDemands := normalizedRegisterDemands_synthesis (s := Z)
    (fun _ h => Or.inr (Or.inl (Or.inr h))) (fun _ h => Or.inr (Or.inr h)) (Or.inl (Or.inr rfl))
  have hTables := normalizedRegisterTables_synthesis (s := Z)
    (fun _ h => Or.inr (Or.inl (Or.inl h))) (fun _ h => Or.inr (Or.inr h)) (Or.inl (Or.inr rfl))
  have hZero : RegisterSynthesis (inputs m) {zero} 1 := RegisterSynthesis.const 0
  exact (hZero.trans (((hDecode.comp hReq).comp hSites).trans (hDemands.union hTables))).mono
    Set.Subset.rfl Set.Subset.rfl (by unfold normalizationCost; omega)

private theorem normalizerCounts_le (S n o : ℕ) :
    (demandPositions S n o).length ≤ 3 * (S + n + o + 2)^2 ∧
      (tablePositions S n o).length ≤ 3 * (S + n + o + 2)^2 := by
  let b := S + n + o + 2
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hS : n + S ≤ b := by dsimp [b]; omega
  have hReq : 2 * S + o ≤ 2 * b := by dsimp [b]; omega
  have hProd := Nat.mul_le_mul hS hReq
  have hTwo : 2 * b ≤ b^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hb
  rw [show b * (2 * b) = 2 * b^2 by ring] at hProd
  rw [demandPositions_length, tablePositions_length]
  change _ ≤ 3 * b^2 ∧ _ ≤ 3 * b^2
  constructor <;> omega

private theorem normalizeRegisterCost_le {S n o : ℕ} (positive : 0 < S) :
    normalizationCost S n o ≤ compilerRegisterBudget S n o := by
  let b := S + n + o + 2
  let w := compilerRegisterWidth S n o
  let m := codeLength S n o
  let d := bridgeDepth S + 1
  let span := 2 ^ d
  let sites := bridgeSiteCount S
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hS : n + S ≤ b := by dsimp [b]; omega
  have hR : 2 * S + o ≤ 2 * b := by dsimp [b]; omega
  have hOut : S + o + 1 ≤ b := by dsimp [b]; omega
  have hReg : w ≤ 28 * b := by
    have h := Nat.log2_le_self b
    change 32 + 8 * (Nat.log2 b + 1) ≤ _
    omega
  have hB1 : 1 ≤ b := by omega
  have hB2 : 2 * b ≤ b^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hb
  have hP2 : 1 ≤ b^2 := Nat.one_le_pow _ _ hB1
  have hP3 : 1 ≤ b^3 := Nat.one_le_pow _ _ hB1
  have hP5 : 1 ≤ b^5 := Nat.one_le_pow _ _ hB1
  have h25 : b^2 ≤ b^5 := Nat.pow_le_pow_right hB1 (by decide)
  have h35 : b^3 ≤ b^5 := Nat.pow_le_pow_right hB1 (by decide)
  have hM : m ≤ 128 * b^2 :=
    (codeLength_polynomial S n o).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [b]; omega) 2))
  have hStep : w * (4 * m + 3) + 2 ≤ 2 ^ 14 * b^3 := by
    have h₁ : 4 * m + 3 ≤ 515 * b^2 := by omega
    have h₂ := Nat.mul_le_mul hReg h₁
    rw [show (28*b) * (515*b^2) = 14420*b^3 by ring] at h₂
    omega
  have hFields : 5 * S + o ≤ 5 * b := by dsimp [b]; omega
  have hDecode : decodeRegisterCodeCost S n o ≤ 2 ^ 18 * b^5 := by
    have h := Nat.mul_le_mul hFields (Nat.mul_le_mul hOut hStep)
    have he : (5 * b) * (b * (2 ^ 14 * b^3)) = 81920 * b^5 := by ring
    rw [he] at h
    change 4 + 6 * m + (5 * S + o) * ((S + o + 1) * (w * (4 * m + 3) + 2)) ≤ _
    omega
  have hSiteCost : registerSiteCost S n o ≤ 16 * b^2 := by
    have h : 5 + 3 * (2 * S + o) + 2 * (n + S) ≤ 16 * b := by omega
    unfold registerSiteCost
    exact (Nat.mul_le_mul hS h).trans_eq (by ring)
  have hSpan : span ≤ 64 * b :=
    (compilerRouterPorts_le positive).trans (Nat.mul_le_mul_left _ (by dsimp [b]; omega))
  have hSites : 4 * sites ≤ 128 * b := by
    have h : span = 2 ^ bridgeDepth S * 2 := pow_succ 2 _
    have he : sites = 2 ^ bridgeDepth S := rfl
    omega
  have ⟨hDemands, hTables⟩ := normalizerCounts_le S n o
  change (demandPositions S n o).length ≤ 3 * b^2 at hDemands
  change (tablePositions S n o).length ≤ 3 * b^2 at hTables
  have hDemandCost : registerDemandCost S n o ≤ 4096 * b^3 := by
    have h₁ : 2 * span + 3 * (demandPositions S n o).length ≤ 128 * b^2 := by omega
    have h₂ : 3 * (2 * S + o) + 12 * (n + S) + 14 ≤ 32 * b := by omega
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)
  have hTableCost : registerTableCost S n o ≤ 1024 * b^3 := by
    have h₁ : 3 + 4 * sites ≤ 132 * b := by omega
    have h₂ := Nat.mul_le_mul hTables h₁
    rw [show (3*b^2) * (132*b) = 396*b^3 by ring] at h₂
    have h13 : b ≤ b^3 :=
      (by omega : b ≤ b^2).trans (Nat.pow_le_pow_right hB1 (by decide))
    change (tablePositions S n o).length * (3 + 4 * sites) + 4 * sites ≤ _
    omega
  have hAll : normalizationCost S n o ≤ 2 ^ 20 * b^5 := by
    unfold normalizationCost
    omega
  exact hAll.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hB1 (by decide)))

/-- The frozen exponent-256 circuit bound follows from exact normalization and the
two laws identifying the router's recursive switch settings. -/
theorem universalProgramCircuitBound_of_benes (hBits : RouteBitLaw) (hStrip : RouteStrippingLaw)
    {S n o : ℕ} (positive : 0 < S) :
    (paddedUniversal S n o positive).programCircuitBound Statements.universalProgramCompilerExponent := by
  refine compilerBound_of_normalizer positive hBits hStrip
    ((normalizerCounts_le S n o).1.trans (Nat.mul_le_mul_right _ (by decide))) normalizedRegisterDemands
    normalizedRegisterTables ((normalizeRegisters_synthesis S n o).mono Set.Subset.rfl Set.Subset.rfl
      (normalizeRegisterCost_le positive)) ?_
  intro C z hNorm
  exact ⟨normalizedRegisterDemands_value positive C hNorm, normalizedRegisterTables_value positive C hNorm⟩

end Obfuscation.Universal

end
