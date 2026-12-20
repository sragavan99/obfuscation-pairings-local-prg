module

public import Obfuscation.Lib.FE1.PublicWorkLevel
public import Obfuscation.Lib.FE1.PublicWorkLevelProductBudget
public import Obfuscation.Lib.FE1.PublicWorkSelectorBounds

/-!
Checks that the gates and registers added at a level are bounded by a
polynomial in the common work unit times the instruction mass at that level.
Outside Lean: Lean's natural inequalities, list sum laws, and ring normalization.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Circuits ScalarArithmetic SelectorNetwork

variable {C : Configuration} {I : Instance}

/-- Local charge for the base lists and the selectors entering and leaving a level. -/
def levelMass {k : ℕ} (ins : InstructionList k) (t : Fin k) : ℕ :=
  1 + (ins.levels t).first.size + (ins.levels t).second.size +
    ((ins.levels t).selectors.map SelectionInstructions.publicWorkMass).sum +
    ((ins.incoming t).map SelectionInstructions.publicWorkMass).sum

theorem levelMass_pos {k : ℕ} (ins : InstructionList k) (t : Fin k) : 0 < levelMass ins t := by
  unfold levelMass
  omega

theorem levelMass_le {k : ℕ} (ins : InstructionList k) (t : Fin k) :
    levelMass ins t ≤ 2 * ins.publicWorkMass := by
  have h := ins.levelSize_le_publicWorkMass t
  have hIn := ins.incomingMass_le_publicWorkMass t
  unfold levelMass
  omega

private theorem listCharge {X : Type} (xs : List X) (f g : X → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B * g x) : (xs.map f).sum ≤ B * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using
      Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem outgoing_mem {pk : PublicKey C I} {t : Fin C.levels} {S : SelectionInstructions}
    (hS : S ∈ LevelInput.outgoing pk t) : S ∈ (pk.instructions.levels t).selectors := by
  unfold LevelInput.outgoing at hS
  split at hS
  · exact hS
  · simp at hS

private theorem outgoingMass_le (pk : PublicKey C I) (t : Fin C.levels) :
    ((LevelInput.outgoing pk t).map SelectionInstructions.publicWorkMass).sum ≤ levelMass pk.instructions t := by
  unfold LevelInput.outgoing levelMass
  split
  · omega
  · simp

private theorem levelWidths_le (valid : C.Valid) (pk : PublicKey C I) (t : Fin C.levels)
    (active : ∀ s, ∀ S ∈ (pk.instructions.levels s).selectors, 0 < S.triples) :
    let U := publicWorkUnit C I
    let L := levelMass pk.instructions t
    pk.instructions.firstWidth (C := C) (I := I) t ≤ 115 * U ^ 2 * L ∧
      pk.instructions.secondWidth (C := C) (I := I) t ≤ 115 * U * L := by
  let ins := pk.instructions
  let F := C.pairing
  let κ := C.groupIndex I
  let U := publicWorkUnit C I
  let L := levelMass ins t
  let A := InstructionList.publicWorkRowFactor F κ
  let B := 1 + 8 * SelectorPayloadLength F κ + SelectorPayWidth F κ
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hRoot : C.rootBlocks I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hA : A ≤ 115 * U := publicWork_rowFactor_le_unit (I := I) valid
  have hAB : A = 4 + B := by dsimp [A, B, InstructionList.publicWorkRowFactor]; omega
  have hL : 1 ≤ L := levelMass_pos _ _
  have hInActive (S : SelectionInstructions) (hS : S ∈ ins.incoming t) :
      0 < S.publicWorkMass := S.publicWorkMass_pos (ins.incoming_triples_pos active t S hS)
  have leftLocal (S : SelectionInstructions) (hS : S ∈ ins.incoming t) :
      S.leftCount F κ ≤ B * S.publicWorkMass := by
    have hm := hInActive S hS
    rw [SelectionInstructions.leftCount, ← mul_comm S.digitBase S.triples]
    change 1 + S.publicWorkMass * (8 * SelectorPayloadLength F κ + SelectorPayWidth F κ) ≤ _
    calc
      _ ≤ S.publicWorkMass + S.publicWorkMass * (8 * SelectorPayloadLength F κ + SelectorPayWidth F κ) :=
        Nat.add_le_add_right hm _
      _ = _ := by dsimp [B]; ring
  have rightLocal (S : SelectionInstructions) (hS : S ∈ ins.incoming t) :
      S.rightCount F κ ≤ B * S.publicWorkMass := by
    have hm := hInActive S hS
    rw [SelectionInstructions.rightCount, ← mul_comm S.digitBase S.triples]
    change 1 + S.publicWorkMass * (4 * SelectorPayloadLength F κ + SelectorPayWidth F κ) ≤ _
    calc
      _ ≤ S.publicWorkMass + S.publicWorkMass * (8 * SelectorPayloadLength F κ + SelectorPayWidth F κ) :=
        Nat.add_le_add hm (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by dsimp [B]; ring
  let M := ((ins.incoming t).map SelectionInstructions.publicWorkMass).sum
  have hFirst : (ins.levels t).first.size ≤ L := by unfold L levelMass; omega
  have hSecond : (ins.levels t).second.size ≤ L := by unfold L levelMass; omega
  have hM : M ≤ L := by unfold M L levelMass; omega
  have hMul : B * M ≤ B * L := Nat.mul_le_mul_left _ hM
  have hLeft := listCharge (ins.incoming t) (fun S => S.leftCount F κ) SelectionInstructions.publicWorkMass B leftLocal
  have hRight := listCharge (ins.incoming t) (fun S => S.rightCount F κ) SelectionInstructions.publicWorkMass B rightLocal
  change (_ : ℕ) ≤ B * M at hLeft hRight
  have firstBase : max 3 ((ins.levels t).first.size +
      ((ins.incoming t).map fun S => S.leftCount F κ).sum) ≤ A * L := by
    rw [hAB, Nat.add_mul]
    exact max_le (by omega) (by omega)
  have secondBase : max 3 ((ins.levels t).second.size +
      ((ins.incoming t).map fun S => S.rightCount F κ).sum) ≤ A * L := by
    rw [hAB, Nat.add_mul]
    exact max_le (by omega) (by omega)
  change ins.firstCount F κ (C.rootBlocks I) t ≤ 115 * U ^ 2 * L ∧
    ins.secondCount F κ t ≤ 115 * U * L
  have firstRoot : U * (A * L) ≤ 115 * U ^ 2 * L :=
    (Nat.mul_le_mul_left U (Nat.mul_le_mul_right L hA)).trans_eq (by ring)
  constructor
  · unfold InstructionList.firstCount
    split
    · exact (Nat.mul_le_mul hRoot firstBase).trans firstRoot
    · exact firstBase.trans ((show A * L ≤ U * (A * L) by simpa only [one_mul] using Nat.mul_le_mul_right (A * L) hU).trans firstRoot)
  · exact secondBase.trans (Nat.mul_le_mul_right L hA)

private theorem levelJobCounts_le (valid : C.Valid) (pk : PublicKey C I) (t : Fin C.levels)
    (active : ∀ s, ∀ S ∈ (pk.instructions.levels s).selectors, 0 < S.triples) :
    let U := publicWorkUnit C I
    let L := levelMass pk.instructions t
    let u := pk.instructions.firstWidth (C := C) (I := I) t
    let v := pk.instructions.secondWidth (C := C) (I := I) t
    baseJobCount pk t ≤ 230 * U ^ 2 * L ∧ 3 + 3 * u + 6 * v ≤ 1038 * U ^ 2 * L := by
  let U := publicWorkUnit C I
  let L := levelMass pk.instructions t
  let u := pk.instructions.firstWidth (C := C) (I := I) t
  let v := pk.instructions.secondWidth (C := C) (I := I) t
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hU2 : U ≤ U ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 2)
  have hL : 1 ≤ L := levelMass_pos _ _
  have hUL : 1 ≤ U ^ 2 * L := Nat.mul_pos (Nat.pow_pos hU) hL
  obtain ⟨hu, hv⟩ := levelWidths_le valid pk t active
  change u ≤ 115 * U ^ 2 * L at hu
  change v ≤ 115 * U * L at hv
  have hv' := hv.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 115 hU2))
  change baseJobCount pk t ≤ 230 * U ^ 2 * L ∧ 3 + 3 * u + 6 * v ≤ 1038 * U ^ 2 * L
  constructor
  · refine (baseJobCount_le pk t).trans ?_
    rw [Nat.mul_assoc 230]
    rw [Nat.mul_assoc 115] at hu hv'
    exact show u + v ≤ 230 * (U ^ 2 * L) by omega
  · rw [Nat.mul_assoc 1038]
    rw [Nat.mul_assoc 115] at hu hv'
    omega

namespace LevelInput

variable {n input : ℕ} (A : LevelInput C I n) (P : LevelPrograms) (pk : PublicKey C I) (t : Fin C.levels)

theorem width_publicWork (valid : C.Valid)
    (active : ∀ s, ∀ S ∈ (pk.instructions.levels s).selectors, 0 < S.triples) :
    A.width P pk t ≤ n + (3000 * publicWorkUnit C I ^ 3) * levelMass pk.instructions t := by
  let U := publicWorkUnit C I
  let L := levelMass pk.instructions t
  let u := pk.instructions.firstWidth (C := C) (I := I) t
  let v := pk.instructions.secondWidth (C := C) (I := I) t
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hU13 : U ≤ U ^ 3 := by simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 3)
  have hU23 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right hU (by decide)
  have hL : 1 ≤ L := levelMass_pos _ _
  obtain ⟨hBase, hQuad⟩ := levelJobCounts_le valid pk t active
  change baseJobCount pk t ≤ (230 * U ^ 2) * L at hBase
  change 3 + 3 * u + 6 * v ≤ (1038 * U ^ 2) * L at hQuad
  have hRows : rowWidth C I n ≤ n + (6 * U ^ 3) * L := by
    rw [rowWidth, Network.batchWidth_eq]
    apply Nat.add_le_add_left
    exact (Nat.mul_le_mul_left 6 ((selectorGroupWidths_le_unit (I := I) valid).1.trans hU13)).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (6 * U ^ 3) hL)
  have hProduct : productWidth pk t n ≤ rowWidth C I n + (230 * U ^ 3) * L := calc
    _ ≤ rowWidth C I n + baseJobCount pk t * U := registerWidth_levelProducts_le valid pk t _
    _ ≤ rowWidth C I n + ((230 * U ^ 2) * L) * U :=
      Nat.add_le_add_left (Nat.mul_le_mul_right U hBase) _
    _ = _ := by ring
  have hQuadratic : A.quadWidth P pk t ≤ productWidth pk t n + (2076 * U ^ 3) * L := calc
    _ ≤ productWidth pk t n + (3 + 3 * u + 6 * v) * (2 * U) :=
      (A.quadInput P pk t).registerWidth_publicWork valid
    _ ≤ productWidth pk t n + ((1038 * U ^ 2) * L) * (2 * U) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (2 * U) hQuad) _
    _ = _ := by ring
  have hSelect : A.width P pk t ≤ A.quadWidth P pk t + (512 * U ^ 3) * L := calc
    _ ≤ A.quadWidth P pk t + (512 * U ^ 2) * (((outgoing pk t).map SelectionInstructions.publicWorkMass).sum) :=
      selectorFoldWidth_publicWork (I := I) valid _ _ (fun S hS => active t S (outgoing_mem hS))
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 512 hU23) (outgoingMass_le pk t)) _
  calc
    _ ≤ n + (6 * U ^ 3) * L + (230 * U ^ 3) * L + (2076 * U ^ 3) * L + (512 * U ^ 3) * L :=
      hSelect.trans (Nat.add_le_add_right (hQuadratic.trans
        (Nat.add_le_add_right (hProduct.trans (Nat.add_le_add_right hRows _)) _)) _)
    _ ≤ _ := by
      change n + 6 * U ^ 3 * L + 230 * U ^ 3 * L + 2076 * U ^ 3 * L + 512 * U ^ 3 * L ≤ n + 3000 * U ^ 3 * L
      simp only [Nat.mul_assoc]
      omega

/-- Additive gate charge before collecting the coefficients into a single monomial. -/
def gateRate (Q : ProductCircuits) (Kr Er Km Em Ks Es U : ℕ) : ℕ :=
  6 * (Kr * (9 * U) ^ Er) +
  (230 * U ^ 2) * (3 * Q.gatePolynomial.eval 16 * U ^ (2 * Q.gatePolynomial.natDegree) + Kr * (9 * U) ^ Er) +
  (1038 * U ^ 2) * (21 * U + Km * (11 * U) ^ Em) +
  2000 * U * primitiveBudget Ks Es U

theorem gateCost_publicWork (valid : C.Valid) (plan : PublicPlan C I)
    (correct : plan.InstructionsCorrect) (hIns : pk.instructions = plan.instructions)
    {Kr Er Km Em Ks Es : ℕ}
    (hReduce : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.reduce a) ≤ Kr * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Er)
    (hMultiply : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (P.multiply a) ≤ Km * (2 * (inputWidth a + outputWidth a) + w + 4) ^ Em)
    (hSelectors : P.selectors.SizeBounds Ks Es) (N : Network input n) :
    (A.network P pk t N).gateCost ≤ N.gateCost +
      gateRate P.products Kr Er Km Em Ks Es (publicWorkUnit C I) * levelMass pk.instructions t := by
  let U := publicWorkUnit C I
  let L := levelMass pk.instructions t
  let R := Kr * (9 * U) ^ Er
  let M := Km * (11 * U) ^ Em
  let D := 3 * P.products.gatePolynomial.eval 16 * U ^ (2 * P.products.gatePolynomial.natDegree) + R
  let Y := 21 * U + M
  let S := 2000 * U * primitiveBudget Ks Es U
  let G := (pk.quad t).group
  let N₁ := A.rowNetwork P pk t N
  let N₂ := A.productNetwork P pk t N
  let N₃ := A.quadNetwork P pk t N
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hL : 1 ≤ L := levelMass_pos _ _
  have hScalar := (selectorGroupWidths_le_unit (I := I) valid).1
  have hTape : C.scalarTapeWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have active (s : Fin C.levels) (T : SelectionInstructions) (hT : T ∈ (pk.instructions.levels s).selectors) :
      0 < T.triples := correct.selectors_triples_pos s T (hIns ▸ hT)
  have bounds (T : SelectionInstructions) (hT : T ∈ outgoing pk t) :
      T.matchingCap ≤ C.matrixSide I := selectors_matchCap_le correct t T (hIns ▸ outgoing_mem hT)
  obtain ⟨hBase, hQuad⟩ := levelJobCounts_le valid pk t active
  change baseJobCount pk t ≤ (230 * U ^ 2) * L at hBase
  have reduceSize := hReduce (powerBParameters G (C.scalarTapeWidth I)) _ G.order_fits
  change circuitSize (P.reduce (powerBParameters G (C.scalarTapeWidth I))) ≤
    Kr * (2 * (C.scalarTapeWidth I + C.pairing.scalarLength (C.groupIndex I)) +
      C.pairing.scalarLength (C.groupIndex I) + 4) ^ Er at reduceSize
  have reduceGates : circuitGateCost (P.reduce (powerBParameters G (C.scalarTapeWidth I))) ≤ R :=
    (circuitGateCost_le_circuitSize _).trans
      (reduceSize.trans (Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left (by omega) Er)))
  have hRows : N₁.gateCost ≤ N.gateCost + (6 * R) * L := by
    unfold N₁ rowNetwork
    rw [gateCost_rowBatch]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left 6 reduceGates).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (6 * R) hL)) _
  have hProducts : N₂.gateCost ≤ N₁.gateCost + ((230 * U ^ 2) * D) * L := calc
    _ ≤ N₁.gateCost + baseJobCount pk t * D :=
      gateCost_levelProducts_le valid plan correct P.products P.reduce hReduce pk hIns t _ N₁
    _ ≤ N₁.gateCost + ((230 * U ^ 2) * L) * D :=
      Nat.add_le_add_left (Nat.mul_le_mul_right D hBase) _
    _ = _ := by ring
  have hQuadratic : N₃.gateCost ≤ N₂.gateCost + ((1038 * U ^ 2) * Y) * L := calc
    _ ≤ N₂.gateCost + _ :=
      (A.quadInput P pk t).gateCost_network_publicWork valid P.multiply hMultiply rfl N₂
    _ ≤ N₂.gateCost + ((1038 * U ^ 2) * L) * Y :=
      Nat.add_le_add_left (Nat.mul_le_mul_right Y hQuad) _
    _ = _ := by ring
  have hOutgoing : (A.network P pk t N).gateCost ≤ N₃.gateCost + S * L :=
    (selectorFold_cost_publicWork hSelectors valid G (pk.quad (nextLevel t)).group _ N₃ _
      (fun T hT => active t T (outgoing_mem hT)) bounds).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left S (outgoingMass_le pk t)) _)
  calc
    _ ≤ N.gateCost + (6 * R) * L + ((230 * U ^ 2) * D) * L + ((1038 * U ^ 2) * Y) * L + S * L :=
      hOutgoing.trans (Nat.add_le_add_right (hQuadratic.trans
        (Nat.add_le_add_right (hProducts.trans (Nat.add_le_add_right hRows _)) _)) _)
    _ = _ := by change _ = N.gateCost + (6 * R + 230 * U ^ 2 * D + 1038 * U ^ 2 * Y + S) * L; ring

/-- An exponent depending only on the selected circuit families. -/
def budgetDegree (Q : ProductCircuits) (Er Em Es : ℕ) : ℕ :=
  3 + max (max Er Em) (max (2 * Q.gatePolynomial.natDegree) Es)

/-- Common coefficient for gate and register estimates, including the early weights. -/
def budgetCoeff (Q : ProductCircuits) (Kr Er Km Em Ks Es : ℕ) : ℕ :=
  3000 + 6 * (Kr * 9 ^ Er) +
  230 * (3 * Q.gatePolynomial.eval 16 + Kr * 9 ^ Er) +
  1038 * (21 + Km * 11 ^ Em) + 2000 * (Ks * 40 ^ Es + 4)

private theorem scaledPower {U e d : ℕ} (hU : 1 ≤ U) (he : e ≤ d) (K B : ℕ) :
    K * (B * U) ^ e ≤ (K * B ^ e) * U ^ d := by
  rw [Nat.mul_pow, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU he)

theorem primitiveBudget_le_monomial {U e d : ℕ} (hU : 1 ≤ U) (hD : 1 ≤ d) (he : e ≤ d) (K : ℕ) :
    primitiveBudget K e U ≤ (K * 40 ^ e + 4) * U ^ d := by
  have hp : U ≤ U ^ d := by simpa only [pow_one] using Nat.pow_le_pow_right hU hD
  have hBase : 20 * (U + 1) ≤ 40 * U := by omega
  unfold primitiveBudget
  calc
    _ ≤ K * (40 * U) ^ e + (U + 3) := by
      simpa only [Nat.add_assoc] using
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hBase e)) U) 3
    _ ≤ (K * 40 ^ e) * U ^ d + 4 * U ^ d := Nat.add_le_add (scaledPower hU he K 40) (by omega)
    _ = _ := by ring

theorem gateRate_le_monomial (Q : ProductCircuits) (Kr Er Km Em Ks Es U : ℕ) (hU : 1 ≤ U) :
    gateRate Q Kr Er Km Em Ks Es U ≤ budgetCoeff Q Kr Er Km Em Ks Es * U ^ budgetDegree Q Er Em Es := by
  let d := max (max Er Em) (max (2 * Q.gatePolynomial.natDegree) Es)
  let R := Kr * 9 ^ Er
  let M := Km * 11 ^ Em
  let T := 3 * Q.gatePolynomial.eval 16
  let S := Ks * 40 ^ Es + 4
  have hR : Er ≤ 1 + d := (le_max_left Er Em).trans ((le_max_left ..).trans (Nat.le_add_left d 1))
  have hM : Em ≤ 1 + d := (le_max_right Er Em).trans ((le_max_left ..).trans (Nat.le_add_left d 1))
  have hT : 2 * Q.gatePolynomial.natDegree ≤ 1 + d :=
    (le_max_left _ Es).trans ((le_max_right ..).trans (Nat.le_add_left d 1))
  have hS : Es ≤ 1 + d := (le_max_right _ Es).trans ((le_max_right ..).trans (Nat.le_add_left d 1))
  have boundReduce : Kr * (9 * U) ^ Er ≤ R * U ^ (1 + d) := scaledPower hU hR Kr 9
  have boundMultiply : Km * (11 * U) ^ Em ≤ M * U ^ (1 + d) := scaledPower hU hM Km 11
  have boundProduct : T * U ^ (2 * Q.gatePolynomial.natDegree) + Kr * (9 * U) ^ Er ≤ (T + R) * U ^ (1 + d) :=
    (Nat.add_le_add (Nat.mul_le_mul_left T (Nat.pow_le_pow_right hU hT)) boundReduce).trans_eq (by ring)
  have boundQuadratic : 21 * U + Km * (11 * U) ^ Em ≤ (21 + M) * U ^ (1 + d) :=
    (Nat.add_le_add (Nat.mul_le_mul_left 21 (by
      simpa only [pow_one] using Nat.pow_le_pow_right hU (show 1 ≤ 1 + d by omega))) boundMultiply).trans_eq (by ring)
  have boundSelector : primitiveBudget Ks Es U ≤ S * U ^ (1 + d) :=
    primitiveBudget_le_monomial hU (by omega) hS Ks
  have scale (a b e actual : ℕ) (he : e ≤ 2) (h : actual ≤ b * U ^ (1 + d)) :
      a * U ^ e * actual ≤ (a * b) * U ^ (3 + d) := calc
    _ ≤ (a * U ^ 2) * (b * U ^ (1 + d)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.pow_le_pow_right hU he)) h
    _ = _ := by rw [show 3 + d = 2 + (1 + d) by omega, Nat.pow_add]; ring
  have row := scale 6 R 0 _ (by decide) boundReduce
  have product := scale 230 (T + R) 2 _ (by decide) boundProduct
  have quad := scale 1038 (21 + M) 2 _ (by decide) boundQuadratic
  have selector := scale 2000 S 1 _ (by decide) boundSelector
  simp only [pow_zero, pow_one, mul_one] at row selector
  change _ ≤ (3000 + 6 * R + 230 * (T + R) + 1038 * (21 + M) + 2000 * S) * U ^ (3 + d)
  calc
    _ ≤ (6 * R) * U ^ (3 + d) + (230 * (T + R)) * U ^ (3 + d) +
        (1038 * (21 + M)) * U ^ (3 + d) + (2000 * S) * U ^ (3 + d) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add row product) quad) selector
    _ ≤ _ := by simp only [Nat.add_mul]; omega

theorem registerRate_le_monomial (Q : ProductCircuits) (Kr Er Km Em Ks Es U : ℕ) (hU : 1 ≤ U) :
    3000 * U ^ 3 ≤ budgetCoeff Q Kr Er Km Em Ks Es * U ^ budgetDegree Q Er Em Es := by
  apply Nat.mul_le_mul
  · unfold budgetCoeff
    omega
  · apply Nat.pow_le_pow_right hU
    unfold budgetDegree
    omega

theorem weightsRate_le_monomial (Q : ProductCircuits) (Kr Er Km Em Ks Es U : ℕ) (hU : 1 ≤ U) :
    110 * U * primitiveBudget Ks Es U ≤ budgetCoeff Q Kr Er Km Em Ks Es * U ^ budgetDegree Q Er Em Es := by
  let d := max (max Er Em) (max (2 * Q.gatePolynomial.natDegree) Es)
  let S := Ks * 40 ^ Es + 4
  have he : Es ≤ d := (le_max_right _ Es).trans (le_max_right ..)
  have h := primitiveBudget_le_monomial hU (show 1 ≤ 2 + d by omega) (he.trans (by omega : d ≤ 2 + d)) Ks
  calc
    _ ≤ 110 * U * (S * U ^ (2 + d)) := Nat.mul_le_mul_left _ h
    _ = (110 * S) * U ^ (3 + d) := by simp only [show 3 + d = 1 + (2 + d) by omega, Nat.pow_add, pow_one]; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      unfold budgetCoeff
      change 110 * S ≤ 3000 + _ + _ + _ + 2000 * S
      omega

end LevelInput

end Obfuscation.FE1.PublicWorkNetwork

end
