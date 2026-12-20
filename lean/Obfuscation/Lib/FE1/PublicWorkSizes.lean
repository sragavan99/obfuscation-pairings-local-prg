module

public import Obfuscation.Defs.FE1.SchemeWords
import Obfuscation.Lib.FE1.InstructionCandidates
import Obfuscation.Lib.Bilinear.LayerPositions
public import Obfuscation.Statements.def_instruction_list

/-!
Checks the public-work counts for row widths, tape draws, and encoded
public keys and ciphertexts.
Outside Lean: Lean's List.length_flatMap, List.length_filterMap_le and
natural number arithmetic, and Mathlib's Finset.sum_le_sum and Finset.single_le_sum.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling

/-- The charge for one selector, including all guesses at its omitted positions. -/
def SelectionInstructions.publicWorkMass (S : SelectionInstructions) : ℕ :=
  S.digitBase * S.triples

/-- The unscaled count of lists and selector work over all levels. -/
def InstructionList.publicWorkMass {k : ℕ} (ins : InstructionList k) : ℕ :=
  1 + ∑ t : Fin k, (1 + (ins.levels t).first.size + (ins.levels t).second.size +
    ((ins.levels t).selectors.map SelectionInstructions.publicWorkMass).sum)

private theorem listSum_le_mul {A : Type} (xs : List A) (f g : A → ℕ) (factor : ℕ)
    (h : ∀ x ∈ xs, f x ≤ factor * g x) :
    (xs.map f).sum ≤ factor * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem SelectionInstructions.publicWorkMass_pos (S : SelectionInstructions)
    (active : 0 < S.triples) : 0 < S.publicWorkMass :=
  Nat.mul_pos (Nat.two_pow_pos _) active

theorem SelectionInstructions.triples_le_mass (S : SelectionInstructions) :
    S.triples ≤ S.publicWorkMass := by
  have h : 1 ≤ S.digitBase := Nat.two_pow_pos _
  simpa only [one_mul, SelectionInstructions.publicWorkMass] using Nat.mul_le_mul_right S.triples h

theorem PublicPlan.InstructionsCorrect.selectors_triples_pos {C : Configuration} {I : Instance}
    {P : PublicPlan C I} (correct : P.InstructionsCorrect) (t : Fin C.levels)
    (S : SelectionInstructions) (hS : S ∈ (P.instructions.levels t).selectors) :
    0 < S.triples := by
  obtain ⟨node, hn, _, _, hg, hm, _⟩ :=
    (correct.2.1 t).2.2.2.2.2.2.2.2.2.2 S hS
  have h := (P.descent.selectionNode_data hn).2.2
  have hG : 0 < (P.descent.grids node).length := by
    obtain ⟨g, _⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right h)
    have hmem : g ∈ P.descent.grids node := grid_mem_gridOrder _
    exact List.length_pos_of_mem hmem
  have hM : 0 < (P.descent.matchings node).length := by
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left h)
    have hmem : m ∈ (roundPartition (M := C.matrixSide I) P.descent.schedule node.2).matchingOrder :=
      List.mem_toFinset.mp hm
    unfold DescentPlan.matchings selectorNodeMatchingOrder
    simpa using List.length_pos_of_mem hmem
  simp only [SelectionInstructions.triples, hg, hm]
  exact Nat.mul_pos hG hM

namespace InstructionList

variable {k : ℕ} (ins : InstructionList k)

theorem publicWorkMass_pos : 0 < ins.publicWorkMass := by
  unfold publicWorkMass
  omega

theorem levelSize_le_publicWorkMass (t : Fin k) :
    1 + (ins.levels t).first.size + (ins.levels t).second.size +
      ((ins.levels t).selectors.map SelectionInstructions.publicWorkMass).sum ≤ ins.publicWorkMass := by
  rw [publicWorkMass]
  exact (Finset.single_le_sum (fun (i : Fin k) _ => (Nat.zero_le
    (1 + (ins.levels i).first.size + (ins.levels i).second.size +
      ((ins.levels i).selectors.map SelectionInstructions.publicWorkMass).sum))) (Finset.mem_univ t)).trans
    (Nat.le_add_left _ _)

theorem incomingMass_le_publicWorkMass (t : Fin k) :
    ((ins.incoming t).map SelectionInstructions.publicWorkMass).sum ≤ ins.publicWorkMass := by
  unfold incoming
  cases hPrev : previousLevel t with
  | none => simp
  | some s =>
    simp only [Option.elim_some]
    have h := ins.levelSize_le_publicWorkMass s
    omega

theorem incoming_triples_pos (active : ∀ t, ∀ S ∈ (ins.levels t).selectors, 0 < S.triples)
    (t : Fin k) (S : SelectionInstructions) (hS : S ∈ ins.incoming t) : 0 < S.triples := by
  unfold incoming at hS
  cases hPrev : previousLevel t with
  | none => simp [hPrev] at hS
  | some s => exact active s S (by simpa only [hPrev, Option.elim_some] using hS)

/-- A charge for the padding, a list entry and its two possible selector extensions. -/
def publicWorkRowFactor (F : def_pairing) (κ : ℕ) : ℕ :=
  5 + 8 * SelectorPayloadLength F κ + SelectorPayWidth F κ

theorem firstCount_le_publicWorkMass (F : def_pairing) (κ rootBlocks : ℕ)
    (active : ∀ t, ∀ S ∈ (ins.levels t).selectors, 0 < S.triples) (t : Fin k) :
    ins.firstCount F κ rootBlocks t ≤
      (1 + rootBlocks) * publicWorkRowFactor F κ * ins.publicWorkMass := by
  let L := SelectorPayloadLength F κ
  let pay := SelectorPayWidth F κ
  let ext := 1 + 8 * L + pay
  have hCount (S : SelectionInstructions) (hS : S ∈ ins.incoming t) :
      S.leftCount F κ ≤ ext * S.publicWorkMass := by
    have hm := S.publicWorkMass_pos (ins.incoming_triples_pos active t S hS)
    rw [SelectionInstructions.leftCount, ← mul_comm S.digitBase S.triples]
    change 1 + S.publicWorkMass * (8 * L + pay) ≤ ext * S.publicWorkMass
    calc
      _ ≤ S.publicWorkMass + S.publicWorkMass * (8 * L + pay) :=
        Nat.add_le_add_right hm _
      _ = _ := by dsimp [ext]; ring
  have hlists := (listSum_le_mul (ins.incoming t) (fun S => S.leftCount F κ)
    SelectionInstructions.publicWorkMass ext hCount).trans
    (Nat.mul_le_mul_left _ (ins.incomingMass_le_publicWorkMass t))
  have hSize := ins.levelSize_le_publicWorkMass t
  have hPos := ins.publicWorkMass_pos
  have hMax : max 3 ((ins.levels t).first.size +
      ((ins.incoming t).map fun S => S.leftCount F κ).sum) ≤
      publicWorkRowFactor F κ * ins.publicWorkMass := by
    rw [show publicWorkRowFactor F κ = 4 + ext from by dsimp [publicWorkRowFactor, ext, L, pay]; omega,
      Nat.add_mul]
    apply max_le
    · have h := Nat.mul_le_mul_left 4 hPos
      omega
    · have h := Nat.mul_le_mul_left 4 hPos
      have h' : ins.publicWorkMass ≤ 4 * ins.publicWorkMass := by omega
      omega
  unfold firstCount
  split
  · rw [Nat.add_mul, one_mul, Nat.add_mul, Nat.mul_assoc rootBlocks]
    exact (Nat.mul_le_mul_left rootBlocks hMax).trans (Nat.le_add_left _ _)
  · exact hMax.trans (by rw [Nat.add_mul, one_mul, Nat.add_mul]; omega)

theorem secondCount_le_publicWorkMass (F : def_pairing) (κ : ℕ)
    (active : ∀ t, ∀ S ∈ (ins.levels t).selectors, 0 < S.triples) (t : Fin k) :
    ins.secondCount F κ t ≤ publicWorkRowFactor F κ * ins.publicWorkMass := by
  let L := SelectorPayloadLength F κ
  let pay := SelectorPayWidth F κ
  let ext := 1 + 8 * L + pay
  have hCount (S : SelectionInstructions) (hS : S ∈ ins.incoming t) :
      S.rightCount F κ ≤ ext * S.publicWorkMass := by
    have hm := S.publicWorkMass_pos (ins.incoming_triples_pos active t S hS)
    rw [SelectionInstructions.rightCount, ← mul_comm S.digitBase S.triples]
    change 1 + S.publicWorkMass * (4 * L + pay) ≤ ext * S.publicWorkMass
    calc
      _ ≤ S.publicWorkMass + S.publicWorkMass * (8 * L + pay) :=
        Nat.add_le_add hm (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by dsimp [ext]; ring
  have hlists := (listSum_le_mul (ins.incoming t) (fun S => S.rightCount F κ)
    SelectionInstructions.publicWorkMass ext hCount).trans
    (Nat.mul_le_mul_left _ (ins.incomingMass_le_publicWorkMass t))
  have hSize := ins.levelSize_le_publicWorkMass t
  have hPos := ins.publicWorkMass_pos
  rw [secondCount, show publicWorkRowFactor F κ = 4 + ext from
    by dsimp [publicWorkRowFactor, ext, L, pay]; omega, Nat.add_mul]
  apply max_le
  · have h := Nat.mul_le_mul_left 4 hPos
    omega
  · omega

end InstructionList

def publicWorkDrawFactor (F : def_pairing) (κ ellP : ℕ) : ℕ :=
  2 + ellP * (6 * SelectorPayloadLength F κ + 3)

theorem SelectionInstructions.drawWidth_le_publicWorkMass (S : SelectionInstructions)
    (F : def_pairing) (κ ellP : ℕ) (active : 0 < S.triples) :
    S.drawWidth F κ ellP ≤ publicWorkDrawFactor F κ ellP * S.publicWorkMass := by
  have hg : 0 < S.grids := Nat.pos_of_mul_pos_right active
  have hm : 0 < S.matchings := Nat.pos_of_mul_pos_left active
  have hg' : S.grids ≤ S.triples := by
    simpa only [mul_one, SelectionInstructions.triples] using Nat.mul_le_mul_left S.grids (show 1 ≤ S.matchings from hm)
  have hm' : S.matchings ≤ S.triples := by
    simpa only [one_mul, SelectionInstructions.triples] using Nat.mul_le_mul_right S.matchings (show 1 ≤ S.grids from hg)
  have hgm : 4 * S.grids + 2 * S.matchings ≤ 6 * S.triples := by omega
  have hd : S.digitWidth ≤ S.digitBase := Nat.le_of_lt Nat.lt_two_pow_self
  have hShift := Nat.mul_le_mul_right S.triples (Nat.mul_le_mul_left 2 hd)
  have hWeight := Nat.mul_le_mul_left (ellP * SelectorPayloadLength F κ * S.digitBase) hgm
  have hMasks := Nat.mul_le_mul_left (3 * ellP) S.triples_le_mass
  change 2 * S.digitWidth * S.triples +
    ellP * (SelectorPayloadLength F κ * S.digitBase * (4 * S.grids + 2 * S.matchings)) +
    3 * ellP * S.triples ≤ _
  calc
    _ ≤ 2 * S.digitBase * S.triples +
        ellP * SelectorPayloadLength F κ * S.digitBase * (6 * S.triples) +
        3 * ellP * S.publicWorkMass := by
      apply Nat.add_le_add _ hMasks
      exact Nat.add_le_add hShift (by simpa only [Nat.mul_assoc] using hWeight)
    _ = _ := by unfold publicWorkDrawFactor SelectionInstructions.publicWorkMass; ring

theorem InstructionList.tapeWidth_le_publicWorkMass {k : ℕ} (ins : InstructionList k)
    (F : def_pairing) (κ ellP : ℕ) (active : ∀ t, ∀ S ∈ (ins.levels t).selectors, 0 < S.triples) :
    ins.tapeWidth F κ ellP ≤
      ins.prefixWidth + (6 * ellP + publicWorkDrawFactor F κ ellP) * ins.publicWorkMass := by
  let factor := 6 * ellP + publicWorkDrawFactor F κ ellP
  have h (t : Fin k) :
      6 * ellP + ((ins.levels t).selectors.map fun S => S.drawWidth F κ ellP).sum ≤
        factor * (1 + (ins.levels t).first.size + (ins.levels t).second.size +
          ((ins.levels t).selectors.map SelectionInstructions.publicWorkMass).sum) := by
    refine (Nat.add_le_add_left
      (listSum_le_mul _ _ _ _ (fun S hS => S.drawWidth_le_publicWorkMass F κ ellP (active t S hS))) _).trans ?_
    set s := (((ins.levels t).selectors).map SelectionInstructions.publicWorkMass).sum
    have hCoeff : publicWorkDrawFactor F κ ellP ≤ factor := Nat.le_add_left _ _
    have hBase : 6 * ellP ≤ factor := Nat.le_add_right _ _
    calc
      _ ≤ factor * (1 + s) := by
        rw [Nat.mul_add, mul_one]
        exact Nat.add_le_add hBase (Nat.mul_le_mul_right _ hCoeff)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  rw [InstructionList.tapeWidth, InstructionList.publicWorkMass, Nat.mul_add, mul_one, Finset.mul_sum]
  exact Nat.add_le_add_left ((Finset.sum_le_sum (fun t _ => h t)).trans (Nat.le_add_left _ _)) _

private theorem levelPublicKeyLength_le (F : def_pairing) (κ u v R : ℕ)
    (hR : 0 < R) (hu : u ≤ R) (hv : v ≤ R) :
    quadPublicKeyLength F κ u v ≤
      (F.descriptionLength κ + 16 * F.elementLength .one κ + 4 * F.elementLength .two κ) * R := by
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let desc := F.descriptionLength κ
  change desc + (2 * 3 * one + (2 * (2 * v + 2 * u) * one +
    (2 * u * one + (2 * u * two + 2 * v * two)))) ≤ _
  calc
    _ = desc + (6 + 6 * u + 4 * v) * one + (2 * u + 2 * v) * two := by ring
    _ ≤ desc * R + (16 * R) * one + (4 * R) * two :=
      Nat.add_le_add (Nat.add_le_add (by simpa only [mul_one] using Nat.mul_le_mul_left desc (show 1 ≤ R from hR))
        (Nat.mul_le_mul_right one (by omega))) (Nat.mul_le_mul_right two (by omega))
    _ = _ := by change _ = (desc + 16 * one + 4 * two) * R; ring

private theorem levelCiphertextWidth_le (F : def_pairing) (κ u v R : ℕ)
    (omissions : Finset (Fin v)) (hR : 0 < R) (hu : u ≤ R) (hv : v ≤ R) :
    PartialQuadWords.wordWidth F κ u omissions ≤
      (8 * F.elementLength .one κ + F.elementLength .two κ) * R := by
  have hEasy : (PartialQuadWords.easyOrder omissions).length ≤ v := by
    unfold PartialQuadWords.easyOrder
    exact (List.length_filterMap_le ..).trans_eq List.length_finRange
  unfold PartialQuadWords.wordWidth
  have hOne : 3 + u + 2 * (PartialQuadWords.easyOrder omissions).length + 2 * u ≤ 8 * R := by omega
  calc
    _ ≤ (8 * R) * F.elementLength .one κ + R * F.elementLength .two κ :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hOne) (Nat.mul_le_mul_right _ (hEasy.trans hv))
    _ = _ := by ring

theorem PublicKey.word_length_eq {C : Configuration} {I : Instance} (pk : PublicKey C I) :
    pk.word.length = I.word.length + C.shares I * C.wiringWidth I + pk.instructions.word.length +
      ∑ t : Fin C.levels,
        quadPublicKeyLength C.pairing (C.groupIndex I)
          (pk.instructions.firstWidth (C := C) (I := I) t)
          (pk.instructions.secondWidth (C := C) (I := I) t) := by
  simp [PublicKey.word, List.length_flatMap, Function.comp_def, Fin.sum_univ_def, Nat.add_assoc]

theorem PublicKey.word_length_le_publicWorkMass {C : Configuration} {I : Instance} (pk : PublicKey C I)
    (active : ∀ t, ∀ S ∈ (pk.instructions.levels t).selectors, 0 < S.triples) :
    pk.word.length ≤ I.word.length + C.shares I * C.wiringWidth I + pk.instructions.word.length +
      (C.levels * (C.pairing.descriptionLength (C.groupIndex I) +
        16 * C.pairing.elementLength .one (C.groupIndex I) + 4 * C.pairing.elementLength .two (C.groupIndex I)) *
        ((1 + C.rootBlocks I) * InstructionList.publicWorkRowFactor C.pairing (C.groupIndex I))) *
      pk.instructions.publicWorkMass := by
  let F := C.pairing
  let κ := C.groupIndex I
  let W := F.descriptionLength κ + 16 * F.elementLength .one κ + 4 * F.elementLength .two κ
  let R := (1 + C.rootBlocks I) * InstructionList.publicWorkRowFactor F κ * pk.instructions.publicWorkMass
  have hR : 0 < R := by
    unfold R InstructionList.publicWorkRowFactor
    have h := pk.instructions.publicWorkMass_pos
    positivity
  have h t := levelPublicKeyLength_le F κ _ _ R hR
    (pk.instructions.firstCount_le_publicWorkMass F κ (C.rootBlocks I) active t)
    ((pk.instructions.secondCount_le_publicWorkMass F κ active t).trans (by
      dsimp [R]; rw [Nat.add_mul, one_mul, Nat.add_mul]; omega))
  rw [word_length_eq]
  apply Nat.add_le_add_left
  refine (Finset.sum_le_sum (fun t _ => h t)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  change C.levels * (W * R) = _
  dsimp only [R, W]
  ac_rfl

theorem Ciphertext.wordWidth_le_publicWorkMass (C : Configuration) (I : Instance)
    (ins : InstructionList C.levels)
    (active : ∀ t, ∀ S ∈ (ins.levels t).selectors, 0 < S.triples) :
    Ciphertext.wordWidth C I ins ≤ 2 * wB (C.scalarTapeWidth I) *
      C.pairing.elementLength .two (C.groupIndex I) +
      (C.levels * (8 * C.pairing.elementLength .one (C.groupIndex I) +
        C.pairing.elementLength .two (C.groupIndex I)) *
        ((1 + C.rootBlocks I) * InstructionList.publicWorkRowFactor C.pairing (C.groupIndex I))) *
      ins.publicWorkMass := by
  let F := C.pairing
  let κ := C.groupIndex I
  let W := 8 * F.elementLength .one κ + F.elementLength .two κ
  let R := (1 + C.rootBlocks I) * InstructionList.publicWorkRowFactor F κ * ins.publicWorkMass
  have hR : 0 < R := by
    unfold R InstructionList.publicWorkRowFactor
    have h := ins.publicWorkMass_pos
    positivity
  have h (t : Fin C.levels) := levelCiphertextWidth_le F κ _ _ R (ins.omitted t) hR
    (ins.firstCount_le_publicWorkMass F κ (C.rootBlocks I) active t)
    ((ins.secondCount_le_publicWorkMass F κ active t).trans (by
      dsimp [R]; rw [Nat.add_mul, one_mul, Nat.add_mul]; omega))
  unfold wordWidth
  apply Nat.add_le_add_left
  refine (Finset.sum_le_sum (fun t _ => h t)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  change C.levels * (W * R) = _
  dsimp only [R, W]
  ac_rfl

end Obfuscation.FE1

end
