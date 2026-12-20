module

public import Obfuscation.Lib.FE1.PublicWorkForestWidth
import Obfuscation.Lib.FE1.InstructionOffsets
import Obfuscation.Lib.Bilinear.Floors

/-!
Checks the numeric fields of the public-work instruction word, including
the per-level tape boundaries, selector offsets, omission indices, and
compiled seed and weight pointers.
Outside Lean: Lean's List.take_append_drop, List.mem_iff_get,
List.any_eq_true and List.contains_iff_mem, and Mathlib's Finset.sum_le_sum.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

/-- A coarse bound on the natural numbers appearing in the instruction word. -/
def publicWorkFieldBound (C : Configuration) (I : Instance) (ins : InstructionList C.levels) : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let mass := ins.publicWorkMass
  let invocations := 16 * SelectorPayloadLength F κ * C.matrixSide I
  8 + C.levels + 4 * (C.levels + 1) ^ 2 + mass +
    ins.tapeWidth F κ (C.scalarTapeWidth I) +
    C.shares I + C.matrixTypes I + C.matrixSide I + C.nativeLength I + C.orderBits I +
    invocations + (1 + InstructionList.publicWorkRowFactor F κ) * mass +
    2 * SelectorPayloadLength F κ * mass ^ 2 +
    rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity * (2 + invocations * (C.orderBits I) ^ 2) ^ C.levels

private theorem sum_map_take_le {A : Type} (f : A → ℕ) (xs : List A) (n : ℕ) :
    ((xs.take n).map f).sum ≤ (xs.map f).sum := by
  have h := congrArg (fun ys : List A => (ys.map f).sum) (List.take_append_drop n xs)
  simp only [List.map_append, List.sum_append] at h
  omega

private theorem sum_map_le_mul {A : Type} (f g : A → ℕ) (xs : List A) (a : ℕ)
    (h : ∀ x ∈ xs, f x ≤ a * g x) :
    (xs.map f).sum ≤ a * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem DescentPlan.emitSelectors_contains_node {k M m roots pBits : ℕ}
    (D : DescentPlan k M m roots pBits) (F : def_pairing) (κ ellP t : ℕ)
    (nodes : List D.SelectionNode) (offsets : DescentPlan.Offsets)
    {node : D.SelectionNode} (hn : node ∈ nodes) :
    ∃ base, D.nodeInstructions t node base ∈ D.emitSelectors F κ ellP t nodes offsets := by
  induction nodes generalizing offsets with
  | nil => simp at hn
  | cons n ns ih =>
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨offsets, List.mem_cons_self⟩
    · obtain ⟨base, hBase⟩ := ih _ hn
      exact ⟨base, List.mem_cons_of_mem _ hBase⟩

private theorem DescentPlan.weightPointers_numericFields_le {k M m roots pBits bound : ℕ}
    (D : DescentPlan k M m roots pBits) {p : BitPointer} (hp : p ∈ D.weightPointers)
    (hTag : 2 ≤ bound) (hNodes : D.forestShapes.length ≤ bound) (hBits : pBits ≤ bound)
    (hInv : ∀ t, ∀ node ∈ D.selectionNodes t, invocationCount
      D.schedule (D.nodeAddresses node) D.rule node.2 (D.nodeAt node).shape ≤ bound)
    (hSize : ∀ t < k, ∀ node ∈ D.selectionNodes t,
      (D.grids node).length ≤ bound ∧ (D.matchings node).length ≤ bound) :
    ∀ n ∈ p.numericFields, n ≤ bound := by
  unfold weightPointers at hp
  obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨node, hn, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.mp hp
  have hIndex := node.1.isLt.trans_le hNodes
  have hI := (List.mem_range.mp hi).trans_le (hInv t node hn)
  obtain ⟨hGrids, hMatches⟩ := hSize t (List.mem_range.mp ht) node hn
  rcases List.mem_append.mp hp with hg | hm
  · obtain ⟨g, hGrid, hp⟩ := List.mem_flatMap.mp hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    have hG := (List.mem_range.mp hGrid).trans_le hGrids
    have hB := (List.mem_range.mp hb).trans_le hBits
    simp only [BitPointer.numericFields, List.mem_cons, List.mem_nil_iff, or_false]
    omega
  · obtain ⟨j, hMatch, hp⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    have hM := (List.mem_range.mp hMatch).trans_le hMatches
    have hB := (List.mem_range.mp hb).trans_le hBits
    simp only [BitPointer.numericFields, List.mem_cons, List.mem_nil_iff, or_false]
    omega

private theorem SelectionInstructions.grids_matchings_le_mass (S : SelectionInstructions)
    (active : 0 < S.triples) : S.grids ≤ S.publicWorkMass ∧ S.matchings ≤ S.publicWorkMass := by
  have hg : 1 ≤ S.grids := Nat.pos_of_mul_pos_right active
  have hm : 1 ≤ S.matchings := Nat.pos_of_mul_pos_left active
  exact ⟨(by simpa only [mul_one, SelectionInstructions.triples] using Nat.mul_le_mul_left S.grids hm : S.grids ≤ S.triples).trans
    S.triples_le_mass,
    (by simpa only [one_mul, SelectionInstructions.triples] using Nat.mul_le_mul_right S.matchings hg : S.matchings ≤ S.triples).trans
    S.triples_le_mass⟩

private theorem InstructionList.selectorMass_le_publicWorkMass {k : ℕ} (ins : InstructionList k)
    (t : Fin k) {S : SelectionInstructions} (hS : S ∈ (ins.levels t).selectors) :
    S.publicWorkMass ≤ ins.publicWorkMass := by
  have hs := List.le_sum_of_mem (List.mem_map_of_mem (f := SelectionInstructions.publicWorkMass) hS)
  have h := ins.levelSize_le_publicWorkMass t
  omega

private theorem InstructionList.selectorOffsets_le {C : Configuration} {I : Instance}
    {P : PublicPlan C I} (correct : P.InstructionsCorrect) (t : Fin C.levels)
    {S : SelectionInstructions} (hS : S ∈ (P.instructions.levels t).selectors) :
    let ins := P.instructions
    let κ := C.groupIndex I
    let F := C.pairing
    let mass := ins.publicWorkMass
    S.firstStart ≤ (1 + InstructionList.publicWorkRowFactor F κ) * mass ∧
      S.secondStart ≤ (1 + InstructionList.publicWorkRowFactor F κ) * mass ∧
      S.columnStart ≤ 2 * SelectorPayloadLength F κ * mass ^ 2 := by
  let ins := P.instructions
  let D := P.descent
  let F := C.pairing
  let κ := C.groupIndex I
  let mass := ins.publicWorkMass
  let rowFactor := InstructionList.publicWorkRowFactor F κ
  let L := SelectorPayloadLength F κ
  obtain ⟨node, hn, _⟩ := (correct.2.1 t).2.2.2.2.2.2.2.2.2.2 S hS
  let next : Fin C.levels := ⟨t.val + 1, D.selectionNode_level_succ_lt hn⟩
  have hFirst := (correct.2.1 next).1
  have hSecond := (correct.2.1 next).2.1
  have hSize := ins.levelSize_le_publicWorkMass next
  have hRawFirst : D.rawFirstCount (t.val + 1) ≤ mass := by
    change (ins.levels next).first.size = D.rawFirstCount (t.val + 1) at hFirst
    change _ ≤ ins.publicWorkMass
    omega
  have hRawSecond : D.rawSecondCount (t.val + 1) ≤ mass := by
    change (ins.levels next).second.size = D.rawSecondCount (t.val + 1) at hSecond
    change _ ≤ ins.publicWorkMass
    omega
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hS
  let selectors := (ins.levels t).selectors
  let before := selectors.take i.val
  obtain ⟨_, hf, hs, hc⟩ := (correct.2.1 t).2.2.2.2.2.2.2.1 i
  change (selectors.get i).firstStart = D.rawFirstCount (t.val + 1) +
    (before.map fun S => S.leftCount F κ).sum at hf
  change (selectors.get i).secondStart = D.rawSecondCount (t.val + 1) +
    (before.map fun S => S.rightCount F κ).sum at hs
  change (selectors.get i).columnStart = (before.map fun S => S.outputCount F κ).sum at hc
  change selectors.get i = S at hi
  rw [hi] at hf hs hc
  have hSelectors := ins.levelSize_le_publicWorkMass t
  have hMassSum : (selectors.map SelectionInstructions.publicWorkMass).sum ≤ mass := by
    change (selectors.map SelectionInstructions.publicWorkMass).sum ≤ ins.publicWorkMass
    change 1 + (ins.levels t).first.size + (ins.levels t).second.size +
      (selectors.map SelectionInstructions.publicWorkMass).sum ≤ ins.publicWorkMass at hSelectors
    omega
  have hLeft (Q : SelectionInstructions) (hQ : Q ∈ selectors) :
      Q.leftCount F κ ≤ rowFactor * Q.publicWorkMass := by
    have hPositive : 1 ≤ Q.publicWorkMass := Q.publicWorkMass_pos (correct.selectors_triples_pos t Q hQ)
    change 1 + Q.triples * Q.digitBase * (8 * L + SelectorPayWidth F κ) ≤ rowFactor * Q.publicWorkMass
    rw [mul_comm Q.triples Q.digitBase]
    change 1 + Q.publicWorkMass * (8 * L + SelectorPayWidth F κ) ≤ rowFactor * Q.publicWorkMass
    calc
      _ ≤ Q.publicWorkMass + Q.publicWorkMass * (8 * L + SelectorPayWidth F κ) :=
        Nat.add_le_add_right hPositive _
      _ = (1 + 8 * L + SelectorPayWidth F κ) * Q.publicWorkMass := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [rowFactor, InstructionList.publicWorkRowFactor, L]; omega)
  have hRight (Q : SelectionInstructions) (hQ : Q ∈ selectors) :
      Q.rightCount F κ ≤ rowFactor * Q.publicWorkMass := by
    refine le_trans ?_ (hLeft Q hQ)
    unfold SelectionInstructions.rightCount SelectionInstructions.leftCount
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hColumn (Q : SelectionInstructions) (hQ : Q ∈ selectors) :
      Q.outputCount F κ ≤ (2 * L * mass) * Q.publicWorkMass := by
    have hActive := correct.selectors_triples_pos t Q hQ
    have hQmass := ins.selectorMass_le_publicWorkMass t hQ
    have hDigit : Q.digitBase ≤ Q.publicWorkMass := by
      simpa only [mul_one, SelectionInstructions.publicWorkMass] using
        Nat.mul_le_mul_left Q.digitBase (show 1 ≤ Q.triples from hActive)
    rw [show Q.outputCount F κ = (2 * L * Q.digitBase) * Q.publicWorkMass by
      unfold SelectionInstructions.outputCount selectorKeyColumnCount SelectionInstructions.publicWorkMass
      dsimp only [L]; ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hDigit.trans hQmass))
  have charge (f : SelectionInstructions → ℕ) (coef : ℕ)
      (h : ∀ Q ∈ selectors, f Q ≤ coef * Q.publicWorkMass) :
      (before.map f).sum ≤ coef * mass :=
    (sum_map_take_le f selectors i.val).trans
      ((sum_map_le_mul f _ selectors coef h).trans (Nat.mul_le_mul_left _ hMassSum))
  change _ ≤ (1 + rowFactor) * mass ∧ _ ≤ (1 + rowFactor) * mass ∧ _ ≤ 2 * L * mass ^ 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hf, Nat.add_mul, one_mul]
    exact Nat.add_le_add hRawFirst (charge _ _ hLeft)
  · rw [hs, Nat.add_mul, one_mul]
    exact Nat.add_le_add hRawSecond (charge _ _ hRight)
  · rw [hc]
    exact (charge _ _ hColumn).trans_eq (by ring)

private theorem InstructionList.omission_lt_second_size {C : Configuration} {I : Instance}
    {P : PublicPlan C I} (correct : P.InstructionsCorrect) (t : Fin C.levels)
    {S : SelectionInstructions} (hS : S ∈ (P.instructions.levels t).selectors)
    {n : ℕ} (hn : n ∈ S.omissions.toList) : n < (P.instructions.levels t).second.size := by
  have h : P.instructions.isOmitted t n = true := by
    rw [(correct.2.1 t).2.2.2.2.2.1 n]
    exact List.any_eq_true.mpr ⟨S, hS, by exact Array.contains_iff_mem.mpr (by simpa using hn)⟩
  by_contra! hSize
  unfold InstructionList.isOmitted at h
  rw [Array.getElem?_eq_none hSize] at h
  cases h

set_option maxHeartbeats 600000 in
theorem publicWork_instruction_word_le (C : Configuration) (I : Instance) (rows : C.Rows I)
    (hk : 0 < C.levels) (correct : (publicPlan C I rows hk).InstructionsCorrect) :
    let ins := (publicPlan C I rows hk).instructions
    ins.word.length ≤ (12 + 7 * (4 * (C.levels + 1) ^ 2)) *
      natFieldWidth (publicWorkFieldBound C I ins) * ins.publicWorkMass := by
  let P := publicPlan C I rows hk
  let ins := P.instructions
  let D := P.descent
  let F := C.pairing
  let κ := C.groupIndex I
  let ellP := C.scalarTapeWidth I
  let l := rootLiterals (C.gridLog I) ellP (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  let seeds := seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)
  let bound := publicWorkFieldBound C I ins
  let invocationBound := 16 * SelectorPayloadLength F κ * C.matrixSide I
  have hInv (root ν shape) :
      invocationCount D.schedule (D.addresses root) D.rule ν shape ≤ invocationBound :=
    C.descents_invocationCount_le I rows hk root ν shape
  have hForest := D.forestShapes_length_le invocationBound hInv
  have hNodes : D.forestShapes.length ≤ bound := hForest.trans (by
    change _ ≤ publicWorkFieldBound C I ins
    dsimp only [publicWorkFieldBound, invocationBound, F, κ]
    omega)
  have hTape : ins.tapeWidth F κ ellP ≤ bound := by simp only [bound, publicWorkFieldBound, F, κ, ellP]; omega
  have hMass : ins.publicWorkMass ≤ bound := by simp only [bound, publicWorkFieldBound]; omega
  have hPrefix : ins.prefixWidth ≤ bound := (Nat.le_add_right _ _).trans hTape
  have hTag : 2 ≤ bound := by simp only [bound, publicWorkFieldBound]; omega
  have hCandidate (p : BitPointer) (hp : p ∈ seeds ++ D.weightPointers) :
      ∀ n ∈ p.numericFields, n ≤ bound := by
    rcases List.mem_append.mp hp with hSeed | hWeight
    · exact seedPointers_numericFields_le hSeed
        (by simp only [bound, publicWorkFieldBound]; omega)
        (by simp only [bound, publicWorkFieldBound]; omega)
        (by change C.matrixSide I ≤ bound; simp only [bound, publicWorkFieldBound]; omega)
        (by simp only [bound, publicWorkFieldBound]; omega)
    · refine D.weightPointers_numericFields_le hWeight hTag hNodes
        (by simp only [bound, publicWorkFieldBound]; omega) (fun _ node _ => (hInv (D.nodeAt node).address.root node.2 _).trans ?_) ?_
      · dsimp only [invocationBound, F, κ]
        simp only [bound, publicWorkFieldBound]
        omega
      · intro t ht node hn
        let j : Fin C.levels := ⟨t, ht⟩
        let start := (ins.levels j).rowStart + 6 * ellP
        have he : (ins.levels j).selectors = (D.selectorInstructions F κ ellP t start).1 :=
          D.level_selectors F κ ellP (C.encryptionPrefixWidth I) l seeds j
        rw [(D.selectorInstructions_emit F κ ellP t start).1] at he
        obtain ⟨base, hBase⟩ := D.emitSelectors_contains_node F κ ellP t _ _ hn
        have hS : D.nodeInstructions t node base ∈ (ins.levels j).selectors := he ▸ hBase
        have hp := (D.nodeInstructions t node base).grids_matchings_le_mass
          (correct.selectors_triples_pos j _ hS)
        have hBound := (ins.selectorMass_le_publicWorkMass j hS).trans hMass
        exact ⟨hp.1.trans hBound, hp.2.trans hBound⟩
  change ins.word.length ≤ _
  apply ins.word_length_le_publicWorkMass (bound := bound)
    (by simp only [bound, publicWorkFieldBound]; omega)
    (by simp only [bound, publicWorkFieldBound]; omega)
    (by simp only [bound, publicWorkFieldBound]; omega) hMass hPrefix
  · intro t
    rw [show (ins.levels t).rowStart = _ from correct.2.2.2 t]
    refine hTape.trans' ?_
    unfold InstructionList.tapeWidth
    apply Nat.add_le_add_left
    exact Finset.sum_le_sum (fun s _ => by split <;> first | exact le_rfl | exact Nat.zero_le _)
  · intro t p hp
    exact ⟨(correct.2.1 t).2.2.1 p hp, fun q hq => hCandidate q
      (D.firstProducts_pointer_mem l (seeds ++ D.weightPointers) t hp hq)⟩
  · intro t p hp
    exact ⟨(correct.2.1 t).2.2.2.1 p hp, fun q hq => hCandidate q
      (D.secondProducts_pointer_mem l (seeds ++ D.weightPointers) t hp hq)⟩
  · intro t S hS
    have hActive := correct.selectors_triples_pos t S hS
    have hSCount := (correct.2.1 t).2.2.2.2.2.2.1 S hS
    have hDraw : S.tapeStart ≤ bound := (Nat.le_add_right _ _).trans (hSCount.2.2.trans hTape)
    obtain ⟨node, _, hNode, hCap, _, _, _⟩ :=
      (correct.2.1 t).2.2.2.2.2.2.2.2.2.2 S hS
    have hNode' := hNode.le.trans (node.1.isLt.le.trans hNodes)
    have hCap' : S.matchingCap ≤ bound := by
      rw [hCap]
      exact (D.schedule.r_le D.rowsPos D.admissible _).trans (by simp only [bound, publicWorkFieldBound]; omega)
    have hSize := (S.grids_matchings_le_mass hActive)
    have hSBound := (ins.selectorMass_le_publicWorkMass t hS).trans hMass
    obtain ⟨hf, hs, hc⟩ := InstructionList.selectorOffsets_le correct t hS
    have hOffsets : (1 + InstructionList.publicWorkRowFactor F κ) * ins.publicWorkMass ≤ bound := by
      unfold bound publicWorkFieldBound
      change _ ≤ _ + (1 + InstructionList.publicWorkRowFactor F κ) * ins.publicWorkMass + _ + _
      omega
    have hColumn : 2 * SelectorPayloadLength F κ * ins.publicWorkMass ^ 2 ≤ bound := by
      unfold bound publicWorkFieldBound
      change _ ≤ _ + 2 * SelectorPayloadLength F κ * ins.publicWorkMass ^ 2 + _
      omega
    refine ⟨hActive, hSCount.1, ?_, ?_⟩
    · have hGrids := hSize.1.trans hSBound
      have hMatches := hSize.2.trans hSBound
      have hFirst := hf.trans hOffsets
      have hSecond := hs.trans hOffsets
      have hColumns := hc.trans hColumn
      intro n hn
      simp only [SelectionInstructions.headerFields, List.mem_cons, List.mem_nil_iff, or_false] at hn
      omega
    · intro n hn
      have h : n < (ins.levels t).second.size := InstructionList.omission_lt_second_size correct t hS hn
      have hSize := ins.levelSize_le_publicWorkMass t
      exact (show n ≤ ins.publicWorkMass by omega).trans hMass

end Obfuscation.FE1

end
