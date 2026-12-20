module

public import Obfuscation.Lib.FE1.TerminalLiveRootCircuit
public import Obfuscation.Lib.FE1.TerminalSharedMajorant
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
Outside Lean: cslib-frontier's signed binary length and list encoding
bounds; Mathlib's finite list cardinalities, `ZMod.val_lt`, and
natural binary width.
Checks the full encoded root column advice length, including the
six truth-table ports, finite pattern values, and mask-bit weights.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Sharing OpenPower Cslib.Encoding Turing.MultiTapeTM

variable {C : Configuration} {I : Instance} {b : ℕ}

private theorem terminalPatternAdvice_length_le (hWire : C.terminalWiringInputWidth I ≤ b)
    (sharing : PublicPlan.SharingData (C := C) (I := I)) (cell : SharingCell (C.matrixSide I))
    (template : TerminalTemplate C I) (pattern : RootPattern C.generator.arity) (beta : Bool) :
    (TerminalPatternAdviceEncoding (terminalPatternAdvice sharing cell template pattern beta)).length ≤
      terminalAdvicePairCost (terminalAdviceListCost 6 b) 320 := by
  unfold TerminalPatternAdviceEncoding terminalPatternAdvice
  apply terminalAdvicePair_length_le
  · apply terminalAdviceList_length_le _ (by simp only [List.length_ofFn, le_refl])
    intro port hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact terminalAdviceUnary_length_le ((terminalPatternWire C I template pattern cell.1 i).isLt.le.trans hWire)
  · change (encList encIntBin _).length ≤ terminalAdviceListCost 64 2
    apply terminalAdviceList_length_le _ (by rw [List.length_ofFn]; decide)
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    have bitLength (x : ZMod 2) : (encIntBin (x.val : ℤ)).length ≤ 2 := by
      rw [length_encIntBin, Int.natAbs_natCast]
      exact Nat.add_le_add_right (Nat.size_le.mpr x.val_lt) 1
    exact bitLength _

private theorem terminalTermsForTemplate_length (sharing : PublicPlan.SharingData (C := C) (I := I))
    (cell : SharingCell (C.matrixSide I)) (template : TerminalTemplate C I) (block : ℕ) (beta : Bool) (weight : ℤ) :
    (terminalTermsForTemplate sharing cell template block beta weight).length = 2 ^ (6 * C.generator.arity) := by
  simp [terminalTermsForTemplate, RootPattern, def_bits]

private theorem terminalTerm_length_le (h : TerminalAdviceDimensions C I b)
    (sharing : PublicPlan.SharingData (C := C) (I := I)) (cell : SharingCell (C.matrixSide I))
    (template : TerminalTemplate C I) (block : ℕ) (beta : Bool) (weight : ℤ)
    (hBlock : block ≤ b) (hWeight : (encIntBin weight).length ≤ 4 * b + 11)
    {term : TerminalRootTerm} (mem : term ∈ terminalTermsForTemplate sharing cell template block beta weight) :
    (TerminalRootTermEncoding term).length ≤ terminalAdvicePairCost (terminalAdvicePairCost b b)
      (terminalAdvicePairCost (4 * b + 11) (terminalAdvicePairCost (terminalAdviceListCost 6 b) 320)) := by
  let ordinal := rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I) C.generator.arity
  unfold terminalTermsForTemplate at mem
  obtain ⟨pattern, _, rfl⟩ := List.mem_map.mp mem
  have root : ((ordinal (template, pattern)).val : ℕ) ≤ b := (ordinal (template, pattern)).isLt.le.trans h.roots
  exact terminalAdvicePair_length_le _ _
    (terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le root) (terminalAdviceUnary_length_le hBlock))
    (terminalAdvicePair_length_le _ _ hWeight (terminalPatternAdvice_length_le h.wired sharing cell template pattern beta))

private theorem terminalRootMaskWidth_le (h : TerminalAdviceDimensions C I b) :
    maskWidth (C.scalarTapeWidth I) (C.groupW I) ≤ 4 * b + 8 := by
  have ht := h.raw
  have hg : C.groupW I ^ 4 ≤ C.scalarTapeWidth I := by
    change C.groupW I ^ 4 ≤ C.implementation.upperOrderCoefficient * C.groupIndex I + 2 * C.groupW I ^ 4
    omega
  change 2 * C.scalarTapeWidth I + 2 * C.groupW I ^ 4 + 8 ≤ _
  omega

def terminalRootTermCost {R : Type*} [Semiring R] (b : R) : R :=
  terminalAdvicePairCost (terminalAdvicePairCost b b)
    (terminalAdvicePairCost (4 * b + 11) (terminalAdvicePairCost (terminalAdviceListCost 6 b) 320))

def terminalRootTermsCost {R : Type*} [Semiring R] (patterns : ℕ) (b : R) : R :=
  terminalAdviceListCost ((3 + b * (4 * b + 8)) * (patterns : R)) (terminalRootTermCost b)

set_option maxHeartbeats 700000 in
private theorem terminalRootColumnTerms_length_le (h : TerminalAdviceDimensions C I b)
    (sharing : PublicPlan.SharingData (C := C) (I := I)) (col : TerminalRootColumn C I) :
    (encList TerminalRootTermEncoding (terminalRootColumnTerms sharing col)).length ≤
      terminalRootTermsCost (2 ^ (6 * C.generator.arity)) b := by
  let p := 2 ^ (6 * C.generator.arity)
  let L := maskWidth (C.scalarTapeWidth I) (C.groupW I)
  have boundL : L ≤ 4 * b + 8 := terminalRootMaskWidth_le h
  have boundShare : C.shares I ≤ b :=
    (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have boundOne : (encIntBin 1).length ≤ 4 * b + 11 := by
    change 2 ≤ 4 * b + 11
    omega
  have boundNeg : (encIntBin (-1)).length ≤ 4 * b + 11 := by
    change 2 ≤ 4 * b + 11
    omega
  have boundPow (bit : Fin L) : (encIntBin ((2 : ℤ) ^ bit.val)).length ≤ 4 * b + 11 := by
    rw [length_encIntBin, Int.natAbs_pow]
    have hsize : ((2 : ℕ) ^ bit.val).size ≤ bit.val + 1 := by
      exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    change ((2 : ℕ) ^ bit.val).size + 1 ≤ _
    have := bit.isLt.trans_le boundL
    omega
  unfold terminalRootTermsCost
  simp only [Nat.cast_id]
  apply terminalAdviceList_length_le
  · rcases col with ⟨cell, emission | scalar⟩
    · let template : TerminalTemplate C I := .inl emission
      let opt := templateInputRead sharing cell template
      change (terminalTermsForTemplate sharing cell template 0 false 1 ++
        (opt.map fun i => (finProdFinEquiv i).succ).elim [] (fun j =>
          terminalTermsForTemplate sharing cell template j.val true 1 ++
          terminalTermsForTemplate sharing cell template j.val false (-1))).length ≤ _
      cases hs : opt with
      | none =>
        have h := Nat.mul_le_mul_right p (show 1 ≤ 3 + b * (4 * b + 8) by omega)
        simpa only [Option.map_none, Option.elim_none, List.append_nil, terminalTermsForTemplate_length,
          Nat.one_mul, p] using h
      | some loc =>
        rw [Option.map_some, Option.elim_some, List.length_append, List.length_append]
        simp only [terminalTermsForTemplate_length]
        have h := Nat.mul_le_mul_right p (Nat.le_add_right 3 (b * (4 * b + 8)))
        change p + (p + p) ≤ (3 + b * (4 * b + 8)) * p
        omega
    · change ((List.finRange (C.shares I)).flatMap (fun share =>
        (List.finRange L).flatMap fun bit =>
          terminalTermsForTemplate sharing cell (.inr (share, maskType scalar bit)) 0 false (2 ^ bit.val))).length ≤ _
      simp only [List.length_flatMap, terminalTermsForTemplate_length, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
      change C.shares I * (L * p) ≤ (3 + b * (4 * b + 8)) * p
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul boundShare boundL).trans (Nat.le_add_left _ _))
  · intro term hTerm
    rcases col with ⟨cell, emission | scalar⟩
    · let template : TerminalTemplate C I := .inl emission
      let opt := templateInputRead sharing cell template
      change term ∈ terminalTermsForTemplate sharing cell template 0 false 1 ++
        (opt.map fun i => (finProdFinEquiv i).succ).elim [] (fun j =>
          terminalTermsForTemplate sharing cell template j.val true 1 ++
          terminalTermsForTemplate sharing cell template j.val false (-1)) at hTerm
      rcases List.mem_append.mp hTerm with hZero | hTail
      · exact terminalTerm_length_le h sharing cell template 0 false 1 (Nat.zero_le _) boundOne hZero
      · cases ho : opt with
        | none => simp only [ho, Option.map_none, Option.elim_none, List.not_mem_nil] at hTail
        | some loc =>
          simp only [ho, Option.map_some, Option.elim_some, List.mem_append] at hTail
          let block := (finProdFinEquiv loc).succ
          have hb : block.val ≤ b := block.isLt.le.trans h.blocks
          rcases hTail with hTrue | hFalse
          · exact terminalTerm_length_le h sharing cell template block.val true 1 hb boundOne hTrue
          · exact terminalTerm_length_le h sharing cell template block.val false (-1) hb boundNeg hFalse
    · change term ∈ (List.finRange (C.shares I)).flatMap (fun share =>
        (List.finRange L).flatMap fun bit =>
          terminalTermsForTemplate sharing cell (.inr (share, maskType scalar bit)) 0 false (2 ^ bit.val)) at hTerm
      obtain ⟨share, _, hTerm⟩ := List.mem_flatMap.mp hTerm
      obtain ⟨bit, _, hTerm⟩ := List.mem_flatMap.mp hTerm
      exact terminalTerm_length_le h sharing cell (.inr (share, maskType scalar bit)) 0 false _ (Nat.zero_le _)
        (boundPow bit) hTerm

/-- Full coefficient advice cost for shape indices up to `rows`. -/
def terminalRootAdviceCost {R : Type*} [Semiring R] (patterns : ℕ) (shared rows : R) : R :=
  terminalAdvicePairCost shared (terminalAdvicePairCost (terminalAdvicePairCost shared shared)
    (terminalAdvicePairCost (terminalAdvicePairCost rows rows) (terminalRootTermsCost patterns shared)))

set_option maxHeartbeats 650000 in
theorem terminalRootBranchAdvice_length_le {o rows q i j : ℕ}
    (h : TerminalSharedMajorant C I b) (S : SetupPlan C I o) (hi : i ≤ rows) (hj : j ≤ rows) :
    (TerminalLiveRootAdviceEncoding (terminalRootBranchAdvice S q i j)).length ≤
      terminalRootAdviceCost (2 ^ (6 * C.generator.arity)) b rows := by
  have hA := h.liveLevelAdvice S.hk
  have hI := terminalAdviceUnary_length_le hi
  have hJ := terminalAdviceUnary_length_le hj
  unfold terminalRootBranchAdvice terminalRootAdviceCost
  split
  · rename_i hCol
    let col := (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)).symm ⟨q, hCol⟩
    have hRow := terminalAdviceUnary_length_le (col.1.1.isLt.le.trans h.side)
    have hCol := terminalAdviceUnary_length_le (col.1.2.isLt.le.trans h.side)
    have hTerms := terminalRootColumnTerms_length_le h.toTerminalAdviceDimensions S.sharing col
    exact terminalAdvicePair_length_le _ _ hA (terminalAdvicePair_length_le _ _
      (terminalAdvicePair_length_le _ _ hRow hCol)
      (terminalAdvicePair_length_le _ _ (terminalAdvicePair_length_le _ _ hI hJ) hTerms))
  · have hZero := terminalAdviceUnary_length_le (Nat.zero_le b)
    have hEmpty : (encList TerminalRootTermEncoding []).length ≤ terminalRootTermsCost (2 ^ (6 * C.generator.arity)) b := by
      simp only [encList_nil, List.length_nil, Nat.zero_le]
    exact terminalAdvicePair_length_le _ _ hA (terminalAdvicePair_length_le _ _
      (terminalAdvicePair_length_le _ _ hZero hZero)
      (terminalAdvicePair_length_le _ _ (terminalAdvicePair_length_le _ _ hI hJ) hEmpty))

open Polynomial in
theorem eval_terminalRootAdviceCost (Y patterns : ℕ) (shared rows : Polynomial ℕ) :
    (terminalRootAdviceCost patterns shared rows).eval Y =
      terminalRootAdviceCost patterns (shared.eval Y) (rows.eval Y) := by
  simp only [terminalRootAdviceCost, terminalRootTermsCost, terminalRootTermCost, terminalAdvicePairCost,
    terminalAdviceListCost, eval_add, eval_mul, eval_natCast, eval_one, eval_ofNat, Nat.cast_id]

end Obfuscation.FE1

end
