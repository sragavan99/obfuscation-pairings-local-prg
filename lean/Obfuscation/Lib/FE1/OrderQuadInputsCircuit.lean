module

public import Obfuscation.Lib.FE1.OrderOmittedCircuit
public import Obfuscation.Lib.FE1.SelectorHonestIncoming
import Obfuscation.Lib.FE1.OrderQuadCodec
public import Obfuscation.Statements.def_instruction_list

/-!
Checks the native active-level quadratic input circuits for fixed shares, selector advice,
and live pointers. This includes root repetition and the omitted right-hand entries.
Outside Lean: Lean's `List.flatMap_congr` and conditional and option branch laws, and
Mathlib's `ZMod.val_zero`, `ZMod.val_one''`, `Nat.cast_zero`, and `Nat.cast_one`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Sharing

variable {C : Configuration} {I : Instance} {o : ℕ}

namespace OrderHonestState

private theorem encodedBit_cast {S : SetupPlan C I o} (H : OrderHonestState S) (t : Fin C.levels) (bit : Bool) :
    (((if bit then 1 else 0 : (H.encryption.pk.quad t).group.Scalar).val : ℕ) :
      C.pairing.Scalar (C.groupIndex I) (S.groups t)) = selectorBitValue bit := by
  have hOrder : (H.encryption.pk.quad t).group.order ≠ 1 := by
    rw [H.encodedGroup_eq t, EncodedGroup.ofDescription_order]
    exact Nat.ne_of_gt ((C.pairing.orderFloor_ge_two _).trans (C.pairing.orderFloor_le _ _))
  cases bit <;> simp [selectorBitValue, ZMod.val_one'' hOrder]

private theorem previousLevel_eq_none_iff (t : Fin C.levels) :
    InstructionList.previousLevel t = none ↔ t.val = 0 := by
  unfold InstructionList.previousLevel
  by_cases h : t.val = 0 <;> simp [h]

def rootLeftFactor (shares : SharingInputShares (C.extendedWidth I) (C.shares I)) (block : ℕ) : Bool :=
  if block = 0 then true else (rootInputPointer (C.shares I) (C.extendedWidth I) block).elim false
    (fun pair => decide (shares pair.1 pair.2 = 1))

/-- At the root the left word is repeated according to the fixed input shares. -/
theorem rootQuadDataLeft {S : SetupPlan C I o} (H : OrderHonestState S) (t : Fin C.levels)
    (root : InstructionList.previousLevel t = none) (i : Fin (S.plan.firstWidth t)) :
    let base := (S.plan.instructions.levels t).first
    let width := max 3 base.size
    (H.quadData t).z₁ i =
      if rootLeftFactor H.encryption.inputShares (i.val / width) then
        match base[i.val % width]? with
        | some p => selectorBitValue (p.value H.encryption.readPointer)
        | none => 0
      else 0 := by
  have hRoot := (previousLevel_eq_none_iff t).mp root
  have hIns : H.encryption.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  unfold quadData EncryptionState.firstList
  dsimp only
  simp only [Fin.val_cast, hIns, hRoot, ite_true, EncryptionState.incoming, root, Option.elim_none]
  let base := (S.plan.instructions.levels t).first
  let width := max 3 base.size
  let field := C.pairing.Scalar (C.groupIndex I) (S.groups t)
  let G := (H.encryption.pk.quad t).group
  let value : G.Scalar := match base[i.val % width]? with
    | some p => if p.value H.encryption.readPointer then 1 else 0
    | none => 0
  let output : field := match base[i.val % width]? with
    | some p => selectorBitValue (p.value H.encryption.readPointer)
    | none => 0
  have hValue : (value.val : field) = output := by
    unfold value output
    cases h : base[i.val % width]? with
    | none => simp only [ZMod.val_zero, Nat.cast_zero]
    | some p => exact H.encodedBit_cast t (p.value H.encryption.readPointer)
  have hRead (j : ℕ) : ((#[] : Array G.Scalar)[j]?.getD 0) = 0 := rfl
  simp only [hRead]
  change ((if i.val / width = 0 then value else
    (rootInputPointer (C.shares I) (C.extendedWidth I) (i.val / width)).elim 0 fun pair =>
      if H.encryption.inputShares pair.1 pair.2 = 1 then value else 0).val : field) =
    if rootLeftFactor H.encryption.inputShares (i.val / width) then output else 0
  by_cases hBlock : i.val / width = 0
  · simp only [rootLeftFactor, hBlock, ite_true]
    exact hValue
  · simp only [rootLeftFactor, hBlock, ite_false]
    cases hPtr : rootInputPointer (C.shares I) (C.extendedWidth I) (i.val / width) with
    | none => simp only [Option.elim_none, ZMod.val_zero, Nat.cast_zero, Bool.false_eq_true, ite_false]
    | some pair =>
      simp only [Option.elim_some, decide_eq_true_eq]
      split
      · exact hValue
      · simp only [ZMod.val_zero, Nat.cast_zero]

/-- At the root there are no incoming right-hand entries. -/
theorem rootQuadDataRight {S : SetupPlan C I o} (H : OrderHonestState S) (t : Fin C.levels)
    (root : InstructionList.previousLevel t = none) (i : Fin (S.plan.secondWidth t)) :
    let base := (S.plan.instructions.levels t).second
    (H.quadData t).z₂ i = match base[i.val]? with
      | some (some p) => selectorBitValue (p.value H.encryption.readPointer)
      | some none => (H.privateSums t i : C.pairing.Scalar (C.groupIndex I) (S.groups t))
      | none => 0 := by
  have hIns : H.encryption.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  unfold quadData EncryptionState.secondList
  dsimp only
  simp only [Fin.val_cast, hIns, EncryptionState.incoming, root, Option.elim_none]
  cases h : (S.plan.instructions.levels t).second[i.val]? with
  | none => simp [ZMod.val_zero]
  | some entry =>
    cases entry with
    | none => rfl
    | some p => exact H.encodedBit_cast t (p.value H.encryption.readPointer)

variable {α : Type} {n : ℕ} {src : α → def_bits n}

/-- One common cost covering a product, an incoming entry, or a private sum. -/
def quadInputEntryGates (S : SetupPlan C I o) (t : Fin C.levels) (readCost : ℕ) : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let degree := 4 * (C.levels + 1) ^ 2
  SelectorPointerCircuit.bitProductScalarCost F κ degree readCost +
    SelectorHonestAdvice.incomingEntryCost F κ (C.scalarTapeWidth I) (S.plan.instructions.incoming t) +
    ProbeSum.scalarCost F κ (C.matrixSide I) degree readCost

private theorem incoming_eq_of_advice {S : SetupPlan C I o} (H : OrderHonestState S)
    (old t : Fin C.levels) (advice : ∀ node, SelectorHonestAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node)
    (hAdvice : ∀ node ∈ (S.plan.instructions.levels old).selectors, H.selectorHonestAdvice old t node = advice node) :
    SelectorHonestAdvice.incoming (S.groups t) (S.plan.instructions.levels old).selectors
      (H.selectorHonestAdvice old t) =
    SelectorHonestAdvice.incoming (S.groups t) (S.plan.instructions.levels old).selectors advice := by
  unfold SelectorHonestAdvice.incoming
  apply Prod.ext
  · exact List.flatMap_congr fun node h => by rw [hAdvice node h]
  · exact List.flatMap_congr fun node h => by rw [hAdvice node h]

variable (S : SetupPlan C I o) (K : Fin C.levels → QuadProcessor C.pairing (C.groupIndex I) src)
variable (H : (x : α) → OrderHonestState { S with groups := fun t => (K t).desc x })
variable (t : Fin C.levels)
variable {readCost : ℕ} (hRead : ∀ q, QuadComputes src (fun x (_ : Fin 1) => (H x).encryption.readPointer q) readCost)

include hRead in
/-- Compute a single active-level left operand from fixed advice and live pointer circuits. -/
theorem quadLeft_computes
    (shares : SharingInputShares (C.extendedWidth I) (C.shares I)) (hShares : ∀ x, (H x).encryption.inputShares = shares)
    (advice : ∀ node, SelectorHonestAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node)
    (hAdvice : ∀ x old, InstructionList.previousLevel t = some old →
      ∀ node ∈ (S.plan.instructions.levels old).selectors, (H x).selectorHonestAdvice old t node = advice node)
    (hInstructions : S.plan.InstructionsCorrect)
    (i : Fin (S.plan.firstWidth t)) :
    (K t).ScalarComputes (fun x => ((H x).quadData t).z₁ i) (quadInputEntryGates S t readCost) := by
  let base := (S.plan.instructions.levels t).first
  have hProduct (j : ℕ) (p : BitProduct) (h : base[j]? = some p) :
      (K t).ScalarComputes (fun x => selectorBitValue (p.value (H x).encryption.readPointer))
        (quadInputEntryGates S t readCost) := by
    apply (SelectorPointerCircuit.bitProductScalar (K t) p (fun x => (H x).encryption.readPointer)
      ((hInstructions.2.1 t).2.2.1 p (List.mem_of_getElem? (by simpa using h))) (fun q _ => hRead q)).budget
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  cases prev : InstructionList.previousLevel t with
  | none =>
    let width := max 3 base.size
    have he (x : α) : ((H x).quadData t).z₁ i = if rootLeftFactor shares (i.val / width) then
        (match base[i.val % width]? with
          | some p => selectorBitValue (p.value (H x).encryption.readPointer)
          | none => 0) else 0 := by
      have ho := (H x).rootQuadDataLeft t prev i
      dsimp only at ho
      rw [hShares x] at ho
      exact ho
    by_cases hFactor : rootLeftFactor shares (i.val / width) = true
    · cases hp : base[i.val % width]? with
      | none =>
        apply ((K t).scalarZero.budget (Nat.zero_le _)).eq_output
        intro x
        congr 1
        simpa only [hFactor, hp, ite_true] using (he x).symm
      | some p =>
        apply (hProduct _ p hp).eq_output
        intro x
        congr 1
        simpa only [hFactor, hp, ite_true] using (he x).symm
    · apply ((K t).scalarZero.budget (Nat.zero_le _)).eq_output
      intro x
      congr 1
      simpa only [ite_eq_right hFactor] using (he x).symm
  | some old =>
    let nodes := (S.plan.instructions.levels old).selectors
    have hNodes : S.plan.instructions.incoming t = nodes := by simp [InstructionList.incoming, prev, nodes]
    have he (x : α) : ((H x).quadData t).z₁ i = match base[i.val]? with
        | some p => selectorBitValue (p.value (H x).encryption.readPointer)
        | none => (SelectorHonestAdvice.incoming ((K t).desc x) nodes advice).1[i.val - base.size]?.getD 0 := by
      have ho := (H x).positiveQuadDataLeft old t prev i
      change _ = match base[i.val]? with
        | some p => selectorBitValue (p.value (H x).encryption.readPointer)
        | none => (SelectorHonestAdvice.incoming ((K t).desc x) nodes ((H x).selectorHonestAdvice old t)).1[i.val - base.size]?.getD 0 at ho
      rw [(H x).incoming_eq_of_advice old t advice (hAdvice x old prev)] at ho
      exact ho
    cases hp : base[i.val]? with
    | none =>
      have hc := SelectorHonestAdvice.incomingLeft_computes (K t) nodes advice (i.val - base.size)
      refine (hc.budget ?_).eq_output fun x => ?_
      · unfold quadInputEntryGates
        rw [hNodes]
        exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
      · congr 1
        simpa only [hp] using (he x).symm
    | some p =>
      apply (hProduct _ p hp).eq_output
      intro x
      congr 1
      simpa only [hp] using (he x).symm

include hRead in
/-- Compute a single active-level right operand, including the omitted-coordinate case. -/
theorem quadRight_computes
    (advice : ∀ node, SelectorHonestAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node)
    (hAdvice : ∀ x old, InstructionList.previousLevel t = some old →
      ∀ node ∈ (S.plan.instructions.levels old).selectors, (H x).selectorHonestAdvice old t node = advice node)
    (hInstructions : S.plan.InstructionsCorrect) (i : Fin (S.plan.secondWidth t)) :
    (K t).ScalarComputes (fun x => ((H x).quadData t).z₂ i) (quadInputEntryGates S t readCost) := by
  let base := (S.plan.instructions.levels t).second
  let incoming (x : α) : (K t).Scalar x := (SelectorHonestAdvice.incoming ((K t).desc x)
    (S.plan.instructions.incoming t) advice).2[i.val - base.size]?.getD 0
  have he (x : α) : ((H x).quadData t).z₂ i = match base[i.val]? with
      | some (some p) => selectorBitValue (p.value (H x).encryption.readPointer)
      | some none => ((H x).privateSums t i : (K t).Scalar x)
      | none => incoming x := by
    cases prev : InstructionList.previousLevel t with
    | none =>
      have ho := (H x).rootQuadDataRight t prev i
      dsimp only at ho
      rw [ho]
      have hEmpty : incoming x = 0 := by
        simp [incoming, InstructionList.incoming, prev, SelectorHonestAdvice.incoming]
      rw [hEmpty]
    | some old =>
      let nodes := (S.plan.instructions.levels old).selectors
      have hNodes : S.plan.instructions.incoming t = nodes := by simp [InstructionList.incoming, prev, nodes]
      have ho := (H x).quadDataRight_withIncoming old t prev i
      change _ = match base[i.val]? with
        | some (some p) => selectorBitValue (p.value (H x).encryption.readPointer)
        | some none => ((H x).privateSums t i : (K t).Scalar x)
        | none => (SelectorHonestAdvice.incoming ((K t).desc x) nodes ((H x).selectorHonestAdvice old t)).2[i.val - base.size]?.getD 0 at ho
      rw [(H x).incoming_eq_of_advice old t advice (hAdvice x old prev)] at ho
      unfold incoming
      rw [hNodes]
      exact ho
  cases hp : base[i.val]? with
  | none =>
    have hc := SelectorHonestAdvice.incomingRight_computes (K t) (S.plan.instructions.incoming t) advice
      (i.val - base.size)
    refine (hc.budget ?_).eq_output fun x => ?_
    · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · congr 1
      simpa only [hp] using (he x).symm
  | some entry =>
    cases entry with
    | none =>
      let plans (x : α) : SetupPlan C I o := { S with groups := fun t => (K t).desc x }
      have hc := privateSums_computes (K t) S.plan plans H (fun _ => rfl) t i.val (fun _ => i)
        (fun _ => rfl) S.plan.descent.rowsPos
        (S.plan.descent.schedule.r_le S.plan.descent.rowsPos S.plan.descent.admissible) hRead
      refine (hc.budget (Nat.le_add_left _ _)).eq_output fun x => ?_
      congr 1
      simpa only [hp] using (he x).symm
    | some p =>
      have hLen := (hInstructions.2.1 t).2.2.2.1 p (List.mem_of_getElem? (by simpa using hp))
      have hc := SelectorPointerCircuit.bitProductScalar (K t) p (fun x => (H x).encryption.readPointer)
        hLen (fun q _ => hRead q)
      refine (hc.budget ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).eq_output fun x => ?_
      congr 1
      simpa only [hp] using (he x).symm

end OrderHonestState

end Obfuscation.FE1
