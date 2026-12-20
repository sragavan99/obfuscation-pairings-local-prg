module

public import Obfuscation.Lib.FE1.OrderDepthDependence
public import Obfuscation.Lib.FE1.OrderSelectionLayout
public import Obfuscation.Lib.FE1.OrderStateInvariance

/-!
Outside Lean: Lean's `List.exists_of_findSome?_eq_some`, `List.findIdx_getElem`,
`List.find?_some`, and list and array indexed-lookup equations.
Checks that the selector tape of a level enters only its children and later
honest inputs, leaving its own state and the earlier prefix independent.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Bilinear ExpGarbling

variable {C : Configuration} {I : Instance} {o n : ℕ} {S : SetupPlan C I o}
variable (H K : OrderHonestState S)

private theorem selectorAt_spec {idx : ℕ} {old : Fin C.levels} {node : SelectionInstructions}
    (hit : H.encryption.selectorAt idx = some (old, node)) :
    node ∈ (S.plan.instructions.levels old).selectors ∧ node.node = idx := by
  unfold EncryptionState.selectorAt at hit
  obtain ⟨level, _, h⟩ := List.exists_of_findSome?_eq_some hit
  change (Option.map (fun sel : SelectionInstructions => (level, sel))
    ((H.encryption.pk.instructions.levels level).selectors.find? (fun p => p.node == idx))) =
      some (old, node) at h
  obtain ⟨n, hs, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  have labels := List.find?_some hs
  have equal := congrArg PublicKey.instructions H.publicKey_eq
  rw [equal] at hs
  exact ⟨List.mem_of_find?_eq_some hs, beq_iff_eq.mp labels⟩

theorem probeWeights_congr_before (cutoff : ℕ)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (words : ∀ (old : Fin C.levels), old.val < cutoff → ∀ node ∈ (S.plan.instructions.levels old).selectors,
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) :
    let D := S.plan.descent
    ∀ address, address.level < cutoff → ∀ step shape i,
      D.probeWeights H.encryption.readPointer address step shape i =
      D.probeWeights K.encryption.readPointer address step shape i := by
  let D := S.plan.descent
  dsimp only
  intro address before step shape i
  let idx := D.forestShapes.findIdx fun node => decide (node.address = address)
  have hread (old : Fin C.levels) (node : SelectionInstructions) (hit : H.encryption.selectorAt idx = some (old, node)) :
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape := by
    obtain ⟨mem, label⟩ := H.selectorAt_spec hit
    obtain ⟨sel, hsel, offsets, heq⟩ := planSelector_node hPlan mem
    have tag : sel.1.val = idx := (congrArg SelectionInstructions.node heq).symm.trans label
    have hfind : idx < D.forestShapes.length := tag ▸ sel.1.isLt
    have haddr : (D.nodeAt sel).address = address := by
      have h := List.findIdx_getElem (xs := D.forestShapes) (p := fun n => decide (n.address = address)) (w := hfind)
      have pos : sel.1 = ⟨idx, hfind⟩ := Fin.ext tag
      have eq := congrArg D.forestShapes.get pos
      exact (congrArg ForestNodeShape.address eq).trans (of_decide_eq_true h)
    have level := (D.selectionNode_data hsel).1
    change (D.nodeAt sel).address.level = old.val at level
    rw [haddr] at level
    exact words old (level ▸ before) node mem
  have weight (j b : ℕ) (grid : Bool) : H.encryption.weight idx i.val j b grid =
      K.encryption.weight idx i.val j b grid :=
    H.weight_eq_of_selectorWords K idx i.val j b grid hread
  unfold DescentPlan.probeWeights
  dsimp only
  apply (Weights.mk.injEq ..).mpr
  constructor <;> funext item <;> apply congrArg (Cslib.BitString.equivFin _) <;> funext bit
  · exact weight _ bit.val true
  · exact weight _ bit.val false

private theorem probeArrays_congr (seed : H.encryption.seeds = K.encryption.seeds) :
    let lits := rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity (C.nativeLength I)
    DescentPlan.probeArrays lits H.encryption.readPointer = DescentPlan.probeArrays lits K.encryption.readPointer := by
  dsimp only
  funext r i b j
  have read (s a j b : ℕ) (positive : Bool) : H.encryption.readPointer (.seed s a j b positive) =
      K.encryption.readPointer (.seed s a j b positive) := by
    simp only [EncryptionState.readPointer, seed]
  unfold DescentPlan.probeArrays rootLiterals
  dsimp only
  exact congrArg (fun bit : Bool => if bit then (1 : ℤ) else 0) (read _ _ _ _ _)

theorem privateSums_congr_before (cutoff : ℕ) (t : Fin C.levels) (before : t.val ≤ cutoff)
    (seeds : H.encryption.seeds = K.encryption.seeds)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (words : ∀ (old : Fin C.levels), old.val < cutoff → ∀ node ∈ (S.plan.instructions.levels old).selectors,
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) :
    H.privateSums t = K.privateSums t := by
  have numerical := S.plan.descent.numericalSecond_congr_le _ _
    (rootArrays H.encryption.seeds) before (H.probeWeights_congr_before K cutoff hPlan words) true
  unfold privateSums
  simp only [← seeds, numerical]

private theorem bool_eq_of_bits {x y : Bool} (h : (if x then (1 : ℤ) else 0) = if y then 1 else 0) :
    x = y := by
  cases x <;> cases y <;> simp_all

theorem instructionProducts_congr_before (cutoff : ℕ) (t : Fin C.levels) (before : t.val ≤ cutoff)
    (seeds : H.encryption.seeds = K.encryption.seeds)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (correct : S.plan.InstructionsCorrect)
    (words : ∀ (old : Fin C.levels), old.val < cutoff → ∀ node ∈ (S.plan.instructions.levels old).selectors,
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) :
    (∀ (j : ℕ) (product : BitProduct), (S.plan.instructions.levels t).first[j]? = some product →
      product.value H.encryption.readPointer = product.value K.encryption.readPointer) ∧
    (∀ (j : ℕ) (product : BitProduct), (S.plan.instructions.levels t).second[j]? = some (some product) →
      product.value H.encryption.readPointer = product.value K.encryption.readPointer) := by
  let D := S.plan.descent
  let lits : RootLiterals C.levels (C.matrixSide I) (C.nativeLength I) _ :=
    rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  let arrays := DescentPlan.probeArrays lits H.encryption.readPointer
  have same := H.probeWeights_congr_before K cutoff hPlan words
  have arraysEq : DescentPlan.probeArrays lits K.encryption.readPointer = arrays := (H.probeArrays_congr K seeds).symm
  have firstEq := D.numericalFirst_congr_le _ _ arrays before same
  have secondEq := D.numericalSecond_congr_le _ _ arrays before same false
  let level := S.plan.instructions.levels t
  have sizes := correct.2.1 t
  have valuesH := correct.2.2.1 H.encryption.readPointer t
  have valuesK := correct.2.2.1 K.encryption.readPointer t
  refine ⟨?_, ?_⟩
  · intro j product hj
    change level.first[j]? = some product at hj
    have fits : j < level.first.size := ((Array.getElem?_eq_some_iff).mp hj).choose
    let J := (⟨j, fits.trans_eq sizes.1⟩ : Fin (D.rawFirstCount t.val))
    have eqH := valuesH.1 J
    have eqK := valuesK.1 J
    change _ = (if (level.first[j]?.getD ⟨false, []⟩).value H.encryption.readPointer then 1 else 0) at eqH
    change D.numericalFirst (D.numericalForest (D.probeWeights K.encryption.readPointer)
      (DescentPlan.probeArrays lits K.encryption.readPointer)) t.val J =
      (if (level.first[j]?.getD ⟨false, []⟩).value K.encryption.readPointer then 1 else 0) at eqK
    rw [arraysEq] at eqK
    simp only [hj, Option.getD_some] at eqH eqK
    exact bool_eq_of_bits (eqH.symm.trans ((congrFun firstEq J).trans eqK))
  · intro j product hj
    change level.second[j]? = some (some product) at hj
    have fits : j < level.second.size := ((Array.getElem?_eq_some_iff).mp hj).choose
    let J := (⟨j, fits.trans_eq sizes.2.1⟩ : Fin (D.rawSecondCount t.val))
    have omitted : S.plan.instructions.isOmitted t J.val = false := by
      change (match level.second[j]? with | some none => true | _ => false) = false
      rw [hj]
    have eqH := valuesH.2 J omitted
    have eqK := valuesK.2 J omitted
    change _ = (if ((level.second[j]?.join).getD ⟨false, []⟩).value H.encryption.readPointer then 1 else 0) at eqH
    change D.numericalSecond (DescentPlan.probeArrays lits K.encryption.readPointer)
      (D.numericalForest (D.probeWeights K.encryption.readPointer) (DescentPlan.probeArrays lits K.encryption.readPointer))
      t.val false J = (if ((level.second[j]?.join).getD ⟨false, []⟩).value K.encryption.readPointer then 1 else 0) at eqK
    rw [arraysEq] at eqK
    simp only [hj, Option.join, Option.bind_some] at eqH eqK
    exact bool_eq_of_bits (eqH.symm.trans ((congrFun secondEq J).trans eqK))


theorem selectorData_withMasks_congr (old t : Fin C.levels) (node : SelectionInstructions)
    (master : S.quadMaster old H.setupTail = S.quadMaster old K.setupTail)
    (row : H.fieldRows old = K.fieldRows old)
    (sums : H.privateSums old = K.privateSums old)
    (masks : node.Omission → SelectorMasks C.pairing (C.groupIndex I) (S.groups old)) :
    ({H.selectorData old t node with masks := masks}) = {K.selectorData old t node with masks := masks} := by
  simp only [selectorData, master, row, sums]

theorem retapeSelector_preserves_prefix (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (correct : S.plan.InstructionsCorrect)
    (master : ∀ j, S.quadMaster j H.setupTail = S.quadMaster j K.setupTail)
    (rowWords : ∀ j, ∀ i : Fin 6,
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels j).rowStart + i.val * C.scalarTapeWidth I)
        H.encryption.tape =
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels j).rowStart + i.val * C.scalarTapeWidth I)
        K.encryption.tape)
    (words : ∀ j < old, ∀ node ∈ (S.plan.instructions.levels j).selectors,
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape)
    (seeds : H.encryption.seeds = K.encryption.seeds)
    (shares : H.encryption.inputShares = K.encryption.inputShares)
    (rawB : H.encryption.rawB = K.encryption.rawB) :
    H.finishOrderLevel (n := n) t = K.finishOrderLevel t ∧
      H.completeLevel old = K.completeLevel old ∧
      ∀ node (masks : node.Omission → SelectorMasks C.pairing (C.groupIndex I) (S.groups old)),
        ({H.selectorData old t node with masks := masks}) = {K.selectorData old t node with masks := masks} := by
  have sums (j : Fin C.levels) (hj : j ≤ old) : H.privateSums j = K.privateSums j :=
    H.privateSums_congr_before K old.val j hj seeds hPlan words
  have retained (j : Fin C.levels) (hj : j ≤ old) : H.completeLevel j = K.completeLevel j := by
    have less (prev : Fin C.levels) (hp : InstructionList.previousLevel j = some prev) : prev < old :=
      lt_of_lt_of_le (Nat.lt_of_succ_le (InstructionList.previousLevel_succ hp).le) hj
    obtain ⟨first, second⟩ := H.instructionProducts_congr_before K old.val j hj seeds hPlan correct words
    have data := H.quadData_congr_of_products K j (fun k _ => master k) (fun k _ => rowWords k)
      (fun k hp => words k (less k hp)) shares (sums j hj) first second
    exact H.completeLevel_congr K j (master j) (H.fieldRows_congr K j (rowWords j)) data
  have finish := H.finishOrderLevel_congr (n := n) K t rawB (fun j h => retained j (by
    have succ := InstructionList.previousLevel_succ hprev
    change j.val ≤ old.val
    change j.val < t.val at h
    omega))
  exact ⟨finish, retained old le_rfl, fun node masks =>
    H.selectorData_withMasks_congr K old t node (master old) (H.fieldRows_congr K old (rowWords old))
      (sums old le_rfl) masks⟩
end Obfuscation.FE1.OrderHonestState

end

