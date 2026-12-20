module

public import Obfuscation.Lib.FE1.OrderSelectorColumn
import Obfuscation.Proofs.lem_dims
import Obfuscation.Lib.FE1.QuadraticValueLaw
import Obfuscation.Lib.FE1.SelectorWeightedLaw

/-!
Outside Lean: Mathlib's `ZMod.natCast_zmod_val`, `Int.toNat_of_nonneg`,
and `Fin.append_left`, and Lean's list and option lookup equations.

Checks that each honest positive-level quadratic column gives the source-two
power at the corresponding native selector output slot in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Bilinear

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

private theorem selectorBilinearSetup (shape : C.ValidInstance I) (hk : 0 < C.levels) :
    Setup C.levels (C.matrixSide I) (C.nativeLength I) (alpha C.generator) := by
  refine ⟨hk, Nat.two_pow_pos _, C.nativeLength_pos I, C.alpha_pos, C.alpha_lt_one, ?_⟩
  have hWidth : C.matrixSide I = I.matrixWidth C.generator C.compression C.constants := I.routingWidth_eq ..
  rw [hWidth]
  exact (Obfuscation.lem_dims C.generator C.compression C.constants I shape).2.2.2.1.le

set_option maxHeartbeats 900000 in
private theorem selectorNode_form_eval (H : OrderHonestState S) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hInstructions : S.plan.InstructionsCorrect) {old t : Fin C.levels}
    (hp : InstructionList.previousLevel t = some old)
    (hP : C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I)
    (i : Fin (S.plan.instructions.incoming t).length)
    (sel : S.plan.descent.SelectionNode) (hSel : sel ∈ S.plan.descent.selectionNodes old.val)
    (offsets : DescentPlan.Offsets)
    (hNode : (S.plan.instructions.incoming t).get i = S.plan.descent.nodeInstructions old.val sel offsets)
    (slot : SelectorOutputSlot C.pairing (C.groupIndex I) (S.plan.descent.schedule.r (C.matrixSide I) sel.2)
      (Fin (S.plan.descent.grids sel).length) (Fin (S.plan.descent.matchings sel).length)) :
    let D := S.plan.descent
    let node := D.nodeInstructions old.val sel offsets
    let tape := H.selectorTape old t node
    let data := H.selectorData old t node
    let form := D.selectionNodeForm C.pairing (C.groupIndex I) t.val node.firstStart node.secondStart sel
      (selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot)
    quadValue (H.quadData t).z₁ (H.quadData t).z₂
      (fun ij => (form ij : C.pairing.Scalar (C.groupIndex I) (S.groups t))) =
    selectorOutput tape (data.base slot.1) data.row slot.1 (data.sum slot.1).val
      slot.2.1 slot.2.2.1 slot.2.2.2 := by
  classical
  let F := C.pairing
  let κ := C.groupIndex I
  let M := C.matrixSide I
  let D := S.plan.descent
  let R := F.Scalar κ (S.groups t)
  let nodes := S.plan.instructions.incoming t
  let node := D.nodeInstructions old.val sel offsets
  let nativeTape := H.selectorTape old t node
  let data := H.selectorData old t node
  let tape := D.nodeSelectorTape (t := old.val) sel offsets nativeTape
  let base := D.nodeSelectorBase sel data.base
  let row := data.row
  let grids := D.grids sel
  let matchings := D.matchings sel
  let geoSlot := selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot
  let r := D.schedule.r M sel.2
  let ls := selectorLeftOrder F κ r grids matchings
  let rs := selectorRightOrder F κ r grids matchings
  let arrays := rootArrays (arity := C.generator.arity) H.encryption.seeds
  let weights := D.probeWeights H.encryption.readPointer
  let forest := D.numericalForest weights arrays
  let L := D.levelLayout t.val
  let maps := D.levelAddresses t.val
  let E := D.statesAt t.val forest
  let lbase : Fin (L.firstCount (C.nativeLength I)) → R := fun j => L.firstValue E j
  let rbase : Fin (L.secondCount D.schedule maps) → R := fun j => L.secondValue D.schedule maps E j
  let b₁ := ((nodes.take i.val).map fun n => n.leftCount F κ).sum
  let b₂ := ((nodes.take i.val).map fun n => n.rightCount F κ).sum
  let n₁ := L.firstCount (C.nativeLength I)
  let n₂ := L.secondCount D.schedule maps
  have nextLevel := previousLevel_some hp
  have ht : t.val ≠ 0 := by omega
  have hDecl : node ∈ (S.plan.instructions.levels old).selectors := by
    rw [← PublicPlan.incoming_eq_of_prev hp]
    have h : nodes.get i ∈ nodes := List.get_mem ..
    rw [show nodes.get i = node from hNode] at h
    exact h
  have hd := D.selectionNode_direct_false hSel
  have hdFalse := Bool.eq_false_iff.mpr hd
  have hn₁ : D.rawFirstCount t.val = n₁ := by simp [DescentPlan.rawFirstCount, hd, n₁, L]
  have hn₂ : D.rawSecondCount t.val = n₂ := by simp [DescentPlan.rawSecondCount, hd, n₂, L, maps]
  have hStarts := PublicPlan.incoming_offsets hInstructions hp i
  have hs₁ : node.firstStart = n₁ + b₁ := by
    have h := hStarts.1
    change (nodes.get i).firstStart = D.rawFirstCount t.val + b₁ at h
    exact (congrArg SelectionInstructions.firstStart hNode).symm.trans (h.trans (by rw [hn₁]))
  have hs₂ : node.secondStart = n₂ + b₂ := by
    have h := hStarts.2.1
    change (nodes.get i).secondStart = D.rawSecondCount t.val + b₂ at h
    exact (congrArg SelectionInstructions.secondStart hNode).symm.trans (h.trans (by rw [hn₂]))
  have hls : ls.length = node.leftCount F κ := by
    have hl := congrArg List.length (D.selectorLeftOrder_map_node F κ old.val sel offsets)
    exact hl.symm.trans ((List.length_map ..).trans (node.order_lengths F κ).1)
  have hrs : rs.length = node.rightCount F κ := by
    have hr := congrArg List.length (D.selectorRightOrder_map_node F κ old.val sel offsets)
    exact hr.symm.trans ((List.length_map ..).trans (node.order_lengths F κ).2.1)
  have hBounds₁ : b₁ + ls.length ≤ (nodes.map fun n => n.leftCount F κ).sum := by
    rw [hls]
    exact (show nodes.get i = node from hNode) ▸ selectorBlock_end_le nodes (fun n => n.leftCount F κ) i
  have hBounds₂ : b₂ + rs.length ≤ (nodes.map fun n => n.rightCount F κ).sum := by
    rw [hrs]
    exact (show nodes.get i = node from hNode) ▸ selectorBlock_end_le nodes (fun n => n.rightCount F κ) i
  have hLe₁ : n₁ + b₁ + ls.length ≤ S.plan.firstWidth t := by
    unfold PublicPlan.firstWidth InstructionList.firstWidth InstructionList.firstCount
    rw [ite_eq_right ht, (hInstructions.2.1 t).1, hn₁]
    exact (by simpa only [Nat.add_assoc] using Nat.add_le_add_left hBounds₁ n₁ :
      n₁ + b₁ + ls.length ≤ n₁ + (nodes.map fun n => n.leftCount F κ).sum).trans (le_max_right _ _)
  have hLe₂ : n₂ + b₂ + rs.length ≤ S.plan.secondWidth t := by
    unfold PublicPlan.secondWidth InstructionList.secondWidth InstructionList.secondCount
    rw [(hInstructions.2.1 t).2.1, hn₂]
    exact (by simpa only [Nat.add_assoc] using Nat.add_le_add_left hBounds₂ n₂ :
      n₂ + b₂ + rs.length ≤ n₂ + (nodes.map fun n => n.rightCount F κ).sum).trans (le_max_right _ _)
  let a₁ := S.plan.firstWidth t - (n₁ + b₁ + ls.length)
  let a₂ := S.plan.secondWidth t - (n₂ + b₂ + rs.length)
  let u := n₁ + (b₁ + (ls.length + a₁))
  let v := n₂ + (b₂ + (rs.length + a₂))
  have hu : S.plan.firstWidth t = u := by dsimp only [u, a₁]; omega
  have hv : S.plan.secondWidth t = v := by dsimp only [v, a₂]; omega
  have hBase₁ (j : Fin (S.plan.firstWidth t)) (q : Fin n₁) (h : j.val = q.val) :
      (H.quadData t).z₁ j = lbase q := by
    have hj : j.val < D.rawFirstCount t.val := by rw [h, hn₁]; exact q.isLt
    rw [H.quadData_first_base hInstructions t ht j hj]
    change ((D.numericalFirst forest t.val ⟨j.val, hj⟩ : ℤ) : R) = _
    unfold DescentPlan.numericalFirst
    simp only [dite_eq_right hd]
    exact congrArg lbase (Fin.ext h)
  have hBase₂ (j : Fin (S.plan.secondWidth t)) (q : Fin n₂) (h : j.val = q.val) :
      (H.quadData t).z₂ j = rbase q := by
    have hj : j.val < D.rawSecondCount t.val := by rw [h, hn₂]; exact q.isLt
    rw [H.quadData_second_base hInstructions t j hj]
    change ((D.numericalSecond arrays forest t.val true ⟨j.val, hj⟩ : ℤ) : R) = _
    unfold DescentPlan.numericalSecond
    simp only [dite_eq_right hd, Bool.true_or, ite_true]
    exact congrArg rbase (Fin.ext h)
  have hSlot₁ (j : Fin (S.plan.firstWidth t)) (q : Fin ls.length) (h : j.val = n₁ + b₁ + q.val) :
      (H.quadData t).z₁ j = selectorLeftValue tape base row (ls.get q) := by
    have hp' : q.val < ((nodes.get i).leftOrder F κ).length := by
      rw [hNode, (node.order_lengths F κ).1, ← hls]
      exact q.isLt
    have hj : j.val = (nodes.get i).firstStart + q.val := by rw [hNode, hs₁]; exact h
    have read := H.quadData_first_selector hInstructions hp i j q.val hj hp'
    erw [hNode] at read
    have hMatch := mappedSelectorSlot_read (node.leftOrder F κ) ls
      (selectorMapLeft (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel))
      (selectorLeftValue nativeTape data.base row) (selectorLeftValue tape base row)
      (D.selectorLeftOrder_map_node F κ old.val sel offsets)
      (fun x => D.selectorLeftValue_map_node (t := old.val) sel offsets nativeTape data.base row x) q
    exact read.trans hMatch
  have hSlot₂ (j : Fin (S.plan.secondWidth t)) (q : Fin rs.length) (h : j.val = n₂ + b₂ + q.val) :
      (H.quadData t).z₂ j = selectorRightValue tape row (rs.get q) := by
    have hp' : q.val < ((nodes.get i).rightOrder F κ).length := by
      rw [hNode, (node.order_lengths F κ).2.1, ← hrs]
      exact q.isLt
    have hj : j.val = (nodes.get i).secondStart + q.val := by rw [hNode, hs₂]; exact h
    have read := H.quadData_second_selector hInstructions hp i j q.val hj hp'
    erw [hNode] at read
    have hMatch := mappedSelectorSlot_read (node.rightOrder F κ) rs
      (selectorMapRight (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel))
      (selectorRightValue nativeTape row) (selectorRightValue tape row)
      (D.selectorRightOrder_map_node F κ old.val sel offsets)
      (fun x => D.selectorRightValue_map_node (t := old.val) sel offsets nativeTape row x) q
    exact read.trans hMatch
  obtain ⟨lBefore, lAfter, hLeft⟩ := selectorAppendValues_read ls lbase
    (selectorLeftValue tape base row) (H.quadData t).z₁ hu hBase₁ hSlot₁
  obtain ⟨rBefore, rAfter, hRight⟩ := selectorAppendValues_read rs rbase
    (selectorRightValue tape row) (H.quadData t).z₂ hv hBase₂ hSlot₂
  let left := selectorAppendValues lbase lBefore ls (selectorLeftValue tape base row) lAfter
  let right := selectorAppendValues rbase rBefore rs (selectorRightValue tape row) rAfter
  let sh := D.nodeAt sel
  have hLevel : sh.address.level + 1 = t.val := by rw [(D.selectionNode_data hSel).1, nextLevel]
  have hRule : D.rule = selectorInvocationRule D.schedule M (F.elementLength .one κ) (F.elementLength .two κ) := by
    change S.plan.descent.rule = selectorInvocationRule S.plan.descent.schedule M
      (F.elementLength .one κ) (F.elementLength .two κ)
    rw [hPlan]
    rfl
  have hArrays (root : _) : BitArrays (arrays root) := by
    unfold arrays
    rw [← H.rootProbeArrays]
    intro q a j
    unfold DescentPlan.probeArrays
    split <;> simp [IsBit]
  obtain ⟨A, hShape, hMember⟩ := D.nodeAt_numericalParent old.val hSel weights arrays
  let sum := selectorNodePrivateSum D.schedule sel.2 (D.nodeAddresses sel) sh.shape A hShape geoSlot.1
  have hSum : (data.sum slot.1).val = sum.toNat := by
    obtain ⟨j, hPos, _, _, hRead⟩ := H.selectorData_sum_read old t hPlan hInstructions hDecl slot.1
    obtain ⟨q, hPos', _, _⟩ := D.nodePosition_privateSum old.val hSel offsets weights arrays hArrays slot.1
    have hEq : j.val = q.val := hPos.symm.trans hPos'
    have hValue := D.nodePosition_value old.val hSel offsets weights arrays A hShape hMember slot.1 q hPos'
    change (data.sum slot.1).val = (H.privateSums old j).toNat at hRead
    rw [hRead]
    unfold privateSums
    have hLt : j.val < D.rawSecondCount old.val := hEq.symm ▸ q.isLt
    rw [dite_eq_left hLt]
    change (D.numericalSecond arrays forest old.val true ⟨j.val, hLt⟩).toNat = _
    rw [show (⟨j.val, hLt⟩ : Fin (D.rawSecondCount old.val)) = q from Fin.ext hEq, hValue]
    rfl
  have hNonneg : 0 ≤ sum := by
    obtain ⟨q, hPos, hNonneg, _⟩ := D.nodePosition_privateSum old.val hSel offsets weights arrays hArrays slot.1
    have h := D.nodePosition_value old.val hSel offsets weights arrays A hShape hMember slot.1 q hPos
    change D.numericalSecond arrays forest old.val true q = sum at h
    exact h ▸ hNonneg
  let hdiv := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible sel.2
  let Q := selectorWeightedCoefficient F κ D.schedule sel.2 (D.nodeAddresses sel) sh.shape sh.address hdiv
    (descentLevelCoefficient D.schedule D.addresses D.forestShapes t.val) geoSlot
  let child : Fin 2 → Matrix (Fin u) (Fin v) ℤ :=
    selectorWeightedCoefficient F κ D.schedule sel.2 (D.nodeAddresses sel) sh.shape sh.address hdiv
      (fun addr code => selectorExtendCoefficient (descentLevelCoefficient D.schedule D.addresses D.forestShapes t.val addr code))
      geoSlot
  have hChild (inner : Fin 2) :
      quadValue left right (fun ij => (child inner ij.1 ij.2 : R)) =
        tape.matrix geoSlot.2.2.1 geoSlot.1.1 geoSlot.2.1.1 geoSlot.2.2.2 inner *
          tape.column geoSlot.2.2.1 geoSlot.1.2 geoSlot.2.1.2 inner * (sum.toNat : R) := by
    have hExtend : child inner = selectorExtendCoefficient (Q inner) :=
      selectorWeightedCoefficient_extend F κ D.schedule sel.2 (D.nodeAddresses sel) sh.shape
        sh.address hdiv _ geoSlot inner
    have hu' : n₁ ≤ u := Nat.le_add_right ..
    have hv' : n₂ ≤ v := Nat.le_add_right ..
    rw [hExtend]
    refine (quadValue_extendCoefficient hu' hv' (Q inner) left right).trans ?_
    have leq (j : Fin n₁) : left (Fin.castLE hu' j) = lbase j := Fin.append_left ..
    have req (j : Fin n₂) : right (Fin.castLE hv' j) = rbase j := Fin.append_left ..
    simp only [leq, req, lbase, rbase, quadValue_cast_int]
    have eval := D.numericalSelectorWeighted_eval hRule hdFalse (selectorBilinearSetup shape S.hk)
      sel.2 sh.address sh.shape A hShape (D.selectionNode_data hSel).2.2
      weights arrays hArrays hMember tape hP
      (fun x s hs => H.probeWeights_selectorTape hPlan old t nextLevel sel hSel offsets hDecl hP x s hs) geoSlot inner
    dsimp only at eval
    rw [hLevel] at eval
    change quadValue (L.firstValue E) (L.secondValue D.schedule maps E) (fun ij => Q inner ij.1 ij.2) = _ at eval
    rw [eval]
    have hCast : (sum : R) = (sum.toNat : R) :=
      (congrArg (fun x : ℤ => (x : R)) (Int.toNat_of_nonneg hNonneg).symm).trans (Int.cast_natCast _)
    simp only [Int.cast_mul, Int.cast_natCast]
    let m := tape.matrix geoSlot.2.2.1 geoSlot.1.1 geoSlot.2.1.1 geoSlot.2.2.2 inner
    let c := tape.column geoSlot.2.2.1 geoSlot.1.2 geoSlot.2.1.2 inner
    change (m.val : R) * (c.val : R) * (sum : R) = m * c * (sum.toNat : R)
    rw [hCast]
    exact congrArg₂ (fun x y : R => x * y * (sum.toNat : R))
      (ZMod.natCast_zmod_val m) (ZMod.natCast_zmod_val c)
  have hEval := selectorColumn_eval grids matchings (selectorNodeGridOrder_nodup ..)
    (selectorNodeMatchingOrder_nodup ..) (fun g => selectorNodeGridOrder_mem _ _ _ _ g)
    (fun c => selectorNodeMatchingOrder_mem _ _ _ c)
    tape base row lbase lBefore lAfter rbase rBefore rAfter geoSlot.1 geoSlot.2.1
      geoSlot.2.2.1 geoSlot.2.2.2 sum.toNat child hChild
  let newForm := selectorColumn child (selectorSegmentSlots (n₁ + b₁) ls)
    (selectorSegmentSlots (n₂ + b₂) rs) geoSlot
  let oldForm := D.selectionNodeForm F κ t.val node.firstStart node.secondStart sel geoSlot
    (u := S.plan.firstWidth t) (v := S.plan.secondWidth t)
  have hForms (j : Fin (S.plan.firstWidth t) × Fin (S.plan.secondWidth t)) :
      oldForm j = newForm (Fin.cast hu j.1, Fin.cast hv j.2) := by
    rcases j with ⟨p, q⟩
    dsimp only [oldForm, newForm, DescentPlan.selectionNodeForm]
    rw [hs₁, hs₂]
    rfl
  have hQuad :
      quadValue (H.quadData t).z₁ (H.quadData t).z₂ (fun j => (oldForm j : R)) =
      quadValue left right (fun j => (newForm j : R)) := by
    rw [show (H.quadData t).z₁ = (fun i => left (Fin.cast hu i)) from funext hLeft,
      show (H.quadData t).z₂ = (fun j => right (Fin.cast hv j)) from funext hRight]
    have hFormEq : (fun j => (oldForm j : R)) =
        (fun (p, q) => (newForm (Fin.cast hu p, Fin.cast hv q) : R)) :=
      funext fun ⟨p, q⟩ => congrArg (fun z : ℤ => (z : R)) (hForms (p, q))
    rw [hFormEq]
    exact quadValue_transport hu hv left right (fun j => (newForm j : R))
  change quadValue (H.quadData t).z₁ (H.quadData t).z₂ (fun j => (oldForm j : R)) =
    selectorOutput nativeTape (data.base slot.1) row slot.1 (data.sum slot.1).val slot.2.1 slot.2.2.1 slot.2.2.2
  rw [hSum]
  exact hQuad.trans (hEval.trans (D.selectorOutput_map_node (t := old.val) sel offsets nativeTape data.base row slot sum.toNat))

set_option maxHeartbeats 900000 in

theorem quadOrderSelector_columns (H : OrderHonestState S) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hInstructions : S.plan.InstructionsCorrect) {old t : Fin C.levels}
    (hp : InstructionList.previousLevel t = some old)
    (hP : C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I)
    (j : Fin (S.plan.columns t)) :
    let F := C.pairing
    let κ := C.groupIndex I
    let q := H.quadData t
    let columns := (S.plan.instructions.incoming t).flatMap fun node =>
      node.columnPowers (selectorPowersOnTape (S.groups t) (H.selectorData old t node) (H.selectorTape old t node))
    bracketElement F .two κ (S.groups t) (quadValue q.z₁ q.z₂ (q.forms j)) =
      columns[j.val]?.getD 0 := by
  let D := S.plan.descent
  let F := C.pairing
  let κ := C.groupIndex I
  let nodes := S.plan.instructions.incoming t
  let columns := fun node : SelectionInstructions =>
    node.columnPowers (selectorPowersOnTape (S.groups t) (H.selectorData old t node) (H.selectorTape old t node))
  obtain ⟨i, hLo, hHi, hFind⟩ := PublicPlan.incoming_column_find hInstructions hp j
  have hi : nodes.get i ∈ (S.plan.instructions.levels old).selectors := by
    rw [← PublicPlan.incoming_eq_of_prev hp]
    exact List.get_mem ..
  obtain ⟨sel, hSel, offsets, hNode⟩ := planSelector_node hPlan hi
  let node := D.nodeInstructions old.val sel offsets
  change (nodes.get i).columnStart ≤ j.val at hLo
  change j.val < (nodes.get i).columnStart + ((nodes.get i).outputOrder F κ).length at hHi
  rw [hNode] at hLo hHi
  have hWidth : j.val - node.columnStart < (node.outputOrder F κ).length := by
    change node.columnStart ≤ j.val at hLo
    change j.val < node.columnStart + (node.outputOrder F κ).length at hHi
    omega
  let pos := j.val - node.columnStart
  let slot := (node.outputOrder F κ)[pos]'hWidth
  have hSlot : (node.outputOrder F κ)[pos]? = some slot := List.getElem?_eq_getElem hWidth
  have hFind' : (nodes.find? fun p => p.columnStart ≤ j.val &&
      j.val < p.columnStart + (p.outputOrder F κ).length) = some node := hFind.trans (congrArg some hNode)
  have hCoeff := S.plan.selectionCoefficient_eq_node hp sel hSel offsets j hFind' slot hSlot
  have hEval := H.selectorNode_form_eval shape hPlan hInstructions hp hP i sel hSel offsets hNode slot
  have hPos : j.val = ((nodes.take i.val).map fun n => (columns n).length).sum + pos := by
    have len (n : SelectionInstructions) : (columns n).length = n.outputCount F κ := by
      exact (List.length_map ..).trans (n.order_lengths F κ).2.2
    simp only [len]
    have hs := (PublicPlan.incoming_offsets hInstructions hp i).2.2
    rw [hNode] at hs
    change node.columnStart = ((nodes.take i.val).map fun n => n.outputCount F κ).sum at hs
    rw [← hs]
    exact (Nat.add_sub_of_le hLo).symm
  have hInside : pos < (columns (nodes.get i)).length := by
    rw [hNode]
    change pos < ((node.outputOrder F κ).map _).length
    rw [List.length_map]
    exact hWidth
  have hRead := selectorBlock_get nodes columns i pos hInside
  rw [hNode] at hRead
  have ht : t.val ≠ 0 := by have := previousLevel_some hp; omega
  change bracketElement F .two κ (S.groups t)
    (quadValue (H.quadData t).z₁ (H.quadData t).z₂
      (fun ij => (S.plan.coefficient (C.rows I S.wirings) S.sharing t j ij : F.Scalar κ (S.groups t)))) =
    (nodes.flatMap columns)[j.val]?.getD 0
  rw [hPos, hRead]
  simp only [PublicPlan.coefficient, ht, ite_false]
  rw [hCoeff, hEval]
  simp only [columns, SelectionInstructions.columnPowers, List.getElem?_map]
  let power := fun x : SelectorOutputSlot F κ node.matchingCap (Fin node.grids) (Fin node.matchings) =>
    selectorPowersOnTape (S.groups t) (H.selectorData old t node) (H.selectorTape old t node)
      x.1 x.2.1 x.2.2.1 x.2.2.2
  change power slot = ((node.outputOrder F κ)[pos]?.map power).getD 0
  exact (congrArg (fun q => (q.map power).getD 0) hSlot).symm

end Obfuscation.FE1.OrderHonestState

end
