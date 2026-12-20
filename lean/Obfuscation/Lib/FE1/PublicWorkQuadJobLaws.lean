module

public import Obfuscation.Lib.FE1.PublicWorkQuadJobs
public import Obfuscation.Lib.FE1.PublicWorkQuadNetwork
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.OfFn

/-!
Checks that the raw quadratic job printer emits the same circuits and
register references as the typed quadratic network, in the same order.
Outside Lean: cslib-frontier's `List.flatMap_ofFn_prod`, Mathlib's
`List.ofFn_fin_append`, and Lean's `Fin.append_left`, `Fin.append_right`,
`List.getElem_ofFn`, and `List.getElem_range`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Network

/-- List the contents of a contiguous register block in finite-index order. -/
theorem registerRun_eq_ofFn (start width : ℕ) :
    registerRun start width = List.ofFn (fun bit : Fin width => start + bit.val) := by
  apply List.ext_getElem (by simp only [registerRun, List.length_map, List.length_range, List.length_ofFn])
  simp [registerRun]

namespace Quadratic.Input

variable {F : def_pairing} {κ u v n m : ℕ} (Q : Input F κ u v n)

/-- Natural-number references for the same typed scalar input words. -/
def rawRegisters : QuadRegisters :=
  (n, List.ofFn (fun r => List.ofFn (fun i => List.ofFn fun b => (Q.rows r i b).val)),
    List.ofFn (fun j => List.ofFn fun b => (Q.first j b).val),
    List.ofFn (fun j => List.ofFn fun b => (Q.second j b).val))

/-- Serialize the public dimensions and natural addresses of the existing quadratic job list. -/
def rawJobInput (p : QuadKeyInput) : QuadJobInput :=
  (p, Q.rawRegisters, Q.easy.map (fun j => j.val.val), Q.omitted.map Fin.val)

private theorem getD_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (i : Fin k) (fallback : α) :
    (List.ofFn f).getD i.val fallback = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem quadRowRegisters_raw (r : Fin 3) (i : Fin 2) :
    quadRowRegisters Q.rawRegisters r.val i.val = List.ofFn (fun b => (Q.rows r i b).val) := by
  simp only [quadRowRegisters, rawRegisters, getD_ofFn]

private theorem ofFn_map_append {α β : Type} {l k : ℕ} (f : α → β) (x : Fin l → α) (y : Fin k → α) :
    List.ofFn (fun i => f (Fin.append x y i)) = List.ofFn (fun i => f (x i)) ++ List.ofFn (fun i => f (y i)) := by
  rw [show (fun i => f (Fin.append x y i)) = Fin.append (fun i => f (x i)) (fun i => f (y i)) from ?_,
    List.ofFn_fin_append]
  funext i
  cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]

theorem quadRowInput_raw (r : Fin 3) :
    quadRowInput Q.rawRegisters r.val = List.ofFn (fun b => (Q.rowInput r b).val) := by
  rw [rowInput, ofFn_map_append]
  exact congrArg₂ List.append (Q.quadRowRegisters_raw r 0) (Q.quadRowRegisters_raw r 1)

theorem quadFirstRegisters_raw (j : Fin u) :
    quadFirstRegisters Q.rawRegisters j.val = List.ofFn (fun b => (Q.first j b).val) := by
  simp only [quadFirstRegisters, rawRegisters, getD_ofFn]

theorem quadSecondRegisters_raw (j : Fin v) :
    quadSecondRegisters Q.rawRegisters j.val = List.ofFn (fun b => (Q.second j b).val) := by
  simp only [quadSecondRegisters, rawRegisters, getD_ofFn]

private theorem range_eq_finRange_val (k : ℕ) : List.range k = (List.finRange k).map Fin.val := by
  apply List.ext_getElem (by simp)
  simp

private theorem ofFn_get_map {α β : Type} (l : List α) (f : α → β) :
    List.ofFn (fun i => f (l.get i)) = l.map f := by
  apply List.ext_getElem (by simp)
  simp

end Quadratic.Input

namespace Quadratic.Input

variable (C : Configuration) (p : QuadKeyInput) (M : ScalarFamily) {n m : ℕ}
  (Q : Input C.pairing (quadKeyIndex C p) p.2.1 p.2.2 n)
  (hKey : Q.key = quadKeyFromWord C p) (hMul : Q.mul = quadKeyMultiply C p M)

include hKey

private theorem rawQuadY1Job_eq (j : Fin p.2.1) :
    rawQuadY1Job C (Q.rawJobInput p) j.val = (Q.y1Jobs j).raw := by
  rw [rawQuadY1Job, y1Jobs, Step.raw, ofFn_map_append]
  simp only [rawJobInput, show (1 : ℕ) = (1 : Fin 3).val from rfl,
    quadRowInput_raw, quadFirstRegisters_raw, quadY1_eq, hKey]

private theorem rawQuadC0Job_eq (j : Fin 3) :
    rawQuadC0Job C (Q.rawJobInput p) j.val = (Q.c0Job j).raw := by
  rw [rawQuadC0Job, c0Job, Step.raw_widen, Step.raw]
  simp only [rawJobInput, show (0 : ℕ) = (0 : Fin 3).val from rfl, quadRowInput_raw, quadC0_eq, hKey]

include hMul in
private theorem rawQuadLeftJob_eq (i : Fin 2) (j : Fin Q.easy.length) :
    rawQuadLeftJob C (Q.rawJobInput p) M i.val (Q.easy.get j).val.val = (Q.y0LeftJob i j).raw := by
  rw [rawQuadLeftJob, y0LeftJob, Step.raw_widen, Step.raw, ofFn_map_append, ofFn_map_append]
  simp only [rawJobInput, show (0 : ℕ) = (0 : Fin 3).val from rfl, show (1 : ℕ) = (1 : Fin 3).val from rfl,
    quadRowInput_raw, quadRowRegisters_raw, quadSecondRegisters_raw, quadY0Left_eq, hKey, hMul]

private theorem rawQuadRightJob_eq (j : Fin p.2.1) (i : Fin 2) :
    rawQuadRightJob C (Q.rawJobInput p) j.val i.val = (Q.y0RightJob j i).raw := by
  rw [rawQuadRightJob, y0RightJob, Step.raw, ofFn_map_append, ofFn_map_append]
  have before : (Q.rawJobInput p).2.1.1 = n := rfl
  rw [before]
  simp only [rawJobInput, show (0 : ℕ) = (0 : Fin 3).val from rfl, show (2 : ℕ) = (2 : Fin 3).val from rfl,
    quadRowInput_raw, quadRowRegisters_raw, quadY0Right_eq, hKey, quadY1Registers, registerRun_eq_ofFn,
    Function.comp_apply, val_batchInputWire, val_batchOutputWire, quadElement]

private theorem rawQuadBaseOneJob_eq (i : Fin 2) (j : Fin Q.omitted.length) :
    rawQuadBaseOneJob C (Q.rawJobInput p) i.val (Q.omitted.get j).val = (Q.baseOneJob i j).raw := by
  rw [rawQuadBaseOneJob, baseOneJob, Step.raw_widen, Step.raw]
  simp only [rawJobInput, show (0 : ℕ) = (0 : Fin 3).val from rfl, quadRowInput_raw, quadLeftBase_eq,
    quadGroup]
  rw [hKey]

private theorem rawQuadY2Job_eq (j : Fin Q.easy.length) :
    rawQuadY2Job C (Q.rawJobInput p) (Q.easy.get j).val.val = (Q.y2Job j).raw := by
  rw [rawQuadY2Job, y2Job, Step.raw_widen, Step.raw, ofFn_map_append]
  simp only [rawJobInput, show (2 : ℕ) = (2 : Fin 3).val from rfl, quadRowInput_raw, quadSecondRegisters_raw,
    quadY2_eq, hKey]

private theorem rawQuadBaseTwoJob_eq (j : Fin Q.omitted.length) :
    rawQuadBaseTwoJob C (Q.rawJobInput p) (Q.omitted.get j).val = (Q.baseTwoJob j).raw := by
  rw [rawQuadBaseTwoJob, baseTwoJob, Step.raw_widen, Step.raw]
  simp only [rawJobInput, show (2 : ℕ) = (2 : Fin 3).val from rfl, quadRowInput_raw, quadSecondBase_eq,
    quadGroup]
  rw [hKey]

theorem rawQuadY1Jobs_eq : rawQuadY1Jobs C (Q.rawJobInput p) = List.ofFn (fun j => (Q.y1Jobs j).raw) := by
  change (List.range p.2.1).map (rawQuadY1Job C (Q.rawJobInput p)) = _
  simp only [range_eq_finRange_val, List.finRange, List.map_ofFn, Function.comp_def,
    rawQuadY1Job_eq C p Q hKey]

theorem rawQuadTwoJobs_eq : rawQuadTwoJobs C (Q.rawJobInput p) = List.ofFn (fun j => (Q.twoJobs j).raw) := by
  rw [rawQuadTwoJobs, twoJobs, ofFn_map_append]
  change (Q.easy.map _).map _ ++ (Q.omitted.map _).map _ = _
  simp only [← ofFn_get_map Q.easy, ← ofFn_get_map Q.omitted, List.map_ofFn, Function.comp_def,
    rawQuadY2Job_eq C p Q hKey, rawQuadBaseTwoJob_eq C p Q hKey]

include hMul in
theorem rawQuadOneJobs_eq : rawQuadOneJobs C (Q.rawJobInput p) M = List.ofFn (fun j => (Q.oneJobs j).raw) := by
  rw [rawQuadOneJobs, oneJobs]
  simp only [ofFn_map_append]
  rw [← List.flatMap_ofFn_prod (fun i j => (Q.y0LeftJob i j).raw),
    ← List.flatMap_ofFn_prod (fun j i => (Q.y0RightJob j i).raw),
    ← List.flatMap_ofFn_prod (fun i j => (Q.baseOneJob i j).raw)]
  change (List.range 3).map (rawQuadC0Job C (Q.rawJobInput p)) ++
    (List.range 2).flatMap (fun i => (Q.easy.map (fun j => j.val.val)).map (rawQuadLeftJob C (Q.rawJobInput p) M i)) ++
    (List.range p.2.1).flatMap (fun j => (List.range 2).map (rawQuadRightJob C (Q.rawJobInput p) j)) ++
    (List.range 2).flatMap (fun i => (Q.omitted.map Fin.val).map (rawQuadBaseOneJob C (Q.rawJobInput p) i)) = _
  simp only [range_eq_finRange_val, List.flatMap_map, List.map_map]
  simp only [← ofFn_get_map Q.easy, ← ofFn_get_map Q.omitted, Function.comp_apply,
    rawQuadLeftJob_eq C p M Q hKey hMul, rawQuadBaseOneJob_eq C p Q hKey]
  simp only [List.finRange, List.map_ofFn, Function.comp_def, rawQuadC0Job_eq C p Q hKey,
    rawQuadRightJob_eq C p Q hKey, List.append_assoc]

include hMul in
theorem rawQuadJobs_eq (N : Network m n) :
    (Q.network N).rawSteps = N.rawSteps ++ rawQuadJobs C (Q.rawJobInput p) M := by
  rw [Q.rawSteps_network, rawQuadJobs, rawQuadY1Jobs_eq C p Q hKey, rawQuadOneJobs_eq C p M Q hKey hMul,
    rawQuadTwoJobs_eq C p Q hKey]
  simp only [List.append_assoc]

end Quadratic.Input

end Obfuscation.FE1.PublicWorkNetwork

end
