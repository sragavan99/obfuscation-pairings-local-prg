module

public import Obfuscation.Lib.FE1.PublicWorkQuadNetwork
import Mathlib.Data.List.OfFn

/-!
Outside Lean: Lean's `Fin.append_left`, `Fin.append_right`, `List.map_ofFn`,
`List.flatMap_map`, and Mathlib's `finProdFinEquiv.symm_apply_apply`.
Checks evaluation of the per-level quadratic network on the six row scalars
and list scalars, in native ciphertext order and at the omitted bases.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.Quadratic.Input

open Cslib.Circuits Network

variable {F : def_pairing} {κ u v n m : ℕ} (Q : Input F κ u v n)

abbrev rowScalar (r : QuadEncTape Q.key.group.Scalar) : Fin 3 → Fin 2 → Q.key.group.Scalar :=
  Fin.cases r.r₀ (Fin.cases r.r₁ fun _ => r.r₂)

structure Reads (regs : def_bits n) (r : QuadEncTape Q.key.group.Scalar)
    (first : Fin u → Q.key.group.Scalar) (second : Fin v → Q.key.group.Scalar) : Prop where
  readRow : ∀ i j, regs ∘ Q.rows i j = scalarWord (Q.rowScalar r i j)
  readFirst : ∀ j, regs ∘ Q.first j = scalarWord (first j)
  readSecond : ∀ j, regs ∘ Q.second j = scalarWord (second j)

private theorem comp_finAppend {a b c : ℕ} (f : def_bits a) (s : Fin b → Fin a) (t : Fin c → Fin a) :
    f ∘ Fin.append s t = bitsAppend (f ∘ s) (f ∘ t) := by
  funext k
  cases k using Fin.addCases with
  | left i => simp only [bitsAppend, Function.comp_apply, Fin.append_left]
  | right i => simp only [bitsAppend, Function.comp_apply, Fin.append_right]

variable {Q} {regs : def_bits n} {r : QuadEncTape Q.key.group.Scalar}
  {z₁ : Fin u → Q.key.group.Scalar} {z₂ : Fin v → Q.key.group.Scalar} (h : Q.Reads regs r z₁ z₂)

include h in
private theorem Reads.rowInput (i : Fin 3) : regs ∘ Q.rowInput i = scalarRowWord (Q.rowScalar r i) := by
  rw [Input.rowInput, comp_finAppend, h.readRow, h.readRow]

variable (N : Network m n) (x : def_bits m)

private theorem eval_y1Intermediate (h : Q.Reads (N.registers x) r z₁ z₂) (j : Fin u) :
    (Q.y1Network N).registers x ∘ y1Out j = (quadEncryptWords Q.key r z₁ Q.omissions (fun k => z₂ k.val)).y₁ j := by
  funext b
  rw [Function.comp_apply, y1Network, registers_batchOutput]
  have hw : N.registers x ∘ (Q.y1Jobs j).wires = bitsAppend (scalarRowWord r.r₁) (scalarWord (z₁ j)) := by
    change N.registers x ∘ Fin.append (Q.rowInput 1) (Q.first j) = _
    rw [comp_finAppend, h.rowInput, h.readFirst]
    rfl
  exact congrFun ((congrArg (evalCircuit (Q.y1Jobs j).circuit) hw).trans
    (Q.key.eval_y1Circuit r z₁ (fun k : EasyPosition Q.omissions => z₂ k.val) j)) b

private theorem eval_widen_y1 {o : ℕ} (S : Step n o) :
    (Network.Step.widen (le_batchWidth n (one (F := F) (κ := κ)) u) S).evaluate ((Q.y1Network N).registers x) =
      S.evaluate (N.registers x) := by
  apply congrArg (evalCircuit S.circuit)
  funext j
  exact N.registers_batchInput u Q.y1Jobs x (S.wires j)

private theorem eval_widen_one {o : ℕ} (S : Step n o) :
    (Network.Step.widen ((le_batchWidth n (one (F := F) (κ := κ)) u).trans (le_batchWidth _ _ _)) S : Step Q.oneWidth o).evaluate
      ((Q.oneNetwork N).registers x) = S.evaluate (N.registers x) := by
  apply congrArg (evalCircuit S.circuit)
  funext j
  change (Q.oneNetwork N).registers x (batchInputWire (batchInputWire (S.wires j))) = N.registers x (S.wires j)
  rw [oneNetwork, registers_batchInput, y1Network, registers_batchInput]

private theorem eval_oneJob (i : Fin Q.oneJobsCount) :
    (Q.network N).registers x ∘ (fun b => batchInputWire (batchOutputWire i b)) =
      (Q.oneJobs i).evaluate ((Q.y1Network N).registers x) := by
  funext b
  simp only [Function.comp_apply, network, registers_batchInput, oneNetwork, registers_batchOutput, Step.evaluate]

private theorem eval_twoJob (i : Fin Q.twoJobsCount) :
    (Q.network N).registers x ∘ batchOutputWire i =
      (Q.twoJobs i).evaluate ((Q.oneNetwork N).registers x) := by
  funext b
  simp only [Function.comp_apply, network, registers_batchOutput, Step.evaluate]

abbrev ciphertext (r : QuadEncTape Q.key.group.Scalar) (z₁ : Fin u → Q.key.group.Scalar)
    (z₂ : Fin v → Q.key.group.Scalar) : PartialQuadWords F κ u v Q.omissions :=
  quadEncryptWords Q.key r z₁ Q.omissions (fun j => z₂ j.val)

variable (hRead : Q.Reads (N.registers x) r z₁ z₂)

include hRead

private theorem eval_c0Out (j : Fin 3) :
    (Q.network N).registers x ∘ Q.c0Out j = (Q.ciphertext r z₁ z₂).c₀ j := by
  rw [eval_oneJob, show Q.oneJobs (Q.c0Index j) = Q.c0Job j by simp only [oneJobs, c0Index, Fin.append_left]]
  rw [c0Job, eval_widen_y1]
  change evalCircuit (Q.key.c0Circuit j) (N.registers x ∘ Q.rowInput 0) = _
  rw [hRead.rowInput]
  exact Q.key.eval_c0Circuit r z₁ (fun k : EasyPosition Q.omissions => z₂ k.val) j

private theorem eval_firstOut (j : Fin u) :
    (Q.network N).registers x ∘ Q.firstOut j = (Q.ciphertext r z₁ z₂).y₁ j := by
  have hstep := eval_y1Intermediate N x hRead j
  funext b
  change (Q.network N).registers x (batchInputWire (batchInputWire (y1Out j b))) = _
  rw [network, registers_batchInput, oneNetwork, registers_batchInput]
  exact congrFun hstep b

private theorem eval_y0LeftOut (hMul : ∀ a b : Q.key.group.Scalar,
    evalCircuit Q.mul (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a * b))
    (i : Fin 2) (j : Fin Q.easy.length) :
    (Q.network N).registers x ∘ Q.y0LeftOut i j = (Q.ciphertext r z₁ z₂).y₀Left i (Q.easy.get j) := by
  rw [eval_oneJob, show Q.oneJobs (Q.y0LeftIndex i j) = Q.y0LeftJob i j by
    simp only [oneJobs, y0LeftIndex, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]]
  rw [y0LeftJob, eval_widen_y1]
  change evalCircuit (Q.key.y0LeftCircuit Q.mul i (Q.easy.get j).val)
    (N.registers x ∘ Fin.append (Q.rowInput 0) (Fin.append (Q.rows 1 i) (Q.second (Q.easy.get j).val))) = _
  rw [comp_finAppend, comp_finAppend, hRead.rowInput, hRead.readRow, hRead.readSecond]
  exact Q.key.eval_y0LeftCircuit r z₁ (fun k : EasyPosition Q.omissions => z₂ k.val) Q.mul hMul i (Q.easy.get j)

private theorem eval_y0RightOut (j : Fin u) (i : Fin 2) :
    (Q.network N).registers x ∘ Q.y0RightOut j i = (Q.ciphertext r z₁ z₂).y₀Right j i := by
  rw [eval_oneJob, show Q.oneJobs (Q.y0RightIndex j i) = Q.y0RightJob j i by
    simp only [oneJobs, y0RightIndex, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]]
  let base := batchInputWire (o := one (F := F) (κ := κ)) (k := u) (n := n)
  have oldWire (b : Fin n) : (Q.y1Network N).registers x (base b) = N.registers x b :=
    N.registers_batchInput u Q.y1Jobs x b
  have oldRow : (Q.y1Network N).registers x ∘ (base ∘ Q.rowInput 0) = scalarRowWord r.r₀ := by
    funext b
    exact (oldWire _).trans (congrFun (hRead.rowInput 0) b)
  have oldScalar : (Q.y1Network N).registers x ∘ (base ∘ Q.rows 2 i) = scalarWord (r.r₂ i) := by
    funext b
    exact (oldWire _).trans (congrFun (hRead.readRow 2 i) b)
  change evalCircuit (Q.key.y0RightCircuit j i)
    ((Q.y1Network N).registers x ∘ Fin.append (base ∘ Q.rowInput 0) (Fin.append (base ∘ Q.rows 2 i) (y1Out j))) = _
  rw [comp_finAppend, comp_finAppend, oldRow, oldScalar, eval_y1Intermediate N x hRead]
  exact Q.key.eval_y0RightCircuit r z₁ (fun k : EasyPosition Q.omissions => z₂ k.val) j i

private theorem eval_y2Out (j : Fin Q.easy.length) :
    (Q.network N).registers x ∘ Q.y2Out j = (Q.ciphertext r z₁ z₂).y₂ (Q.easy.get j) := by
  rw [eval_twoJob, show Q.twoJobs (Fin.castAdd Q.omitted.length j) = Q.y2Job j by simp only [twoJobs, Fin.append_left]]
  rw [y2Job, eval_widen_one]
  change evalCircuit (Q.key.y2Circuit (Q.easy.get j).val)
    (N.registers x ∘ Fin.append (Q.rowInput 2) (Q.second (Q.easy.get j).val)) = _
  rw [comp_finAppend, hRead.rowInput, hRead.readSecond]
  exact Q.key.eval_y2Circuit r z₁ (fun k : EasyPosition Q.omissions => z₂ k.val) (Q.easy.get j)

theorem eval_baseOneOut (i : Fin 2) (j : Fin Q.omitted.length) :
    (Q.network N).registers x ∘ Q.baseOneOut i j = (quadEncodedBase Q.key r (Q.omitted.get j)).2 i := by
  rw [eval_oneJob, show Q.oneJobs (Q.baseOneIndex i j) = Q.baseOneJob i j by
    simp only [oneJobs, baseOneIndex, Fin.append_right, Equiv.symm_apply_apply]]
  rw [baseOneJob, eval_widen_y1]
  change evalCircuit (quadWordRowCircuit Q.key.group .one (fun a => Q.key.a₀w₀ a (.inl (i, Q.omitted.get j))))
    (N.registers x ∘ Q.rowInput 0) = _
  rw [hRead.rowInput]
  exact eval_quadWordRowCircuit Q.key.group .one _ r.r₀

theorem eval_baseTwoOut (j : Fin Q.omitted.length) :
    (Q.network N).registers x ∘ Q.baseTwoOut j = (quadEncodedBase Q.key r (Q.omitted.get j)).1 := by
  rw [eval_twoJob, show Q.twoJobs (Fin.natAdd Q.easy.length j) = Q.baseTwoJob j by simp only [twoJobs, Fin.append_right]]
  rw [baseTwoJob, eval_widen_one]
  change evalCircuit (quadWordRowCircuit Q.key.group .two (fun a => Q.key.a₂ a (Q.omitted.get j)))
    (N.registers x ∘ Q.rowInput 2) = _
  rw [hRead.rowInput]
  exact eval_quadWordRowCircuit Q.key.group .two _ r.r₂

omit hRead in
private theorem finRange_flatMap_get {α β : Type} (xs : List α) (f : α → List β) :
    (List.finRange xs.length).flatMap (f ∘ xs.get) = xs.flatMap f := by
  have same : (List.finRange xs.length).map xs.get = xs := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  calc
    _ = ((List.finRange xs.length).map xs.get).flatMap f := (List.flatMap_map ..).symm
    _ = _ := by rw [same]

/-- The retained outputs evaluate in the exact order of `PartialQuadWords.word`. -/
theorem eval_wordWires (hMul : ∀ a b : Q.key.group.Scalar,
    evalCircuit Q.mul (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a * b)) :
    Q.wordWires.map ((Q.network N).registers x) = (Q.ciphertext r z₁ z₂).word := by
  unfold wordWires PartialQuadWords.word
  simp only [List.map_append, List.map_flatMap, List.map_ofFn, Function.comp_apply]
  simp_rw [eval_c0Out N x hRead, eval_firstOut N x hRead,
    eval_y0LeftOut N x hRead hMul, eval_y0RightOut N x hRead, eval_y2Out N x hRead]
  simp only [Function.comp_def]
  simp_rw [show ∀ i : Fin 2,
    (List.finRange Q.easy.length).flatMap (fun j => List.ofFn ((Q.ciphertext r z₁ z₂).y₀Left i (Q.easy.get j))) =
      Q.easy.flatMap (fun j => List.ofFn ((Q.ciphertext r z₁ z₂).y₀Left i j)) from fun i =>
        finRange_flatMap_get Q.easy (fun j => List.ofFn ((Q.ciphertext r z₁ z₂).y₀Left i j))]
  rw [show (List.finRange Q.easy.length).flatMap (fun j => List.ofFn ((Q.ciphertext r z₁ z₂).y₂ (Q.easy.get j))) =
      Q.easy.flatMap (fun j => List.ofFn ((Q.ciphertext r z₁ z₂).y₂ j)) from
        finRange_flatMap_get Q.easy (fun j => List.ofFn ((Q.ciphertext r z₁ z₂).y₂ j))]

end Obfuscation.FE1.PublicWorkNetwork.Quadratic.Input

end
