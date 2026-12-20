module

public import Obfuscation.Lib.FE1.SelectorNetworkWeights
public import Obfuscation.Lib.FE1.PublicWorkStepPrinter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
Checks the uniform printer for each mask and repaired weight batch. The
input identifiers are consecutive in the selector tape before remapping.
Outside Lean: Mathlib's `finProdFinEquiv`, Lean's `Fin.addCases_left` and
`Fin.addCases_right`, and cslib-frontier's `computableInPolyTime_ofFn_unary`
and unary and binary natural composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network Turing.MultiTapeTM ComputableInPolyTime

theorem columnBit_val {w : ℕ} (i : Fin (columnWidth w)) :
    (columnBit i).1.val * w + (columnBit i).2.val = i.val := by
  cases i using Fin.addCases with
  | left i => simp [columnBit]
  | right i => simp only [columnBit, Fin.addCases_right, Fin.val_one, one_mul, Fin.val_natAdd]

theorem matrixBit_flat {w : ℕ} (i : Fin (matrixWidth w)) :
    ((matrixBit i).1.val * 2 + (matrixBit i).2.1.val) * w + (matrixBit i).2.2.val = i.val := by
  cases i using Fin.addCases with
  | left i =>
    simpa [matrixBit] using columnBit_val i
  | right i =>
    have h := columnBit_val i
    simp only [matrixBit, Fin.addCases_right, Fin.val_one, one_mul, Fin.val_natAdd]
    rw [Nat.add_mul, Nat.add_assoc, h]
    omega

theorem finProdFinEquiv_val {u v : ℕ} (p : Fin u × Fin v) :
    (finProdFinEquiv p : Fin (u * v)).val = p.1.val * v + p.2.val := by
  change p.2.val + v * p.1.val = _
  ac_rfl

private theorem maskStep_wire_val {ell n w : ℕ} (S : SelectionInstructions)
    (A : WeightCircuits w ell) (tape : ℕ → Fin n) (i : Fin (maskCount S)) (b : Fin ell) :
    ((maskStep S A tape i).wires b).val =
      (tape (S.tapeStart + 2 * S.digitWidth * S.triples + i.val * ell + b.val)).val := by
  let idx := maskIndex S i
  have hi : maskOrdinal S idx.1 idx.2 = i := by
    change Fin ((S.grids * S.matchings) * 3) at i
    change finProdFinEquiv (finProdFinEquiv
      (finProdFinEquiv.symm ((finProdFinEquiv.symm i).1 : Fin (S.grids * S.matchings))),
      (finProdFinEquiv.symm i).2) = i
    rw [Equiv.apply_symm_apply, ← Prod.eta (finProdFinEquiv.symm i), Equiv.apply_symm_apply]
  have ho := congrArg Fin.val hi
  simp only [maskOrdinal, finProdFinEquiv_val] at ho
  simp only [maskStep, SelectionInstructions.maskStart, ← ho]
  rfl

private theorem matrixStep_wire_val {F : def_pairing} {κ ell n w : ℕ} (S : SelectionInstructions)
    (A : WeightCircuits w ell) (tape : ℕ → Fin n) (i : Fin (matrixCount F κ S))
    (b : Fin (matrixWidth ell)) :
    ((matrixStep S A tape i).wires b).val =
      (tape (S.tapeStart + 2 * S.digitWidth * S.triples + 3 * ell * S.triples +
        i.val * matrixWidth ell + b.val)).val := by
  let idx := matrixIndex S i
  have hi : matrixOrdinal S idx = i := by
    unfold idx matrixIndex matrixOrdinal
    rw [Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply finProdFinEquiv i)
  have ho := congrArg Fin.val hi
  simp only [matrixOrdinal, finProdFinEquiv_val] at ho
  simp only [matrixStep, SelectionInstructions.matrixStart, ← ho]
  rw [← matrixBit_flat b]
  apply congrArg (fun x => (tape x).val)
  change (S.tapeStart + 2 * S.digitWidth * S.triples + 3 * ell * S.triples +
    ((((idx.1.1.val * S.grids + idx.1.2.val) * S.digitBase + idx.2.val) * 2 +
      (matrixBit b).1.val) * 2 + (matrixBit b).2.1.val) * ell + (matrixBit b).2.2.val) = _
  simp only [matrixWidth]
  ring

private theorem columnStep_wire_val {F : def_pairing} {κ ell n w : ℕ} (S : SelectionInstructions)
    (A : WeightCircuits w ell) (tape : ℕ → Fin n) (i : Fin (columnCount F κ S))
    (b : Fin (columnWidth ell)) :
    ((columnStep S A tape i).wires b).val =
      (tape (S.tapeStart + 2 * S.digitWidth * S.triples + 3 * ell * S.triples +
        ell * SelectorPayloadLength F κ * S.digitBase * (4 * S.grids) +
        i.val * columnWidth ell + b.val)).val := by
  let idx := columnIndex S i
  have hi : columnOrdinal S idx = i := by
    unfold idx columnIndex columnOrdinal
    rw [Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply finProdFinEquiv i)
  have ho := congrArg Fin.val hi
  simp only [columnOrdinal, finProdFinEquiv_val] at ho
  simp only [columnStep, SelectionInstructions.columnStartAt, ← ho, ← columnBit_val b]
  apply congrArg (fun x => (tape x).val)
  simp only [columnWidth]
  ring

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing}
  {κ ell n w : α → ℕ} {S : α → SelectionInstructions}
  {A : (a : α) → WeightCircuits (w a) (ell a)}
  {tape : (a : α) → ℕ → Fin (n a)}

/-- Tabulate raw register references using consecutive tape addresses. -/
theorem computable_tapeBlock {o start : α → ℕ}
    (ht : ComputableInPolyTime (fun p : α × ℕ => (tape p.1 p.2).val)
      (encProd enc encNat) encNat)
    (ho : ComputableInPolyTime o enc encUnary)
    (hs : ComputableInPolyTime start enc encNat) :
    ComputableInPolyTime (fun a => List.ofFn fun i : Fin (o a) => (tape a (start a + i.val)).val)
      enc (encList encNat) := by
  apply Circuit.computableInPolyTime_ofFn_unary ho
  let input := Circuit.encWithFinUnary enc o
  have base := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  exact ht.comp (base.prod (binary_add' (hs.comp base) idx))

theorem computable_maskSteps
    (ht : ComputableInPolyTime (fun p : α × ℕ => (tape p.1 p.2).val)
      (encProd enc encNat) encNat)
    (hc : ComputableInPolyTime (fun a => (A a).drawOld.code) enc Boolean.encCode)
    (he : ComputableInPolyTime ell enc encUnary)
    (hg : ComputableInPolyTime (fun a => (S a).triples) enc encUnary)
    (hd : ComputableInPolyTime (fun a => (S a).digitWidth) enc encNat)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart) enc encNat) :
    ComputableInPolyTime (fun a => List.ofFn fun i => (maskStep (S a) (A a) (tape a) i).raw)
      enc (encList rawStepEncoding) := by
  apply Circuit.computableInPolyTime_ofFn_unary (unary_mul' hg (const 3))
  let input := Circuit.encWithFinUnary enc (fun a => maskCount (S a))
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  have hBase := binary_add' (hs.comp arg)
    (binary_mul' (binary_mul' (const 2) (hd.comp arg)) (unary_to_binary.comp (hg.comp arg)))
  have hWidth := he.comp arg
  have hStart := binary_add' hBase (binary_mul' idx (unary_to_binary.comp hWidth))
  have hTape := ht.comp (arg.comp (fst input encNat) |>.prod (snd input encNat))
  have hW := computable_tapeBlock (tape := fun p => tape p.1) hTape hWidth hStart
  exact (hW.prod (hc.comp arg)).of_enc_eq fun p => by
    apply congrArg rawStepEncoding
    exact Prod.ext (congrArg List.ofFn (funext fun b => maskStep_wire_val (S p.1) (A p.1) (tape p.1) p.2 b)) rfl

private theorem computable_weightSteps {o m count start : α → ℕ}
    {Q : (a : α) → Fin (count a) → Step (n a) (o a)}
    {C : (a : α) → def_circuit (m a) (o a)}
    (ht : ComputableInPolyTime (fun p : α × ℕ => (tape p.1 p.2).val) (encProd enc encNat) encNat)
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime count enc encUnary)
    (hs : ComputableInPolyTime start enc encNat)
    (hc : ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode)
    (heq : ∀ a i, (Q a i).raw =
      (List.ofFn (fun b : Fin (m a) => (tape a (start a + i.val * m a + b.val)).val), (C a).code)) :
    ComputableInPolyTime (fun a => List.ofFn fun i => (Q a i).raw) enc (encList rawStepEncoding) := by
  apply Circuit.computableInPolyTime_ofFn_unary hk
  let input := Circuit.encWithFinUnary enc count
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  have hWidth := hm.comp arg
  have hStart := binary_add' (hs.comp arg) (binary_mul' idx (unary_to_binary.comp hWidth))
  have hTape := ht.comp (arg.comp (fst input encNat) |>.prod (snd input encNat))
  have hW := computable_tapeBlock (tape := fun p => tape p.1) hTape hWidth hStart
  exact (hW.prod (hc.comp arg)).of_enc_eq fun p => congrArg rawStepEncoding (heq p.1 p.2)

theorem computable_matrixSteps
    (ht : ComputableInPolyTime (fun p : α × ℕ => (tape p.1 p.2).val) (encProd enc encNat) encNat)
    (hc : ComputableInPolyTime (fun a => (A a).drawNext.code) enc Boolean.encCode)
    (hr : ComputableInPolyTime (fun a => (A a).repairMatrix.code) enc Boolean.encCode)
    (he : ComputableInPolyTime ell enc encUnary)
    (hk : ComputableInPolyTime (fun a => matrixCount F (κ a) (S a)) enc encUnary)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart + 2 * (S a).digitWidth * (S a).triples +
      3 * ell a * (S a).triples) enc encNat) :
    ComputableInPolyTime (fun a => List.ofFn fun i =>
      (matrixStep (F := F) (κ := κ a) (S a) (A a) (tape a) i).raw) enc (encList rawStepEncoding) := by
  let hPair := unary_add' he he
  let hWidth := unary_add' hPair hPair
  have hDraw := computable_circuitParallel he he hc hc
  have hDraws := computable_circuitParallel hPair hPair hDraw hDraw
  have hCode := Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hWidth) hr hDraws
  apply computable_weightSteps ht hWidth hk hs hCode
  intro a i
  exact Prod.ext (congrArg List.ofFn (funext fun b => matrixStep_wire_val (S a) (A a) (tape a) i b)) rfl

theorem computable_columnSteps
    (ht : ComputableInPolyTime (fun p : α × ℕ => (tape p.1 p.2).val) (encProd enc encNat) encNat)
    (hc : ComputableInPolyTime (fun a => (A a).drawNext.code) enc Boolean.encCode)
    (hr : ComputableInPolyTime (fun a => (A a).repairColumn.code) enc Boolean.encCode)
    (he : ComputableInPolyTime ell enc encUnary)
    (hk : ComputableInPolyTime (fun a => columnCount F (κ a) (S a)) enc encUnary)
    (hs : ComputableInPolyTime (fun a => (S a).tapeStart + 2 * (S a).digitWidth * (S a).triples +
      3 * ell a * (S a).triples + ell a * SelectorPayloadLength F (κ a) * (S a).digitBase *
        (4 * (S a).grids)) enc encNat) :
    ComputableInPolyTime (fun a => List.ofFn fun i =>
      (columnStep (F := F) (κ := κ a) (S a) (A a) (tape a) i).raw) enc (encList rawStepEncoding) := by
  let hWidth := unary_add' he he
  have hDraw := computable_circuitParallel he he hc hc
  have hCode := Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hWidth) hr hDraw
  apply computable_weightSteps ht hWidth hk hs hCode
  intro a i
  exact Prod.ext (congrArg List.ofFn (funext fun b => columnStep_wire_val (S a) (A a) (tape a) i b)) rfl

end Obfuscation.FE1.SelectorNetwork

end
