module

public import Obfuscation.Lib.FE1.TerminalCompleteWidths
public import Obfuscation.Lib.FE1.TerminalReadoutWord
public import Obfuscation.Lib.FE1.TerminalMachineCircuits
import Obfuscation.Lib.FE1.PublicWorkInstructionReadback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
Checks the live terminal readout from a fixed-width input of padded
instructions, wirings, root matrix and complete level words. The first
input bit is the success bit.
Outside Lean: cslib-frontier's polynomial-time list maps, slicing, option
elimination and unary arithmetic; Lean's equations for list padding,
lookups and append.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime WordParser

/-- The dimensions give the instruction width, share count and wiring width,
then the matrix width, level word capacity and root column count. -/
abbrev TerminalReadoutAdvice := Shape × List Bool × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

abbrev terminalReadoutAdviceEncoding : TerminalReadoutAdvice ↪ List Bool :=
  encProd shapeEncoding (encProd encBits (encProd shapeEncoding shapeEncoding))

abbrev TerminalReadoutPackedInput := TerminalReadoutAdvice × List Bool
abbrev terminalReadoutPackedEncoding : TerminalReadoutPackedInput ↪ List Bool :=
  encProd terminalReadoutAdviceEncoding encBits

def terminalReadoutWiringStart (a : TerminalReadoutAdvice) : ℕ := 1 + a.2.2.1.1

def terminalReadoutMatrixStart (a : TerminalReadoutAdvice) : ℕ :=
  terminalReadoutWiringStart a + a.2.2.1.2.1 * a.2.2.1.2.2

def terminalReadoutLevelStart (a : TerminalReadoutAdvice) : ℕ :=
  terminalReadoutMatrixStart a + a.2.2.2.1

def terminalReadoutParsedInput (C : Configuration) (p : TerminalReadoutPackedInput)
    (ins : RawInstructions) : TerminalReadoutInput :=
  let a := p.1
  let wiring := (List.range a.2.2.1.2.1).map fun i =>
    terminalSlice p.2 (terminalReadoutWiringStart a + i * a.2.2.1.2.2) a.2.2.1.2.2
  let matrix := terminalSlice p.2 (terminalReadoutMatrixStart a) a.2.2.2.1
  let levels := (List.finRange C.levels).map fun i =>
    terminalSlice p.2 (terminalReadoutLevelStart a + i.val * a.2.2.2.2.1)
      (terminalRawCompleteWidth C (a.1, ins) a.2.2.2.2.2 i.val)
  ((a.1, ins), a.2.1, wiring, matrix, levels)

def terminalPackedReadout (C : Configuration) (p : TerminalReadoutPackedInput) : List Bool :=
  if p.2.headD false then
    let ins := readRawInstructions (terminalSlice p.2 1 p.1.2.2.1.1)
    ins.elim [] fun parsed => terminalRawView C (terminalReadoutParsedInput C p parsed.1)
  else []

private theorem wiringStart_polyTime :
    ComputableInPolyTime terminalReadoutWiringStart terminalReadoutAdviceEncoding encUnary :=
  unary_add' (const 1) (id' (encIn := terminalReadoutAdviceEncoding)).snd'.snd'.fst'.fst'

private theorem matrixStart_polyTime :
    ComputableInPolyTime terminalReadoutMatrixStart terminalReadoutAdviceEncoding encUnary :=
  let a := (id' (encIn := terminalReadoutAdviceEncoding)).snd'.snd'.fst'
  unary_add' wiringStart_polyTime (unary_mul' a.snd'.fst' a.snd'.snd')

private theorem levelStart_polyTime :
    ComputableInPolyTime terminalReadoutLevelStart terminalReadoutAdviceEncoding encUnary :=
  unary_add' matrixStart_polyTime (id' (encIn := terminalReadoutAdviceEncoding)).snd'.snd'.snd'.fst'

private theorem parsedInput_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p : TerminalReadoutPackedInput × RawInstructions => terminalReadoutParsedInput C p.1 p.2)
      (encProd terminalReadoutPackedEncoding rawInstructionsEncoding) terminalReadoutEncoding := by
  let head := fst terminalReadoutPackedEncoding rawInstructionsEncoding
  let instructions := snd terminalReadoutPackedEncoding rawInstructionsEncoding
  let a := head.fst'
  let bits := head.snd'
  let source := fst (encProd terminalReadoutPackedEncoding rawInstructionsEncoding) encUnary
  let i := snd (encProd terminalReadoutPackedEncoding rawInstructionsEncoding) encUnary
  let shared := a.snd'.snd'.fst'
  let layout := a.snd'.fst'
  let tail := a.snd'.snd'.snd'
  let plan := a.fst'.prod instructions
  have wiring := mapWithInput
    (f := fun p j => terminalSlice p.1.2
      (terminalReadoutWiringStart p.1.1 + j * p.1.1.2.2.1.2.2) p.1.1.2.2.1.2.2)
    (range.comp shared.snd'.fst')
    (terminalSlice_polyTime (bits.comp source)
      (unary_add' (wiringStart_polyTime.comp (a.comp source))
        (unary_mul' i (shared.snd'.snd'.comp source))) (shared.snd'.snd'.comp source))
  have matrix := terminalSlice_polyTime bits (matrixStart_polyTime.comp a) tail.fst'
  have levels := mapConst (List.finRange C.levels) (fun t _ =>
    terminalSlice_polyTime bits
      (unary_add' (levelStart_polyTime.comp a) (unary_mul' (const t.val) tail.snd'.fst'))
      ((terminalRawCompleteWidth_polyTime C valid t.val).comp (plan.prod tail.snd'.snd')))
  exact plan.prod (layout.prod (wiring.prod (matrix.prod levels)))

theorem terminalPackedReadout_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (terminalPackedReadout C) terminalReadoutPackedEncoding encBits := by
  let a := fst terminalReadoutAdviceEncoding encBits
  let bits := snd terminalReadoutAdviceEncoding encBits
  have success := bitsGetDWithInput bits (const 0) false
  have raw := computable_readRawInstructions.comp
    (terminalSlice_polyTime bits (const 1) a.snd'.snd'.fst'.fst')
  have source := fst terminalReadoutPackedEncoding (encProd rawInstructionsEncoding encBits)
  have ins := (snd terminalReadoutPackedEncoding (encProd rawInstructionsEncoding encBits)).fst'
  have read : ComputableInPolyTime (fun q : TerminalReadoutPackedInput × (RawInstructions × List Bool) =>
      terminalRawView C (terminalReadoutParsedInput C q.1 q.2.1))
      (encProd terminalReadoutPackedEncoding (encProd rawInstructionsEncoding encBits)) encBits :=
    (terminalRawView_polyTime C valid).comp ((parsedInput_polyTime C valid).comp (source.prod ins))
  have parse := optionElimWithInput (encA := terminalReadoutPackedEncoding)
    (encB := encProd rawInstructionsEncoding encBits) (encC := encBits)
    (body := fun p parsed => terminalRawView C (terminalReadoutParsedInput C p parsed.1))
    raw (const ([] : List Bool)) read
  have h := success.ite parse (const [])
  refine h.of_enc_eq (fun p => ?_)
  have head : p.2.getD 0 false = p.2.headD false := by cases p.2 <;> rfl
  simp only [terminalPackedReadout, head, Function.comp_apply]

private theorem slice_after_append (left right : List Bool) (start width : ℕ) :
    terminalSlice (left ++ right) (left.length + start) width = terminalSlice right start width := by
  unfold terminalSlice
  rw [← List.drop_drop, List.drop_left]

private theorem slice_of_prefix (left right : List Bool) (start width : ℕ) (fits : start + width ≤ left.length) :
    terminalSlice (left ++ right) start width = terminalSlice left start width := by
  have hStart : start ≤ left.length := by omega
  unfold terminalSlice
  rw [List.drop_append_of_le_length hStart]
  exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

private theorem length_flatten_fixed (blocks : List (List Bool)) (width : ℕ)
    (fits : ∀ b ∈ blocks, b.length = width) : blocks.flatten.length = blocks.length * width := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons, List.length_append, fits b List.mem_cons_self,
      ih (fun a ha => fits a (List.mem_cons_of_mem _ ha)), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem slice_flatten_fixed (blocks : List (List Bool)) (width : ℕ)
    (fits : ∀ b ∈ blocks, b.length = width) (i : Fin blocks.length) :
    terminalSlice blocks.flatten (i.val * width) width = blocks.get i := by
  induction blocks with
  | nil => exact i.elim0
  | cons b bs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [List.flatten_cons, Fin.val_zero, Nat.zero_mul, List.get_cons_zero]
      exact List.take_left' (fits b List.mem_cons_self)
    · change terminalSlice (b ++ bs.flatten) ((j.val + 1) * width) width = bs.get j
      have hStart : (j.val + 1) * width = b.length + j.val * width := by
        rw [fits b List.mem_cons_self, Nat.succ_mul, Nat.add_comm]
      rw [hStart, slice_after_append]
      exact ih (fun a ha => fits a (List.mem_cons_of_mem _ ha)) j

/-- Readout advice for the fixed widths supplied by the circuit composition. -/
def terminalReadoutAdviceFor {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)
    (insWidth levelWidth : ℕ) : TerminalReadoutAdvice :=
  ((I.security, I.messageWidth, I.functionCap), Cslib.Encoding.delimit (keyLayoutWord o S.layout),
    (insWidth, C.shares I, C.wiringWidth I),
    (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (ExpGarbling.wB (C.scalarTapeWidth I)),
      levelWidth, C.rootColumns I))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- On success, trim each complete level word to its live shape before emitting it. -/
theorem terminalPackedReadout_eq {C : Configuration} {I : Instance} {o : ℕ}
    (S : SetupPlan C I o) (correct : S.plan.InstructionsCorrect) (matrix : MatrixBWord C I)
    (words : S.plan.CompleteLevelWords) (padInstructions : List Bool) (width : ℕ) (levels : Fin C.levels → List Bool)
    (hWidths : ∀ t, (levels t).length = width)
    (hWords : ∀ t, (levels t).take (List.ofFn (words t)).length = List.ofFn (words t)) (ok : Bool) :
    terminalPackedReadout C
      (terminalReadoutAdviceFor S (S.plan.instructions.word.length + padInstructions.length) width,
        ok :: ((S.plan.instructions.word ++ padInstructions) ++
          ((List.ofFn (List.ofFn ∘ S.wirings)).flatten ++ (List.ofFn matrix ++ (List.ofFn levels).flatten)))) =
      if ok then S.orderViewWord matrix words else [] := by
  cases ok
  · rfl
  let ins := S.plan.instructions.word ++ padInstructions
  let wire := List.ofFn (List.ofFn ∘ S.wirings)
  let matrixWord := List.ofFn matrix
  let a := terminalReadoutAdviceFor S (S.plan.instructions.word.length + padInstructions.length) width
  let tail := (List.ofFn levels).flatten
  let body := ins ++ (wire.flatten ++ (matrixWord ++ tail))
  let packed := true :: body
  have insSize : a.2.2.1.1 = ins.length := (List.length_append ..).symm
  have wireSize : wire.flatten.length = C.shares I * C.wiringWidth I := by
    rw [length_flatten_fixed wire (C.wiringWidth I)]
    · exact congrArg (· * C.wiringWidth I) List.length_ofFn
    · simp only [wire, List.mem_ofFn, Function.comp_def]
      rintro b ⟨i, rfl⟩
      exact List.length_ofFn
  have matrixSize : matrixWord.length = a.2.2.2.1 := List.length_ofFn
  have hParse : readRawInstructions (terminalSlice packed 1 a.2.2.1.1) =
      some (S.plan.instructions.raw, padInstructions) := by
    rw [insSize]
    change readRawInstructions (List.take ins.length body) = _
    rw [show (List.take ins.length body) = ins from List.take_left]
    exact readRawInstructions_word _ _
  have hWire : (List.range a.2.2.1.2.1).map (fun i =>
      terminalSlice packed (terminalReadoutWiringStart a + i * a.2.2.1.2.2) a.2.2.1.2.2) = wire := by
    change (List.range (C.shares I)).map _ = wire
    apply List.ext_getElem (by simp [wire])
    intro i hi hw
    simp only [List.getElem_map, List.getElem_range]
    have bound : i < C.shares I := by simpa only [wire, List.length_ofFn] using hw
    have slice : i * C.wiringWidth I + C.wiringWidth I ≤ wire.flatten.length := by
      rw [wireSize, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt bound)
    unfold terminalReadoutWiringStart
    rw [insSize, show 1 + ins.length + i * a.2.2.1.2.2 = 1 + (ins.length + i * a.2.2.1.2.2) by omega]
    change terminalSlice ([true] ++ body) ([true].length + (ins.length + i * C.wiringWidth I))
      (C.wiringWidth I) = _
    rw [slice_after_append, show body = ins ++ (wire.flatten ++ (matrixWord ++ tail)) from rfl,
      slice_after_append, slice_of_prefix _ _ _ _ slice]
    refine slice_flatten_fixed wire _ ?_ ⟨i, hw⟩
    simp only [wire, List.mem_ofFn, Function.comp_def]
    rintro b ⟨j, rfl⟩
    exact List.length_ofFn
  have hMatrix : terminalSlice packed (terminalReadoutMatrixStart a) a.2.2.2.1 = matrixWord := by
    have start : terminalReadoutMatrixStart a = (true :: (ins ++ wire.flatten)).length := by
      unfold terminalReadoutMatrixStart terminalReadoutWiringStart
      rw [insSize]
      change 1 + ins.length + C.shares I * C.wiringWidth I = _
      simp only [List.length_cons, List.length_append, wireSize]
      omega
    rw [start, ← matrixSize]
    have packedEq : packed = (true :: (ins ++ wire.flatten)) ++ (matrixWord ++ tail) := by
      simp only [packed, body, List.cons_append, List.append_assoc]
    rw [packedEq]
    rw [show (true :: (ins ++ wire.flatten)).length = (true :: (ins ++ wire.flatten)).length + 0 by omega,
      slice_after_append]
    exact List.take_left
  have hLevels : (List.finRange C.levels).map (fun (i : Fin C.levels) =>
      terminalSlice packed (terminalReadoutLevelStart a + i.val * a.2.2.2.2.1)
        (terminalRawCompleteWidth C (a.1, S.plan.instructions.raw) a.2.2.2.2.2 i.val)) =
      List.ofFn fun t => List.ofFn (words t) := by
    rw [List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    have start : terminalReadoutLevelStart a = (true :: (ins ++ (wire.flatten ++ matrixWord))).length := by
      unfold terminalReadoutLevelStart terminalReadoutMatrixStart terminalReadoutWiringStart
      rw [insSize, ← matrixSize]
      change 1 + ins.length + C.shares I * C.wiringWidth I + matrixWord.length = _
      simp only [List.length_cons, List.length_append, wireSize]
      omega
    have field : terminalRawCompleteWidth C (a.1, S.plan.instructions.raw) a.2.2.2.2.2 i.val =
        (List.ofFn (words i)).length := by
      rw [List.length_ofFn]
      exact terminalRawCompleteWidth_eq correct i
    rw [start, field]
    have packedEq : packed = (true :: (ins ++ (wire.flatten ++ matrixWord))) ++ tail := by
      simp only [packed, body, List.cons_append, List.append_assoc]
    rw [packedEq, slice_after_append]
    have hCap : (List.ofFn (words i)).length ≤ width :=
      (congrArg List.length (hWords i)).symm.le.trans ((List.length_take_le' _ _).trans_eq (hWidths i))
    let block := (List.ofFn levels)
    have idx : i.val < block.length := by simpa only [block, List.length_ofFn] using i.isLt
    have eq := slice_flatten_fixed block width (fun b hb => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact hWidths j) ⟨i.val, idx⟩
    have hBlock : block.get ⟨i.val, idx⟩ = levels i := by
      simp only [block, List.get_eq_getElem, List.getElem_ofFn]
    rw [hBlock] at eq
    unfold terminalSlice at eq ⊢
    calc
      _ = ((levels i).take (List.ofFn (words i)).length) := by
        rw [← eq, List.take_take, Nat.min_eq_left hCap]
        rfl
      _ = _ := hWords i
  change terminalPackedReadout C (a, packed) = S.orderViewWord matrix words
  unfold terminalPackedReadout
  simp only [show packed.headD false = true from rfl, ite_true, hParse, Option.elim_some]
  unfold terminalReadoutParsedInput
  dsimp only
  rw [hWire, hMatrix, hLevels]
  exact terminalRawView_eq S correct matrix words

end Obfuscation.FE1.PublicWorkNetwork

end
