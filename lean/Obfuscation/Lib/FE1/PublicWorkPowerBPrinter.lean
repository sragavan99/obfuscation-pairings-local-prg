module

public import Obfuscation.Lib.FE1.PublicWorkLevelGroup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Checks uniform printing of the matrix B jobs from the serialized root key
and agreement of their raw tape and output addresses with the typed batch.
Outside Lean: cslib-frontier's `Circuit.computableInPolyTime_code_comp`,
`ComputableInPolyTime.mapWith` and `range`, and Lean's `List.getElem_range`
and `List.getElem_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler ExpGarbling Turing.MultiTapeTM ComputableInPolyTime

/-- The local reduction and generator circuits compose uniformly. -/
theorem computable_powerBCircuit (C : Configuration) (valid : C.Valid) (R : ScalarFamily)
    (hR : ComputableInPolyTime (fun a => (R a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (fun p : PrinterInput =>
      (powerBCircuit R (groupFromLevelWord C p) (C.scalarTapeWidth (instanceOfShape p.1))).code)
      printerEncoding Boolean.encCode := by
  have shape := fst shapeEncoding encBits
  have index := (computable_groupIndex C).comp shape
  have draw := (computable_drawBits C).comp shape
  have specialized := EncodedGroup.computable_specializedCodes valid.2.1 .two index
    (computable_groupFromLevelWord_description C valid)
  exact Circuit.computableInPolyTime_code_comp (unary_to_binary.comp draw) specialized.2.2
    (computable_levelReduction C valid R hR)

def rawPowerBJob (message draw : ℕ) (code : RawCode) (entry : ℕ) : RawStep :=
  ((List.range draw).map fun bit => message + entry * draw + bit, code)

private theorem computable_rawPowerBJob :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × RawCode) × ℕ =>
      rawPowerBJob p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) Boolean.encCode) encUnary) rawStepEncoding := by
  let plan := encProd (encProd encUnary encUnary) Boolean.encCode
  have params := fst plan encUnary
  have draw := params.fst'.snd'
  have offset := unary_add' params.fst'.fst' (unary_mul' (snd plan encUnary) draw)
  have wires := mapWith (unary_to_binary.comp (unary_add' (fst encUnary encUnary) (snd encUnary encUnary)))
    offset (range.comp draw)
  exact wires.prod params.snd'

/-- Emit all B jobs in row-major order. -/
def rawPowerBSteps (C : Configuration) (R : ScalarFamily) (p : PrinterInput) : List RawStep :=
  let draw := C.scalarTapeWidth (instanceOfShape p.1)
  let code := (powerBCircuit R (groupFromLevelWord C p) draw).code
  (List.range (2 * wB draw)).map (rawPowerBJob p.1.2.1 draw code)

theorem computable_powerBEntryCount (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => 2 * wB (C.scalarTapeWidth (instanceOfShape p))) shapeEncoding encUnary :=
  unary_mul' (const 2) (unary_mul' (const (6 * 32))
    (unary_add' (unary_mul' (const 2) (computable_drawBits C)) (const 1)))

/-- Number of output registers occupied by the serialized matrix B. -/
abbrev rawPowerBWidth (C : Configuration) (p : Shape) : ℕ :=
  let I := instanceOfShape p
  groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))

theorem computable_rawPowerBWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawPowerBWidth C) shapeEncoding encUnary :=
  unary_mul' (computable_powerBEntryCount C)
    (((computable_pairingWidths valid.2.1).2.2 .two).comp (computable_groupIndex C))

theorem computable_rawPowerBSteps (C : Configuration) (valid : C.Valid) (R : ScalarFamily)
    (hR : ComputableInPolyTime (fun a => (R a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (rawPowerBSteps C R) printerEncoding (encList rawStepEncoding) := by
  have shape := fst shapeEncoding encBits
  have draw := (computable_drawBits C).comp shape
  have count := (computable_powerBEntryCount C).comp shape
  have jobs := mapWith (encIn := printerEncoding) (encB := rawStepEncoding) computable_rawPowerBJob
    ((shape.snd'.fst'.prod draw).prod (computable_powerBCircuit C valid R hR)) (range.comp count)
  apply jobs.of_enc_eq
  intro p
  simp only [rawPowerBSteps, Function.comp_apply]

private theorem rawPowerBSteps_batch (R : ScalarFamily) {F : def_pairing}
    {κ draw message input tapeWidth n : ℕ} (G : EncodedGroup F κ) (N : Network input n)
    (fit : NB draw ≤ tapeWidth) (base : Fin (message + tapeWidth) → Fin n)
    (hBase : ∀ i, (base i).val = i.val) :
    (powerBBatch N R G fit base).rawSteps = N.rawSteps ++
      (List.range (2 * wB draw)).map (rawPowerBJob message draw (powerBCircuit R G draw).code) := by
  rw [powerBBatch, Network.rawSteps_batch]
  apply congrArg (N.rawSteps ++ ·)
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range])
  intro i hi _
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Step.raw, rawPowerBJob]
  congr 1
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range])
  intro bit hb _
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  let entry : Fin (2 * wB draw) := ⟨i, by simpa only [List.length_ofFn] using hi⟩
  let j : Fin draw := ⟨bit, by simpa only [List.length_ofFn] using hb⟩
  exact (hBase _).trans (powerBJob_wire_val R G fit entry j)

theorem rawPowerBSteps_eq {C : Configuration} {I : Instance} (R : ScalarFamily)
    (pk : PublicKey C I) (root : Fin C.levels) {input tapeWidth n : ℕ} (N : Network input n)
    (fit : C.padBits I ≤ tapeWidth) (base : Fin (I.messageWidth + tapeWidth) → Fin n)
    (hBase : ∀ i, (base i).val = i.val) :
    (powerBBatch N R (pk.quad root).group fit base).rawSteps = N.rawSteps ++
      rawPowerBSteps C R ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels root)) := by
  rw [rawPowerBSteps_batch R _ N fit base hBase, rawPowerBSteps, groupFromLevelWord_eq]
  cases I
  rfl

theorem powerBOutput_val (F : def_pairing) (κ draw n : ℕ)
    (wire : Fin (groupMatrixLength F κ .two 2 (wB draw))) :
    (powerBOutput F κ draw n wire).val = n + wire.val := by
  let pos := finProdFinEquiv.symm wire
  have index := congrArg Fin.val (finProdFinEquiv.apply_symm_apply wire)
  change (finProdFinEquiv pos).val = wire.val at index
  rw [finProdFinEquiv_apply_val] at index
  simp only [powerBOutput, Network.val_batchOutputWire]
  change n + pos.1.val * F.elementLength .two κ + pos.2.val = n + wire.val
  rw [Nat.add_assoc, Nat.mul_comm pos.1.val, Nat.add_comm (F.elementLength .two κ * pos.1.val), index]

theorem powerBOutput_range (C : Configuration) (p : Shape) (n : ℕ) :
    List.ofFn (fun wire : Fin (rawPowerBWidth C p) =>
      (powerBOutput C.pairing (C.groupIndex (instanceOfShape p)) (C.scalarTapeWidth (instanceOfShape p)) n wire).val) =
      (List.range (rawPowerBWidth C p)).map (n + ·) := by
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range])
  intro i hi hj
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, powerBOutput_val]

end Obfuscation.FE1.PublicWorkNetwork

end
