module

public import Obfuscation.Lib.FE1.PublicWorkLevel
public import Obfuscation.Lib.FE1.PublicWorkLevelProductUniform
public import Obfuscation.Lib.FE1.PublicWorkSelectorBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

/-!
Checks uniform printing of all jobs and register addresses for a serialized
encryption level.
Outside Lean: cslib-frontier's `ComputableInPolyTime.idxOfWithInput`,
`listGetD_binary`, `mapWithInput`, `range`, and composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits SelectorNetwork Turing.MultiTapeTM ComputableInPolyTime

structure RawLevelSource (α : Type) where
  instructions : α → InstructionInput
  word : α → ℕ → List Bool
  width : α → ℕ
  off : α → ℕ
  on : α → ℕ
  tape : α × ℕ → ℕ
  shares : α → List ℕ
  pointer : α → RawPointer → RawPointerWire
  first : α → List (List ℕ)
  second : α → List (List ℕ)

namespace RawLevelSource

variable {α : Type} {enc : α ↪ List Bool} (S : RawLevelSource α) (C : Configuration) (t : ℕ)

structure Uniform : Prop where
  instructions : ComputableInPolyTime S.instructions enc instructionInputEncoding
  word : ∀ t, ComputableInPolyTime (fun a => S.word a t) enc encBits
  width : ComputableInPolyTime S.width enc encNat
  off : ComputableInPolyTime S.off enc encNat
  on : ComputableInPolyTime S.on enc encNat
  tape : ComputableInPolyTime S.tape (encProd enc encNat) encNat
  shares : ComputableInPolyTime S.shares enc (encList encNat)
  pointer : ComputableInPolyTime (fun p : α × RawPointer => S.pointer p.1 p.2)
    (encProd enc rawPointerEncoding) rawPointerWireEncoding
  first : ComputableInPolyTime S.first enc rawScalarRefsEncoding
  second : ComputableInPolyTime S.second enc rawScalarRefsEncoding

abbrev shape (a : α) : Shape := (S.instructions a).1
abbrev fetch (a : α) : RawLevel := rawLevelAt (S.instructions a).2 t
abbrev I (a : α) : Instance := instanceOfShape (S.shape a)
abbrev key (a : α) : PrinterInput := (S.shape a, S.word a t)
abbrev nextIndex : ℕ := if t + 1 < C.levels then t + 1 else t

def scalarWidth (a : α) : ℕ := C.pairing.scalarLength (C.groupIndex (S.I a))

def rowWidth (a : α) : ℕ := S.width a + 6 * S.scalarWidth C a

def rowOrigin (a : α) (row i : ℕ) : ℕ := S.width a + (2 * row + i) * S.scalarWidth C a

def rowRefs (a : α) : List (List (List ℕ)) :=
  (List.range 3).map fun row => (List.range 2).map fun i =>
    registerRun (S.rowOrigin C a row i) (S.scalarWidth C a)

def quadRegisters (a : α) : QuadRegisters :=
  let n := S.rowWidth C a
  let L := S.fetch t a
  let I := S.I a
  let root := decide (t = 0)
  (rawLevelProductsWidth C I L root n, S.rowRefs C a,
    rawFirstScalarRefs C I L root n (S.off a) (rawFirstWidth C (S.instructions a) t) (S.first a),
    rawSecondScalarRefs C I L root n (S.off a) (rawSecondWidth C (S.instructions a) t) (S.second a))

def quad (a : α) : QuadJobInput := rawQuadLevelInput C (S.instructions a) t (S.word a t) (S.quadRegisters C t a)

def selectorList (a : α) : List RawSelector := if t + 1 < C.levels then (S.fetch t a).2.2.2 else []

abbrev selectors (a : α) : List SelectionInstructions := selectorsFromRaw (C.matrixSide (S.I a)) (S.selectorList C t a)

abbrev SelectorContext := RawSelectorContext (fun a => C.matrixSide (S.I a)) (S.selectorList C t)

def selectorColumn (q : S.SelectorContext C t) (p : ℕ) : ℕ :=
  ((S.selectorList C t q.1).getD q.2.val ([], [])).2.getD p 0

def omittedRank (a : α) (j : ℕ) : ℕ := (S.quad C t a).2.2.2.idxOf j

def selectorAddresses : WireAddresses (S.SelectorContext C t) where
  tape := fun p => S.tape (p.1.1, p.2)
  row := fun i p => S.rowOrigin C p.1.1 1 i.val + p.2
  baseOne := fun i p =>
    let j := S.selectorColumn C t p.1 p.2.1
    if S.omittedRank C t p.1.1 j < quadOmittedCount (S.quad C t p.1.1) then
      rawQuadBaseOneAddress C (S.quad C t p.1.1) i.val j p.2.2
    else S.off p.1.1
  baseTwo := fun p =>
    let j := S.selectorColumn C t p.1 p.2.1
    if S.omittedRank C t p.1.1 j < quadOmittedCount (S.quad C t p.1.1) then
      rawQuadBaseTwoAddress C (S.quad C t p.1.1) j p.2.2
    else S.off p.1.1

def quadWidth (a : α) : ℕ := rawQuadRegisterCount C (S.quad C t a)

theorem width_le_quadWidth (a : α) : S.width a ≤ S.quadWidth C t a := by
  simp only [quadWidth, rawQuadRegisterCount, quadAfterOne, quadAfterY1, quad, rawQuadLevelInput,
    quadRegisters, rawLevelProductsWidth, rowWidth]
  omega

def selectorSteps (P : LevelPrograms) (positive : ∀ a, 0 < S.width a) : α → List RawStep :=
  rawLevelSelectorJobs P.selectors (κ := fun a => C.groupIndex (S.I a)) (ell := fun a => C.scalarTapeWidth (S.I a))
    (n := S.quadWidth C t) (fun a => groupFromLevelWord C (S.key t a))
    (fun a => groupFromLevelWord C (S.key (nextIndex C t) a))
    (S.selectorAddresses C t) (fun a => (positive a).trans_le (S.width_le_quadWidth C t a))

def steps (P : LevelPrograms) (positive : ∀ a, 0 < S.width a) (a : α) : List RawStep :=
  rowRawSteps P.reduce C (S.key t a, (S.fetch t a).1) ++
  rawLevelProducts P.products C (S.I a) (S.fetch t a) (decide (t = 0))
    (scalarBitCircuit P.reduce (groupFromLevelWord C (S.key t a))).code
    (S.off a) (S.on a) (S.shares a) (S.pointer a) ++
  rawQuadJobs C (S.quad C t a) P.multiply ++ S.selectorSteps C t P positive a

def endWidth (a : α) : ℕ :=
  selectorFoldWidth C.pairing (C.groupIndex (S.I a)) (S.quadWidth C t a) (S.selectors C t a)

def ciphertext (a : α) : List ℕ := rawQuadWordWires C (S.quad C t a)

def outgoingFirst (a : α) : List (List ℕ) :=
  rawLeftFoldWires C.pairing (C.groupIndex (S.I a)) (S.quadWidth C t a) (S.selectors C t a)

def outgoingSecond (a : α) : List (List ℕ) :=
  rawRightFoldWires C.pairing (C.groupIndex (S.I a)) (S.quadWidth C t a) (S.selectors C t a)

variable {S C t} (valid : C.Valid) (h : S.Uniform (enc := enc))

include h in
theorem computable_fetch : ComputableInPolyTime (S.fetch t) enc rawLevelEncoding :=
  (computable_rawLevelAt t).comp h.instructions.snd'

include h in
theorem computable_key : ComputableInPolyTime (S.key t) enc printerEncoding :=
  h.instructions.fst'.prod (h.word t)

include valid h in
theorem computable_rowWidth : ComputableInPolyTime (S.rowWidth C) enc encNat :=
  binary_add' h.width (unary_to_binary.comp (unary_mul' (const 6)
    (computable_levelProductScalarWidth C valid h.instructions.fst')))

include valid h in
theorem computable_rowRefs : ComputableInPolyTime (S.rowRefs C) enc (encList wordWiresEncoding) := by
  let row := fst (encProd enc encUnary) encUnary
  let src := row.fst'
  let r := row.snd'
  let i := snd (encProd enc encUnary) encUnary
  let w := (computable_levelProductScalarWidth C valid h.instructions.fst').comp src
  have start := binary_add' (h.width.comp src)
    (unary_to_binary.comp (unary_mul' (unary_add' (unary_mul' (const 2) r) i) w))
  exact mapWithInput (const (List.range 3)) <|
    mapWithInput (const (List.range 2)) (computable_registerRun start w)

include valid h in
theorem computable_quadRegisters : ComputableInPolyTime (S.quadRegisters C t) enc quadRegistersEncoding := by
  let shape := h.instructions.fst'
  have level := computable_fetch (t := t) h
  have root : ComputableInPolyTime (fun _ : α => decide (t = 0)) enc encBool := const _
  have n := computable_rowWidth valid h
  exact (computable_rawLevelProductsWidth C valid shape level root n).prod
    ((computable_rowRefs valid h).prod
      ((computable_rawFirstScalarRefs C valid shape level root n h.off
        ((computable_rawFirstWidth C valid t).comp h.instructions) h.first).prod
        (computable_rawSecondScalarRefs C valid shape level root n h.off
          ((computable_rawSecondWidth C valid t).comp h.instructions) h.second)))

include valid h in
theorem computable_quad : ComputableInPolyTime (S.quad C t) enc quadJobEncoding :=
  computable_rawQuadLevelInput C valid t h.instructions (h.word t) (computable_quadRegisters valid h)

include h in
theorem computable_selectorList : ComputableInPolyTime (S.selectorList C t) enc (encList rawSelectorEncoding) := by
  unfold selectorList
  split
  · exact (computable_fetch (t := t) h).snd'.snd'.snd'
  · exact const []

include valid h in
theorem computable_quadWidth : ComputableInPolyTime (S.quadWidth C t) enc encNat :=
  (computable_rawQuadRegisterCount C valid).comp (computable_quad valid h)

include valid h in
private theorem computable_selectorAddresses :
    (S.selectorAddresses C t).Uniform
      (rawSelectorContextEncoding enc (fun a => C.matrixSide (S.I a)) (S.selectorList C t)) := by
  let e := rawSelectorContextEncoding enc (fun a => C.matrixSide (S.I a)) (S.selectorList C t)
  have a := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := e))
  let param := encProd encNat encNat
  have src := a.comp (fst e param)
  have quad := (computable_quad (t := t) valid h).comp src
  have p := snd e param
  have col := listGetD_binary (encA := encNat) 0
    ((computable_rawSelectorAt (M := fun a => C.matrixSide (S.I a))
      (computable_selectorList (C := C) (t := t) h)).snd'.comp (fst e param)) p.fst'
  have rank : ComputableInPolyTime
      (fun q => S.omittedRank C t q.1.1 (S.selectorColumn C t q.1 q.2.1)) (encProd e param) encUnary := by
    simpa only [Function.comp_apply, List.map_id', omittedRank, selectorColumn] using
      idxOfWithInput ((ComputableInPolyTime.map unary_to_binary).comp quad.snd'.snd'.snd') col
  have present := unary_lt' rank (computable_quadOmittedCount.comp quad)
  have one := (computable_quadElement C valid .one).comp quad.fst'
  have two := (computable_quadElement C valid .two).comp quad.fst'
  have off := h.off.comp src
  have easy := computable_quadEasyCount.comp quad
  have first := computable_quadFirstCount.comp quad
  have omitted := computable_quadOmittedCount.comp quad
  refine ⟨h.tape.comp ((a.comp (fst e encNat)).prod (snd e encNat)), ?_, ?_, ?_⟩
  · intro i
    have src := a.comp (fst e encNat)
    have w := (computable_levelProductScalarWidth C valid h.instructions.fst').comp src
    exact binary_add' (binary_add' (h.width.comp src)
      (unary_to_binary.comp (unary_mul' (const (2 * 1 + i.val)) w))) (snd e encNat)
  · exact ite_decide present
      (binary_add' (binary_add' ((computable_quadAfterOne C valid).comp quad)
        (unary_to_binary.comp (unary_mul' (unary_add' easy rank) two))) p.snd') off
  · intro i
    have index := unary_add' (const 3) (unary_add' (unary_mul' (const 2) easy)
      (unary_add' (unary_mul' first (const 2)) (unary_add' (unary_mul' (const i.val) omitted) rank)))
    exact ite_decide present (binary_add' (binary_add' ((computable_quadAfterY1 C valid).comp quad)
      (unary_to_binary.comp (unary_mul' index one))) p.snd') off

set_option maxHeartbeats 2000000 in
include valid h in
theorem computable_selectorSteps (P : LevelPrograms) (hP : P.selectors.Printers) (positive : ∀ a, 0 < S.width a) :
    ComputableInPolyTime (S.selectorSteps C t P positive) enc (encList rawStepEncoding) := by
  have shape := h.instructions.fst'
  have desc := computable_groupFromLevelWord_description C valid
  have hOld : ComputableInPolyTime (fun a => List.ofFn (groupFromLevelWord C (S.key t a)).description)
      enc encBits := desc.comp (computable_key (t := t) h)
  have hNext : ComputableInPolyTime (fun a => List.ofFn (groupFromLevelWord C (S.key (nextIndex C t) a)).description)
      enc encBits := desc.comp (computable_key (t := nextIndex C t) h)
  unfold selectorSteps
  exact computable_rawLevelSelectorJobs
    (κ := fun a => C.groupIndex (S.I a)) (ell := fun a => C.scalarTapeWidth (S.I a))
    (M := fun a => C.matrixSide (S.I a)) (raw := S.selectorList C t) (n := S.quadWidth C t)
    (P := P.selectors) (old := fun a => groupFromLevelWord C (S.key t a))
    (next := fun a => groupFromLevelWord C (S.key (nextIndex C t) a))
    (S.selectorAddresses C t) (computable_selectorAddresses valid h)
    (fun a => (positive a).trans_le (S.width_le_quadWidth C t a)) hP valid.2.1
    ((computable_groupIndex C).comp shape) ((computable_drawBits C).comp shape)
    ((computable_matrixSide C).comp shape) (computable_selectorList h) (computable_quadWidth valid h) hOld hNext

structure LevelProgramsUniform (P : LevelPrograms) : Prop where
  reduce : ComputableInPolyTime (fun a => (P.reduce a).code) ScalarArithmetic.parameterEncoding Boolean.encCode
  multiply : ComputableInPolyTime (fun a => (P.multiply a).code) ScalarArithmetic.parameterEncoding Boolean.encCode
  selectors : P.selectors.Printers

include valid h in
theorem computable_steps (P : LevelPrograms) (hP : LevelProgramsUniform P) (positive : ∀ a, 0 < S.width a) :
    ComputableInPolyTime (S.steps C t P positive) enc (encList rawStepEncoding) := by
  have key := computable_key (t := t) h
  have level := computable_fetch (t := t) h
  have rows := (computable_rowRawSteps P.reduce C valid hP.reduce).comp (key.prod level.fst')
  have prod := computable_rawLevelProducts P.products C h.instructions.fst' level (const (decide (t = 0)))
    ((computable_levelBitReduction C valid P.reduce hP.reduce).comp key) h.off h.on h.shares h.pointer
  have quad := (computable_rawQuadJobs C valid P.multiply hP.multiply).comp (computable_quad (t := t) valid h)
  exact listAppend' (listAppend' (listAppend' rows prod) quad) (computable_selectorSteps valid h P hP.selectors positive)

include valid h in
theorem computable_ciphertext : ComputableInPolyTime (S.ciphertext C t) enc (encList encNat) :=
  (computable_rawQuadWordWires C valid).comp (computable_quad valid h)

include valid h in
theorem computable_selectorOutputs :
    ComputableInPolyTime (S.outgoingFirst C t) enc rawScalarRefsEncoding ∧
    ComputableInPolyTime (S.outgoingSecond C t) enc rawScalarRefsEncoding ∧
    ComputableInPolyTime (S.endWidth C t) enc encNat :=
  computable_rawLevelSelectorWires valid.2.1 ((computable_groupIndex C).comp h.instructions.fst')
    ((computable_matrixSide C).comp h.instructions.fst') (computable_selectorList h)
    (computable_quadWidth valid h)

end RawLevelSource

end Obfuscation.FE1.PublicWorkNetwork

end
