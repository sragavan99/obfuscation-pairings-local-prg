module

public import Obfuscation.Lib.FE1.PublicWorkSeeds
public import Obfuscation.Lib.FE1.PublicWorkMachine
import Obfuscation.Lib.SPRG.TapeWiringCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: Mathlib's `Nat.clog_mono_right` and list range laws,
cslib-frontier's `frames_encList`, bit arithmetic, and the
polynomial-time bounded list search and mapping rules.
Checks that the public seed sampler printer produces the raw jobs at
the specified key fields and tape locations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler SPRG Turing.MultiTapeTM ComputableInPolyTime

private theorem framedWidth_strictMono : StrictMono framedWidth := by
  intro a b hab
  have h := Nat.clog_mono_right 2 (Nat.add_le_add_right hab.le 1)
  unfold framedWidth
  omega

/-- The sampler printer supplies the framed width in unary, which bounds the capacity search. -/
def samplerCapacity (width : ℕ) : ℕ :=
  ((List.range (width + 1)).find? fun n => framedWidth n == width).getD 0

theorem samplerCapacity_framedWidth (cap : ℕ) : samplerCapacity (framedWidth cap) = cap := by
  unfold samplerCapacity
  cases h : (List.range (framedWidth cap + 1)).find? (fun n => framedWidth n == framedWidth cap) with
  | none =>
    have hmem : cap ∈ List.range (framedWidth cap + 1) := by
      unfold framedWidth
      simp only [List.mem_range]
      omega
    have hc := List.find?_eq_none.mp h cap hmem
    simp at hc
  | some n =>
    have eq := beq_iff_eq.mp (List.find?_some (p := fun i => framedWidth i == framedWidth cap) h)
    exact framedWidth_strictMono.injective eq

private theorem computable_samplerCapacity :
    ComputableInPolyTime samplerCapacity encUnary encUnary := by
  have hTest := unary_beq
    (unary_add' (TapeWiring.computable_frameHeaderWidth.comp (snd encUnary encUnary))
      (snd encUnary encUnary)) (fst encUnary encUnary)
  have hFind := findWithInput (test := fun w n => framedWidth n == w)
    (range.comp (unary_add' id' (const 1))) hTest
  refine (optionElimWithInput (body := fun _ n => n) hFind (const 0) (snd _ _)).of_enc_eq ?_
  intro w
  unfold samplerCapacity
  simp only [Function.comp_apply]
  cases (List.range (w + 1)).find? (fun n => framedWidth n == w) <;> rfl

private theorem computable_seedSamplerWord {B : Family} (h : B.SeedPrinter) :
    ComputableInPolyTime (fun m => samplerWord (B.atLength m).seedSampler) encUnary encBits := by
  obtain ⟨print, hPrint, hEq⟩ := h
  refine (ite_decide (unary_le' (const 1) id') hPrint
    (const (samplerWord (B.atLength 0).seedSampler))).of_enc_eq (fun m => ?_)
  cases m with
  | zero => rfl
  | succ m =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ite_true]
    exact congrArg encBits (hEq _ (Nat.succ_pos _)).symm

private theorem computable_seedSamplerField {B : Family} (h : B.SeedPrinter) (i : ℕ) :
    ComputableInPolyTime (fun m => (frames (samplerWord (B.atLength m).seedSampler)).getD i [])
      encUnary encBits :=
  listGetDWithInput (computableInPolyTime_frames.comp (computable_seedSamplerWord h)) (const i) []

private theorem computable_seedCapacity {B : Family} (h : B.SeedPrinter) :
    ComputableInPolyTime (fun m => (B.atLength m).publicCapacity) encUnary encUnary := by
  refine (computable_samplerCapacity.comp (length_bits.comp (computable_seedSamplerField h 0))).of_enc_eq ?_
  intro m
  simp only [Function.comp_apply, samplerWord]
  rw [frames_encList]
  simp [encUnary_apply, samplerCapacity_framedWidth]

theorem computable_seedCoins {B : Family} (h : B.SeedPrinter) :
    ComputableInPolyTime (fun m => (B.atLength m).seedSampler.coins) encUnary encUnary := by
  refine (length_bits.comp (computable_seedSamplerField h 1)).of_enc_eq ?_
  intro m
  simp only [Function.comp_apply, samplerWord]
  rw [frames_encList]
  simp [encUnary_apply]

private theorem computable_seedSamplerCode {B : Family} (h : B.SeedPrinter) :
    ComputableInPolyTime (fun m => (B.atLength m).seedSampler.circuit.code) encUnary Boolean.encCode := by
  refine (Compiler.computable_projectCodeDecoder.comp (computable_seedSamplerField h 2)).of_enc_eq ?_
  intro m
  simp only [Function.comp_apply, samplerWord]
  rw [frames_encList]
  change Boolean.encCode (B.atLength m).seedSampler.circuit.code = Boolean.encCode
    (Compiler.projectCodeDecoder.decode (circuitWord (B.atLength m).seedSampler.circuit))
  rw [circuitWord, Compiler.projectCodeDecoder.decode_enc]

private theorem computable_tapePublicWidth (e : ℕ) :
    ComputableInPolyTime (fun m => publicFieldLength m e) encUnary encUnary := by
  let tape := TapeWiring.computable_tapeLength e
  exact unary_add' (TapeWiring.computable_frameHeaderWidth.comp tape) tape

private def unframeList (capacity : ℕ) (word : List Bool) : List Bool :=
  let header := Nat.clog 2 (capacity + 1)
  let padded := (word ++ List.replicate (framedWidth capacity) false).take (framedWidth capacity)
  (padded.drop header).take (min capacity (ofBits (padded.take header)))

private theorem unframeList_eq (capacity : ℕ) (word : List Bool) :
    unframeList capacity word = unframe (BitString.ofList (framedWidth capacity) word) := by
  let header := Nat.clog 2 (capacity + 1)
  let w := BitString.ofList (framedWidth capacity) word
  have split : ((word ++ List.replicate (framedWidth capacity) false).take (framedWidth capacity)) =
      List.ofFn (bitsLeft (n := header) w) ++ List.ofFn (bitsRight (n := header) w) := by
    rw [← BitString.ofFn_ofList_eq_take, ← List.ofFn_fin_append]
    apply congrArg List.ofFn
    funext i
    exact Fin.addCases (fun j => (Fin.append_left (bitsLeft w) (bitsRight w) j).symm)
      (fun j => (Fin.append_right (bitsLeft w) (bitsRight w) j).symm) i
  unfold unframeList unframe
  dsimp only
  change (((word ++ List.replicate (framedWidth capacity) false).take (framedWidth capacity)).drop header).take
    (min capacity (ofBits (((word ++ List.replicate (framedWidth capacity) false).take (framedWidth capacity)).take header))) = _
  rw [split, List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn,
    ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn, Nat.min_comm]
  by_cases h : (BitString.equivFin header (bitsLeft w)).val ≤ capacity
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le List.length_ofFn.le,
      List.take_of_length_le (by simpa only [List.length_ofFn] using Nat.le_of_lt (Nat.lt_of_not_ge h))]

private theorem computable_unframeList {α : Type} {enc : α ↪ List Bool}
    {cap : α → ℕ} {word : α → List Bool} (hc : ComputableInPolyTime cap enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => unframeList (cap a) (word a)) enc encBits := by
  have hh := TapeWiring.computable_frameHeaderWidth.comp hc
  have hf := unary_add' hh hc
  have hp := bitsTakeWithInput (ComputableInPolyTime.bitsAppend hw ((bitsReplicate false).comp hf)) hf
  exact bitsTakeWithInput (bitsDropWithInput hp hh)
    (binary_min_unary' hc (bitsToNat.comp (bitsTakeWithInput hp hh)))

private theorem computable_frameWord {α : Type} {enc : α ↪ List Bool}
    {cap : α → ℕ} {word : α → List Bool} (hc : ComputableInPolyTime cap enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => List.ofFn (frame (cap a) (word a))) enc encBits := by
  have hh := TapeWiring.computable_frameHeaderWidth.comp hc
  refine (ComputableInPolyTime.bitsAppend (bitsLow hh (unary_to_binary.comp (length_bits.comp hw)))
    (bitsTakeWithInput (ComputableInPolyTime.bitsAppend hw ((bitsReplicate false).comp hc)) hc)).of_enc_eq ?_
  intro a
  apply congrArg encBits
  change List.ofFn (Fin.append (binaryField (Nat.clog 2 (cap a + 1)) (word a).length)
    (BitString.ofList (cap a) (word a))) = _
  rw [List.ofFn_fin_append]
  change List.ofFn (binaryField (Nat.clog 2 (cap a + 1)) (word a).length) ++
    List.ofFn (BitString.ofList (cap a) (word a)) =
      BitString.lowBits (Nat.clog 2 (cap a + 1)) (word a).length ++
        (word a ++ List.replicate (cap a) false).take (cap a)
  rw [BitString.ofFn_ofList_eq_take, binaryField, ← BitString.lowBits_eq_ofFn_equivFin_symm,
    BitString.lowBits_mod_two_pow]

private theorem computable_wireRange :
    ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).map (p.1 + ·))
      (encProd encUnary encUnary) (encList encNat) :=
  mapWithInput (f := fun p j => p.1 + j) (range.comp (snd encUnary encUnary))
    (unary_to_binary.comp (unary_add' (fst (encProd encUnary encUnary) encUnary).fst'
      (snd (encProd encUnary encUnary) encUnary)))

/-- Print the sampler code with only its tape inputs exposed. -/
def samplerCode (B : Family) (e m : ℕ) (wiring : List Bool) : RawCode :=
  let G := B.atLength m
  let field := BitString.ofList (publicFieldLength m e) wiring
  (fixCircuitPrefix (frame G.publicCapacity (unframe field)) G.seedSampler.circuit).code

theorem computable_samplerCode (B : Family) (h : B.SeedPrinter) (e : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List Bool => samplerCode B e p.1 p.2)
      (encProd encUnary encBits) Boolean.encCode := by
  let hm := fst encUnary encBits
  let cw := (computable_tapePublicWidth e).comp hm
  let cp := (TapeWiring.computable_tapeLength e).comp hm
  have hu := computable_unframeList cp (snd encUnary encBits)
  have hu' : ComputableInPolyTime (fun p : ℕ × List Bool =>
      unframe (BitString.ofList (publicFieldLength p.1 e) p.2)) (encProd encUnary encBits) encBits :=
    hu.of_enc_eq (fun p => congrArg encBits (unframeList_eq _ _).symm)
  let cap := (computable_seedCapacity h).comp hm
  let hc := (computable_seedCoins h).comp hm
  exact computable_fixCircuitPrefix (unary_add' (TapeWiring.computable_frameHeaderWidth.comp cap) cap) hc
    (computable_frameWord cap hu') ((computable_seedSamplerCode h).comp hm)

variable {C : Configuration} {I : Instance}

def seedRawJob (C : Configuration) (I : Instance) (wirings : List (List Bool)) (i : ℕ) :
    RawStep :=
  let m := C.nativeLength I
  let u := i / C.matrixSide I / C.matrixTypes I
  let offset := I.messageWidth + C.padBits I + C.inputSplitWidth I + i * C.seedTapeWidth I
  ((List.range (C.nativeGenerator I).seedSampler.coins).map (offset + ·),
    samplerCode C.generator C.constants.tapeExponent m (wirings.getD u []))

private theorem seedOrdinal_share (i : Fin (C.seedBlockCount I)) :
    i.val / C.matrixSide I / C.matrixTypes I = ((seedOrdinal C I).symm i).1.1.val := by
  let p := (seedOrdinal C I).symm i
  have hi : i.val = (p.1.1.val * C.matrixTypes I + p.1.2.val) * C.matrixSide I + p.2.val := by
    rw [← seedOrdinal_val p, Equiv.apply_symm_apply]
  rw [hi, Nat.mul_comm _ (C.matrixSide I), Nat.mul_add_div (Nat.zero_lt_of_lt p.2.isLt),
    Nat.div_eq_of_lt p.2.isLt, add_zero, Nat.mul_comm _ (C.matrixTypes I),
    Nat.mul_add_div (Nat.zero_lt_of_lt p.1.2.isLt), Nat.div_eq_of_lt p.1.2.isLt, add_zero]

private theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · simp

theorem seedRawJob_eq (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth) (i : Fin (C.seedBlockCount I)) :
    seedRawJob C I (List.ofFn (List.ofFn ∘ pk.wirings)) i.val = (seedJob pk fit prefixFits i).raw := by
  let p := (seedOrdinal C I).symm i
  let base := I.messageWidth + C.padBits I + C.inputSplitWidth I + i.val * C.seedTapeWidth I
  let k := (C.nativeGenerator I).seedSampler.coins
  have hw : (List.ofFn (List.ofFn ∘ pk.wirings)).getD p.1.1.val [] = List.ofFn (pk.wirings p.1.1) := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact p.1.1.isLt), List.getElem_ofFn]
    rfl
  have idx : (List.range k).map (base + ·) = List.ofFn (fun j => ((seedJob pk fit prefixFits i).wires j).val) := by
    rw [range_eq_finRange, List.map_map, List.finRange, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => by
      change base + j.val = I.messageWidth + (seedOffset C I i + j.val)
      simp only [base, seedOffset]
      omega)
  have field : BitString.ofList (publicFieldLength (C.nativeLength I) C.constants.tapeExponent)
      (List.ofFn (pk.wirings p.1.1)) =
    bitsLeft (n := publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (pk.wirings p.1.1) := by
    funext j
    have hj : j.val < C.wiringWidth I := j.isLt.trans_le (Nat.le_add_right ..)
    change (List.ofFn (pk.wirings p.1.1)).getD j.val false = _
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
    rfl
  have code : samplerCode C.generator C.constants.tapeExponent (C.nativeLength I) (List.ofFn (pk.wirings p.1.1)) =
      (seedCircuit pk p.1.1).code := by
    unfold samplerCode seedCircuit seedField
    rw [field]
  unfold seedRawJob
  simp only [seedOrdinal_share, show ((seedOrdinal C I).symm i) = p from rfl, hw]
  exact Prod.ext idx code

/-- Print the seed jobs in the same row-major order as the tape. -/
def seedRawSteps (C : Configuration) (I : Instance) (wirings : List (List Bool)) : List RawStep :=
  (List.range (C.seedBlockCount I)).map (seedRawJob C I wirings)

theorem seedRawSteps_eq (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth) :
    seedRawSteps C I (List.ofFn (List.ofFn ∘ pk.wirings)) =
      List.ofFn (fun i => (seedJob pk fit prefixFits i).raw) := by
  unfold seedRawSteps
  rw [range_eq_finRange, List.map_map, List.finRange, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => seedRawJob_eq pk fit prefixFits i)

theorem computable_seedRawSteps (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p : Shape × List (List Bool) =>
      seedRawSteps C (instanceOfShape p.1) p.2) (encProd shapeEncoding (encList encBits))
      (encList rawStepEncoding) := by
  let input := encProd shapeEncoding (encList encBits)
  let outer := fst input encUnary
  let ordinal := snd input encUnary
  let shape := outer.fst'
  let message := shape.snd'.fst'
  let matrix := (computable_matrixSide C).comp shape
  let types := (computable_matrixTypes C).comp shape
  let native := (computable_nativeLength C).comp shape
  let seedTape := (computable_seedTapeWidth C).comp shape
  let pad := (computable_padBits C).comp shape
  let split := (computable_inputSplitWidth C).comp shape
  let origin := unary_add' (unary_add' (unary_add' message pad) split) (unary_mul' ordinal seedTape)
  let share := unary_div' (unary_div' ordinal matrix) types
  let wiring := listGetDWithInput outer.snd' share []
  let code := (computable_samplerCode C.generator valid.1.2.2.2.2.2.2.2 C.constants.tapeExponent).comp
    (native.prod wiring)
  let coins := (computable_seedCoins valid.1.2.2.2.2.2.2.2).comp native
  let indices := computable_wireRange.comp (origin.prod coins)
  have step : ComputableInPolyTime
      (fun p : (Shape × List (List Bool)) × ℕ => seedRawJob C (instanceOfShape p.1.1) p.1.2 p.2)
      (encProd input encUnary) rawStepEncoding :=
    (indices.prod code).of_enc_eq (fun _ => rfl)
  have count := range.comp ((computable_seedBlockCount C).comp (fst shapeEncoding (encList encBits)))
  unfold seedRawSteps
  exact mapWithInput (encIn := input) (encB := rawStepEncoding)
    (f := fun p i => seedRawJob C (instanceOfShape p.1) p.2 i) count step

end Obfuscation.FE1.PublicWorkNetwork

end
