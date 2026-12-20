module

public import Obfuscation.Defs.Compiler
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

/-- The compiler's raw code is a gate list and an output-wire list. -/
abbrev RawCode := CircuitCode

/-- Decode the three-bit gate tags used by the frozen compiler interface. -/
def readGateTag (word : List Bool) : Boolean.Op :=
  if word.getD 0 false then
    if word.getD 1 false then .or else .and
  else
    if word.getD 1 false then .not else .const (word.getD 2 false)

def gateTagDecoder : Decoder circuitGateEncoding where
  decode := readGateTag
  decode_enc op := by cases op <;> rfl
  computable := by
    have h : ComputableInPolyTime readGateTag encBits circuitGateEncoding := by
      polytime [readGateTag]
    exact h.exists_degree

/-- The total parser of the circuit word used by the FE, generator and universal
printer interfaces. It agrees with the frozen circuit code on its image. -/
def projectCodeDecoder : Decoder (Circuit.encCode circuitGateEncoding) :=
  Decoder.pair (Decoder.list (Decoder.pair gateTagDecoder (Decoder.list Decoder.nat)))
    (Decoder.list Decoder.nat)

private theorem reencodeOp (a b : Boolean.Op ↪ List Bool) :
    ComputableInPolyTime (fun op : Boolean.Op => op) a b := by
  let _ : Fintype Boolean.Op := Fintype.ofFinite _
  exact ComputableInPolyTime.of_finite _

theorem reencodeCode (a b : Boolean.Op ↪ List Bool) :
    ComputableInPolyTime (fun code : RawCode => code) (Circuit.encCode a) (Circuit.encCode b) := by
  have hGate : ComputableInPolyTime
      (fun g : Boolean.Op × List ℕ => g) (Circuit.encGate a) (Circuit.encGate b) :=
    ((reencodeOp a b).comp (ComputableInPolyTime.fst a (encList encNat))).prod
      (ComputableInPolyTime.snd a (encList encNat))
  have hGates : ComputableInPolyTime (fun gates : List (Boolean.Op × List ℕ) => gates)
      (encList (Circuit.encGate a)) (encList (Circuit.encGate b)) := by
    exact (ComputableInPolyTime.map hGate).of_enc_eq fun gates =>
      congrArg _ (List.map_id gates).symm
  exact (hGates.comp (ComputableInPolyTime.fst (encList (Circuit.encGate a)) (encList encNat))).prod
    (ComputableInPolyTime.snd (encList (Circuit.encGate a)) (encList encNat))

/-- Computational algorithms use the library's general De Morgan encoding internally. -/
@[fun_prop]
theorem computable_projectCodeDecoder :
    ComputableInPolyTime projectCodeDecoder.decode encBits Boolean.encCode :=
  (reencodeCode circuitGateEncoding Boolean.encOp).comp projectCodeDecoder.computableInPolyTime

/-- Serialize raw gate data in the project's wire format at the external interface. -/
@[fun_prop]
theorem computable_projectCodeWord :
    ComputableInPolyTime (fun c : RawCode => Circuit.encCode circuitGateEncoding c)
      Boolean.encCode encBits :=
  (reencodeCode Boolean.encOp circuitGateEncoding).of_enc_eq fun _ => rfl

/-- Read the code body from the padded frame. -/
def decodePadded (word : List Bool) : RawCode :=
  projectCodeDecoder.decode (undelimit word)

@[fun_prop]
theorem computable_decodePadded : ComputableInPolyTime decodePadded encBits Boolean.encCode :=
  computable_projectCodeDecoder.comp Internal.DecoderWords.undelimit_degree.computableInPolyTime

/-- Pad a raw code to the specified public cap. -/
def encodePadded (s n o : ℕ) (code : RawCode) : List Bool :=
  BitString.padWord (codeWordBound s n o) (Circuit.encCode circuitGateEncoding code)

/-- Every wire in a bounded circuit fits the code's framing bound. -/
theorem projectCodeWord_length {s n o : ℕ} (C : BoundedCircuit s n o) :
    (circuitWord C.val).length ≤ codeWordBound s n o := by
  obtain ⟨hGates, hOut, hWires⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.val.code)).mp (by simp)
  have hCount : C.val.code.1.length ≤ s := by
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize C.val).trans C.property
  let L := Nat.log2 (n + s) + 1
  have hNum : ∀ j < n + s, (encNat j).length ≤ L := fun j hj => length_encNat_le_log2 hj.le
  have hOutLen : (encList encNat C.val.code.2).length ≤ o * wireFrameLength s n := by
    apply length_encList_le_mul _ (by omega)
    intro j hj
    exact hNum j (by have := hWires j hj; omega)
  have hGateLen : ∀ g ∈ C.val.code.1, (Circuit.encGate circuitGateEncoding g).length ≤
      7 + 2 * wireFrameLength s n := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    obtain ⟨hArity, hWire⟩ := hGates.getElem j hj
    have hArgs : C.val.code.1[j].2.length ≤ 2 := hArity.trans_le (by
      cases C.val.code.1[j].1 <;> simp)
    have hArgsLen : (encList encNat C.val.code.1[j].2).length ≤ 2 * wireFrameLength s n := by
      apply length_encList_le_mul _ hArgs
      intro i hi
      exact hNum i (by have := hWire i hi; omega)
    rw [Circuit.encGate, Cslib.Encoding.length_encProd]
    have tagLen : (circuitGateEncoding C.val.code.1[j].1).length = 3 := by
      cases C.val.code.1[j].1 <;> rfl
    omega
  have hGateList := length_encList_le_mul (Circuit.encGate circuitGateEncoding) hCount hGateLen
  rw [circuitWord, Circuit.encCode, Cslib.Encoding.length_encProd]
  change _ ≤ 2 * (s * (2 * (7 + 2 * wireFrameLength s n) + 1)) + 1 + o * wireFrameLength s n
  omega

@[simp]
theorem encodePadded_code {s n o : ℕ} (C : BoundedCircuit s n o) :
    encodePadded s n o C.val.code = List.ofFn (def_code C) := by
  symm
  exact BitString.ofFn_ofList (BitString.length_padWord (projectCodeWord_length C))

@[simp]
theorem decodePadded_code {s n o : ℕ} (C : BoundedCircuit s n o) :
    decodePadded (List.ofFn (def_code C)) = C.val.code := by
  rw [← encodePadded_code C]
  rw [decodePadded, encodePadded, BitString.padWord, undelimit_delimit_append]
  exact projectCodeDecoder.decode_enc _

@[fun_prop]
theorem computable_encodePadded {α : Type} {input : α ↪ List Bool} {s n o : α → ℕ}
    {c : α → RawCode} (hs : ComputableInPolyTime s input encUnary)
    (hn : ComputableInPolyTime n input encUnary) (ho : ComputableInPolyTime o input encUnary)
    (hc : ComputableInPolyTime c input Boolean.encCode) :
    ComputableInPolyTime (fun p => encodePadded (s p) (n p) (o p) (c p)) input encBits := by
  apply ComputableInPolyTime.bitsPadWord
  · have hlog : ComputableInPolyTime (fun p => Nat.log2 (n p + s p)) input encUnary := by
      simp only [Nat.log2_eq_log_two]
      exact (ComputableInPolyTime.unary_log_const 2).comp (ComputableInPolyTime.unary_add' hn hs)
    polytime [codeWordBound, wireFrameLength]
  · exact computable_projectCodeWord.comp hc

/-- Wire renumbering for a map on input wires, shifting internal wires by the
change in input arity. -/
def remapInputWire (oldInputs newInputs : ℕ) (mapping : List ℕ) (wire : ℕ) : ℕ :=
  if wire < oldInputs then mapping.getD wire 0 else newInputs + (wire - oldInputs)

/-- Rewire circuit inputs while retaining the gate list and gate order. -/
def remapCodeInputs (oldInputs newInputs : ℕ) (mapping : List ℕ) (code : RawCode) : RawCode :=
  let wire := remapInputWire oldInputs newInputs mapping
  (code.1.map fun g => (g.1, g.2.map wire), code.2.map wire)

/-- Rewire the output list. -/
def remapCodeOutputs (mapping : List ℕ) (code : RawCode) : RawCode :=
  (code.1, mapping.map fun j => code.2.getD j 0)

private theorem wire_mapInputs_code {n m k : ℕ} (f : Fin n → Fin m) (w : Wire n k) :
    remapInputWire n m (List.ofFn fun j => (f j).val) w.toNat = (w.mapInputs f).toNat := by
  cases w with
  | input j =>
    rw [Wire.mapInputs_input]
    simp [remapInputWire, Wire.toNat, j.isLt, List.getD_eq_getElem?_getD]
  | gate j => simp [remapInputWire, Wire.toNat]

private theorem program_mapInputs_code {n m k : ℕ} (f : Fin n → Fin m)
    (p : Program Boolean.signature n k) :
    (p.mapInputs f).code =
      p.code.map fun g => (g.1, g.2.map (remapInputWire n m (List.ofFn fun j => (f j).val))) := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rw [Program.mapInputs_gate, Program.code_gate, Program.code_gate, List.map_append, ih]
    simp [Line.code, Line.mapInputs, List.map_ofFn, Function.comp_def, wire_mapInputs_code]

theorem mapInputs_code {n m o : ℕ} (f : Fin n → Fin m) (c : def_circuit n o) :
    (c.mapInputs f).code = remapCodeInputs n m (List.ofFn fun j => (f j).val) c.code := by
  rw [remapCodeInputs]
  simp [Circuit.code, Circuit.mapInputs, program_mapInputs_code, List.map_ofFn, Function.comp_def,
    wire_mapInputs_code]

theorem comapOutputs_code {n oldOutputs newOutputs : ℕ} (f : Fin newOutputs → Fin oldOutputs)
    (c : def_circuit n oldOutputs) :
    (c.comapOutputs f).code = remapCodeOutputs (List.ofFn fun j => (f j).val) c.code := by
  simp [Circuit.code, Circuit.comapOutputs, remapCodeOutputs, List.map_ofFn, Function.comp_def,
    List.getD_eq_getElem?_getD]

@[fun_prop]
theorem computable_remapInputWire {α : Type} {input : α ↪ List Bool}
    {n m j : α → ℕ} {mapping : α → List ℕ}
    (hn : ComputableInPolyTime n input encNat) (hm : ComputableInPolyTime m input encNat)
    (hj : ComputableInPolyTime j input encNat)
    (hmap : ComputableInPolyTime mapping input (encList encNat)) :
    ComputableInPolyTime (fun p => remapInputWire (n p) (m p) (mapping p) (j p)) input encNat := by
  refine ComputableInPolyTime.ite_decide (ComputableInPolyTime.binary_lt' hj hn)
    (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hmap hj)
    (ComputableInPolyTime.binary_add' hm (ComputableInPolyTime.binary_sub' hj hn))

@[fun_prop]
theorem computable_remapCodeInputs {α : Type} {input : α ↪ List Bool}
    {n m : α → ℕ} {mapping : α → List ℕ} {code : α → RawCode}
    (hn : ComputableInPolyTime n input encNat) (hm : ComputableInPolyTime m input encNat)
    (hmap : ComputableInPolyTime mapping input (encList encNat))
    (hc : ComputableInPolyTime code input Boolean.encCode) :
    ComputableInPolyTime (fun p => remapCodeInputs (n p) (m p) (mapping p) (code p))
      input Boolean.encCode := by
  polytime [remapCodeInputs, Boolean.encCode, Circuit.encCode]

@[fun_prop]
theorem computable_remapCodeOutputs {α : Type} {input : α ↪ List Bool}
    {mapping : α → List ℕ} {code : α → RawCode}
    (hmap : ComputableInPolyTime mapping input (encList encNat))
    (hc : ComputableInPolyTime code input Boolean.encCode) :
    ComputableInPolyTime (fun p => remapCodeOutputs (mapping p) (code p)) input Boolean.encCode := by
  have hLookup : ComputableInPolyTime (fun p : α × ℕ => (code p.1).2.getD p.2 0)
      (encProd input encNat) encNat :=
    ComputableInPolyTime.listGetD_binary 0 (hc.snd'.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact hc.fst'.prod (ComputableInPolyTime.mapWithInput hmap hLookup)

/-- The wiring with consecutive outputs of width `width` begins at `start`. -/
def wiresCode (start width : ℕ) : RawCode :=
  ([], (List.range width).map fun j => start + j)

@[simp]
theorem inputs_code {n m : ℕ} (offset : ℕ) (fit : offset + m ≤ n) :
    (inputs offset fit).code = wiresCode offset m :=
  Circuit.code_wiring_eq_map fun _ => rfl

@[simp]
theorem id_code (n : ℕ) : (Circuit.id Boolean.signature n).code = wiresCode 0 n := by
  simp [Circuit.id, wiresCode]

@[fun_prop]
theorem computable_wiresCode {α : Type} {input : α ↪ List Bool} {start width : α → ℕ}
    (hstart : ComputableInPolyTime start input encNat)
    (hwidth : ComputableInPolyTime width input encUnary) :
    ComputableInPolyTime (fun p => wiresCode (start p) (width p)) input Boolean.encCode := by
  have hbody : ComputableInPolyTime (fun p : α × ℕ => start p.1 + p.2)
      (encProd input encUnary) encNat :=
    ComputableInPolyTime.binary_add' (hstart.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.const []).prod
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hwidth) hbody)

/-- The raw output of the compiler's literal operation. -/
def literalCode (n : ℕ) (word : List Bool) : RawCode :=
  (word.map fun b => (.const b, []), (List.range word.length).map fun j => n + j)

@[simp]
theorem literal_code {n o : ℕ} (word : def_bits o) :
    (literal (n := n) word).code = literalCode n (List.ofFn word) := by
  unfold literal
  rw [Circuit.code_pi_singleton (fun j => constBitCircuit n (word j))
    (fun j => (Boolean.Op.const (word j), [])) (fun _ => rfl)]
  simp [literalCode, List.map_ofFn, Function.comp_def]

@[fun_prop]
theorem computable_literalCode {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n input encNat)
    (hw : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun p => literalCode (n p) (word p)) input Boolean.encCode := by
  have hGate : ComputableInPolyTime (fun b : Bool => (Boolean.Op.const b, []))
      encBool Boolean.encGate := ComputableInPolyTime.of_finite _
  have hList := (ComputableInPolyTime.map hGate).comp (ComputableInPolyTime.bitsToList.comp hw)
  have hOut := (computable_wiresCode hn (ComputableInPolyTime.length_bits.comp hw)).snd'
  exact hList.prod hOut

end Obfuscation.Compiler
