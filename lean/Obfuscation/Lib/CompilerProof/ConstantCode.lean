module

public import Obfuscation.Lib.CompilerProof.CountedCircuitTable
import Mathlib.Data.List.GetD

public section

namespace Obfuscation.Compiler

open Cslib.Circuits Turing.MultiTapeTM

/-- A bit comes from a fixed literal or from one position of the processor's input. -/
abbrev BitSource (width : ℕ) := Bool ⊕ Fin width

@[expose] def BitSource.read {width : ℕ} (x : def_bits width) : BitSource width → Bool :=
  Sum.elim id x

private abbrev CodeTemplate (width : ℕ) :=
  List ((Boolean.Op ⊕ Fin width) × List ℕ) × List ℕ

private def placeOp {width : ℕ} (x : def_bits width) : Boolean.Op ⊕ Fin width → Boolean.Op :=
  Sum.elim id (fun j => .const (x j))

private def placeOps {width : ℕ} (x : def_bits width) (code : CodeTemplate width) : RawCode :=
  (code.1.map fun g => (placeOp x g.1, g.2), code.2)

private def codeConstant {width : ℕ} (C : RawCode) : CodeTemplate width :=
  (C.1.map fun g => (.inl g.1, g.2), C.2)

private def codeBit {width : ℕ} : BitSource width → Boolean.Op ⊕ Fin width :=
  Sum.elim (fun b => .inl (.const b)) Sum.inr

private theorem placeOp_codeBit {w : ℕ} (x : def_bits w) (b : BitSource w) :
    placeOp x (codeBit b) = .const (b.read x) := by
  cases b <;> rfl

private def literalTemplate {w o : ℕ} (n : ℕ) (word : Fin o → BitSource w) : CodeTemplate w :=
  (List.ofFn fun j => (codeBit (word j), []), (List.range o).map fun j => n + j)

def HasCodeTemplate {w n o : ℕ} (C : def_bits w → def_circuit n o) : Prop :=
  ∃ template : CodeTemplate w, ∀ x, (C x).code = placeOps x template

theorem HasCodeTemplate.of_eq {w n o : ℕ} {C D : def_bits w → def_circuit n o}
    (hC : HasCodeTemplate C) (hEq : ∀ x, C x = D x) : HasCodeTemplate D := by
  obtain ⟨t, ht⟩ := hC
  exact ⟨t, fun x => (congrArg Circuit.code (hEq x)).symm.trans (ht x)⟩

theorem HasCodeTemplate.const {w n o : ℕ} (C : def_circuit n o) :
    HasCodeTemplate (fun _ : def_bits w => C) :=
  ⟨codeConstant C.code, fun _ => by simp [placeOps, codeConstant, placeOp, List.map_map, Function.comp_def]⟩

theorem HasCodeTemplate.literal {w n o : ℕ} (word : Fin o → BitSource w) :
    HasCodeTemplate (fun x => literal (n := n) (fun j => (word j).read x)) := by
  refine ⟨literalTemplate n word, fun x => ?_⟩
  simp only [literal_code, literalCode, placeOps, literalTemplate, List.map_ofFn, List.length_ofFn,
    Function.comp_def, placeOp_codeBit]

theorem HasCodeTemplate.append {w n m o : ℕ}
    {C : def_bits w → def_circuit n m} {D : def_bits w → def_circuit n o}
    (hC : HasCodeTemplate C) (hD : HasCodeTemplate D) :
    HasCodeTemplate (fun x => (C x).append (D x)) := by
  obtain ⟨tc, hc⟩ := hC
  obtain ⟨td, hd⟩ := hD
  refine ⟨Circuit.appendCode n tc td, fun x => ?_⟩
  rw [Circuit.code_append, hc x, hd x]
  simp [Circuit.appendCode, placeOps, List.map_map, Function.comp_def]

theorem HasCodeTemplate.comp {w n m o : ℕ}
    {D : def_bits w → def_circuit m o} {C : def_bits w → def_circuit n m}
    (hD : HasCodeTemplate D) (hC : HasCodeTemplate C) :
    HasCodeTemplate (fun x => (D x).comp (C x)) := by
  obtain ⟨tc, hc⟩ := hC
  obtain ⟨td, hd⟩ := hD
  refine ⟨Circuit.compCode n td tc, fun x => ?_⟩
  rw [Circuit.code_comp, hc x, hd x]
  simp [Circuit.compCode, Circuit.compCodeWire, placeOps, List.map_map, Function.comp_def]

theorem HasCodeTemplate.mapInputs {w n m o : ℕ}
    {C : def_bits w → def_circuit n o} (f : Fin n → Fin m) (hC : HasCodeTemplate C) :
    HasCodeTemplate (fun x => (C x).mapInputs f) := by
  obtain ⟨t, ht⟩ := hC
  let renumber := remapInputWire n m (List.ofFn fun j => (f j).val)
  refine ⟨(t.1.map (fun g => (g.1, g.2.map renumber)), t.2.map renumber), fun x => ?_⟩
  rw [mapInputs_code, ht x]
  simp [remapCodeInputs, renumber, placeOps, List.map_map, Function.comp_def]

theorem HasCodeTemplate.comapOutputs {w n o p : ℕ}
    {C : def_bits w → def_circuit n o} (f : Fin p → Fin o) (hC : HasCodeTemplate C) :
    HasCodeTemplate (fun x => (C x).comapOutputs f) := by
  obtain ⟨t, ht⟩ := hC
  refine ⟨(t.1, (List.ofFn fun j => (f j).val).map (fun j => t.2.getD j 0)), fun x => ?_⟩
  rw [comapOutputs_code, ht x]
  rfl

theorem HasCodeTemplate.select {w n o : ℕ}
    (control : def_circuit n 1) {left right : def_bits w → def_circuit n o}
    (hleft : HasCodeTemplate left) (hright : HasCodeTemplate right) :
    HasCodeTemplate (fun x => select control (left x) (right x)) :=
  (HasCodeTemplate.const (Boolean.muxCircuit o)).comp
    ((HasCodeTemplate.const control).append (hright.append hleft))

private def templateFrame {w : ℕ} (word : List (BitSource w)) : List (BitSource w) :=
  word.flatMap (fun b => [.inl true, b]) ++ [.inl false]

private theorem read_templateFrame {w : ℕ} (x : def_bits w) (word : List (BitSource w)) :
    (templateFrame word).map (BitSource.read x) = Cslib.Encoding.delimit (word.map (BitSource.read x)) := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    change true :: b.read x :: (templateFrame word).map (BitSource.read x) =
      true :: b.read x :: Cslib.Encoding.delimit (word.map (BitSource.read x))
    rw [ih]

private def tagTemplate {w : ℕ} : Boolean.Op ⊕ Fin w → List (BitSource w)
  | .inl op => (circuitGateTag op).map Sum.inl
  | .inr i => [.inl false, .inl false, .inr i]

private theorem read_tagTemplate {w : ℕ} (x : def_bits w) (op : Boolean.Op ⊕ Fin w) :
    (tagTemplate op).map (BitSource.read x) = circuitGateEncoding (placeOp x op) := by
  cases op with
  | inl op => simp [tagTemplate, placeOp, BitSource.read, circuitGateEncoding, List.map_map,
      Function.comp_def]
  | inr j => rfl

private def gateTemplateBits {w : ℕ} (gate : (Boolean.Op ⊕ Fin w) × List ℕ) :
    List (BitSource w) :=
  templateFrame (tagTemplate gate.1) ++ (encList encNat gate.2).map Sum.inl

private theorem read_gateTemplateBits {w : ℕ} (x : def_bits w)
    (gate : (Boolean.Op ⊕ Fin w) × List ℕ) :
    (gateTemplateBits gate).map (BitSource.read x) =
      Circuit.encGate circuitGateEncoding (placeOp x gate.1, gate.2) := by
  unfold gateTemplateBits
  rw [List.map_append, read_templateFrame, read_tagTemplate]
  change Cslib.Encoding.delimit (circuitGateEncoding (placeOp x gate.1)) ++ _ =
    Cslib.Encoding.delimit (circuitGateEncoding (placeOp x gate.1)) ++ encList encNat gate.2
  simp [List.map_map, Function.comp_def, BitSource.read]

private theorem read_gateListTemplateBits {w : ℕ} (x : def_bits w)
    (gates : List ((Boolean.Op ⊕ Fin w) × List ℕ)) :
    (gates.flatMap (templateFrame ∘ gateTemplateBits)).map (BitSource.read x) =
      encList (Circuit.encGate circuitGateEncoding)
        (gates.map fun gate => (placeOp x gate.1, gate.2)) := by
  induction gates with
  | nil => rfl
  | cons gate gates ih =>
    simp [List.flatMap_cons, read_templateFrame, read_gateTemplateBits, ih]

private def codeTemplateBits {w : ℕ} (template : CodeTemplate w) : List (BitSource w) :=
  templateFrame (template.1.flatMap (templateFrame ∘ gateTemplateBits)) ++
    (encList encNat template.2).map Sum.inl

private theorem read_codeTemplateBits {w : ℕ} (x : def_bits w) (t : CodeTemplate w) :
    (codeTemplateBits t).map (BitSource.read x) =
      Circuit.encCode circuitGateEncoding (placeOps x t) := by
  unfold codeTemplateBits
  rw [List.map_append, read_templateFrame, read_gateListTemplateBits]
  change Cslib.Encoding.delimit (encList (Circuit.encGate circuitGateEncoding) (placeOps x t).1) ++ _ =
    Cslib.Encoding.delimit (encList (Circuit.encGate circuitGateEncoding) (placeOps x t).1) ++ encList encNat t.2
  simp [List.map_map, Function.comp_def, BitSource.read]

private def paddedTemplateBits {w : ℕ} (bound : ℕ) (t : CodeTemplate w) : List (BitSource w) :=
  let word := codeTemplateBits t
  templateFrame word ++ List.replicate (2 * (bound - word.length)) (.inl false)

private theorem read_paddedTemplateBits {w : ℕ} (x : def_bits w) (bound : ℕ) (t : CodeTemplate w) :
    (paddedTemplateBits bound t).map (BitSource.read x) =
      Cslib.BitString.padWord bound (Circuit.encCode circuitGateEncoding (placeOps x t)) := by
  have hLength := congrArg List.length (read_codeTemplateBits x t)
  simp only [List.length_map] at hLength
  unfold paddedTemplateBits Cslib.BitString.padWord
  rw [List.map_append, read_templateFrame, read_codeTemplateBits, hLength]
  simp [BitSource.read]

private def readSourceBit {w : ℕ} : BitSource w → def_circuit w 1
  | .inl b => constBitCircuit w b
  | .inr i => Circuit.wiring Boolean.signature (fun _ => i)

private theorem eval_readSourceBit {w : ℕ} (b : BitSource w) (x : def_bits w) :
    evalCircuit (readSourceBit b) x 0 = b.read x := by
  cases b <;> rfl

def readSourceWord {w o : ℕ} (word : Fin o → BitSource w) : def_circuit w o :=
  Circuit.pi fun j => readSourceBit (word j)

theorem eval_readSourceWord {w o : ℕ} (word : Fin o → BitSource w) (x : def_bits w) :
    evalCircuit (readSourceWord word) x = fun j => (word j).read x := by
  unfold readSourceWord evalCircuit
  simp only [Circuit.eval_pi, ← eval_readSourceBit]

theorem readSourceWord_size {w o : ℕ} (word : Fin o → BitSource w) :
    circuitSize (readSourceWord word) ≤ w + 3 * o := by
  have hb (j : Fin o) : circuitGateCost (readSourceBit (word j)) ≤ 1 := by
    cases word j <;> simp [readSourceBit]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hb j
  have hsum' : (∑ j, circuitGateCost (readSourceBit (word j))) ≤ o := by simpa using hsum
  rw [circuitSize_eq_ports_add_gateCost, readSourceWord, circuitGateCost_pi]
  omega

theorem HasCodeTemplate.exists_codeCircuit {w n o size : ℕ}
    {C : def_bits w → def_circuit n o} (hTemplate : HasCodeTemplate C)
    (cap : ∀ x, circuitSize (C x) ≤ size) :
    ∃ readCode : def_circuit w (codeLength size n o),
      (∀ x, evalCircuit readCode x = def_code (⟨C x, cap x⟩ : BoundedCircuit size n o)) ∧
      circuitSize readCode ≤ w + 3 * codeLength size n o := by
  obtain ⟨template, hTemplate⟩ := hTemplate
  let bits := paddedTemplateBits (codeWordBound size n o) template
  let word : Fin (codeLength size n o) → BitSource w :=
    fun j => bits.getD j.val (.inl false)
  refine ⟨readSourceWord word, ?_, readSourceWord_size word⟩
  intro x
  rw [eval_readSourceWord]
  funext j
  unfold def_code
  rw [hTemplate x, ← read_paddedTemplateBits]
  change (bits.getD j.val (.inl false)).read x = (bits.map (BitSource.read x)).getD j.val false
  exact (List.getD_map (f := BitSource.read x) (l := bits) (n := j.val) (d := .inl false)).symm

private theorem read_append {a b w : ℕ} (x : def_bits w)
    (left : Fin a → BitSource w) (right : Fin b → BitSource w) :
    BitSource.read x ∘ Fin.append left right =
      Fin.append (BitSource.read x ∘ left) (BitSource.read x ∘ right) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

private theorem read_blocks {count width w : ℕ} (x : def_bits w)
    (rows : Fin count → Fin width → BitSource w) :
    BitSource.read x ∘ Cslib.BitString.blocksEquiv.symm rows =
      Cslib.BitString.blocksEquiv.symm (fun j => BitSource.read x ∘ rows j) :=
  rfl

private def tableGateTemplate {w : ℕ} (width : ℕ) (gate : (Boolean.Op ⊕ Fin w) × List ℕ) :
    Fin (3 + (width + width)) → BitSource w :=
  Fin.append (fun j : Fin 3 => (tagTemplate gate.1).getD j.val (.inl false))
    (fun j => .inl (bitsAppend (encodeTableAddress width gate.2[0]?)
      (encodeTableAddress width gate.2[1]?) j))

private theorem read_tableGateTemplate {w : ℕ} (x : def_bits w) (width : ℕ)
    (gate : (Boolean.Op ⊕ Fin w) × List ℕ) :
    BitSource.read x ∘ tableGateTemplate width gate =
      encodeTableGate width (placeOp x gate.1, gate.2) := by
  unfold tableGateTemplate encodeTableGate
  rw [read_append]
  apply congrArg₂ Fin.append
  · funext j
    change ((tagTemplate gate.1).getD j.val (.inl false)).read x =
      (circuitGateTag (placeOp x gate.1)).getD j.val false
    rw [show circuitGateTag (placeOp x gate.1) = (tagTemplate gate.1).map (BitSource.read x) from
      (read_tagTemplate x gate.1).symm]
    exact (List.getD_map (f := BitSource.read x) (l := tagTemplate gate.1)
      (n := j.val) (d := .inl false)).symm
  · rfl

private def countedTableTemplate {w : ℕ} (n s o : ℕ) (template : CodeTemplate w) :
    Fin (circuitTableWidth n s o + (s + 1)) → BitSource w :=
  let width := n + s
  let gates := Cslib.BitString.blocksEquiv.symm fun j : Fin s =>
    tableGateTemplate width (template.1.getD j.val (.inl (.const false), []))
  let outputs := Cslib.BitString.blocksEquiv.symm fun j : Fin o => fun i =>
    Sum.inl (encodeTableAddress width template.2[j.val]? i)
  let count := fun j => Sum.inl (encodeTableAddress (s + 1) (some template.1.length) j)
  Fin.append (Fin.append gates outputs) count

private theorem read_countedTableTemplate {w : ℕ} (x : def_bits w) (n s o : ℕ)
    (template : CodeTemplate w) :
    BitSource.read x ∘ countedTableTemplate n s o template =
      encodeCountedCircuitTable n s o (placeOps x template) := by
  unfold countedTableTemplate encodeCountedCircuitTable encodeCircuitTable
  rw [read_append, read_append, read_blocks]
  apply congrArg₂ Fin.append
  · apply congrArg₂ Fin.append
    · apply congrArg Cslib.BitString.blocksEquiv.symm
      funext j
      rw [read_tableGateTemplate]
      apply congrArg (encodeTableGate (n + s))
      exact (List.getD_map (f := fun g => (placeOp x g.1, g.2)) (l := template.1)
        (n := j.val) (d := (.inl (.const false), []))).symm
    · rfl
  · simp [placeOps, Function.comp_def, BitSource.read]

/-- A fixed circuit layout can supply its counted table directly by wiring its varying literals. -/
theorem HasCodeTemplate.exists_countedTableCircuit {w n o : ℕ}
    {C : def_bits w → def_circuit n o} (hTemplate : HasCodeTemplate C) (s : ℕ) :
    ∃ readTable : def_circuit w (circuitTableWidth n s o + (s + 1)),
      (∀ x, evalCircuit readTable x = encodeCountedCircuitTable n s o (C x).code) ∧
      circuitSize readTable ≤ w + 3 * (circuitTableWidth n s o + (s + 1)) := by
  obtain ⟨template, hTemplate⟩ := hTemplate
  let word := countedTableTemplate n s o template
  refine ⟨readSourceWord word, fun x => ?_, readSourceWord_size word⟩
  rw [eval_readSourceWord, hTemplate x]
  exact read_countedTableTemplate x n s o template

end Obfuscation.Compiler

end
