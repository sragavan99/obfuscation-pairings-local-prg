module

public import Obfuscation.Lib.CompilerProof.CodeAppend
public import Obfuscation.Lib.CompilerProof.EncodedEvaluation

public section

namespace Obfuscation.Compiler

open Cslib.Circuits
open Cslib.Encoding (delimit length_delimit)
open Turing.MultiTapeTM

/-- Serialize one wire as a framed binary numeral in a buffered word. -/
def encodeWireToken (wires cap : ℕ) : def_circuit wires (cap + (cap + 1)) :=
  (frameBufferedWord cap cap).comp (encodeWire wires cap)

theorem eval_encodeWireToken {wires cap : ℕ} (wire : Fin wires)
    (h : (delimit (encNat wire.val)).length ≤ cap) :
    evalCircuit (encodeWireToken wires cap) (oneHot wire) =
      bufferedWord cap (delimit (encNat wire.val)) h := by
  have hw : (encNat wire.val).length ≤ cap := by rw [length_delimit] at h; omega
  rw [encodeWireToken, eval_comp, eval_encodeWire wire hw, eval_frameBufferedWord]

/-- The gate bound for framing a word from capacity a to capacity out. -/
@[expose] def frameWordCost (a out : ℕ) : ℕ :=
  (2 * a + 1) * (6 * a + 12) + 1 + (out + 1) * (6 * (a + 1) + 3)

/-- The gate bound for encoding one framed binary wire number. -/
@[expose] def wireTokenCost (wires cap : ℕ) : ℕ :=
  (2 * cap + 1) * (6 * wires + 3) + frameWordCost cap cap

theorem gateCost_encodeWireToken_le (wires cap : ℕ) :
    circuitGateCost (encodeWireToken wires cap) ≤ wireTokenCost wires cap := by
  rw [encodeWireToken, wireTokenCost, circuitGateCost_comp]
  exact Nat.add_le_add (gateCost_encodeWire_le _ _) (gateCost_frameBufferedWord_le _ _)

private def frameGateTag (cap : ℕ) : def_circuit 3 (cap + (cap + 1)) :=
  (frameBufferedWord 3 cap).comp
    ((Circuit.id Boolean.signature 3).append (literal (oneHot (3 : Fin 4))))

private theorem eval_frameGateTag {cap : ℕ} (op : Boolean.Op)
    (h : (delimit (circuitGateTag op)).length ≤ cap) :
    evalCircuit (frameGateTag cap) (Cslib.BitString.ofList 3 (circuitGateTag op)) =
      bufferedWord cap (delimit (circuitGateTag op)) h := by
  have hTag : (circuitGateTag op).length = 3 := by cases op <;> rfl
  rw [frameGateTag, eval_comp, eval_append, eval_id, eval_literal]
  have hInput : bitsAppend (Cslib.BitString.ofList 3 (circuitGateTag op))
      (oneHot (3 : Fin 4)) = bufferedWord 3 (circuitGateTag op) hTag.le := by
    simp only [bufferedWord]
    congr 1
    exact congrArg oneHot (Fin.ext hTag.symm)
  rw [hInput, eval_frameBufferedWord]

private theorem gateCost_frameGateTag_le (cap : ℕ) :
    circuitGateCost (frameGateTag cap) ≤ 4 + frameWordCost 3 cap := by
  have hId : circuitGateCost (Circuit.id Boolean.signature 3) = 0 := rfl
  simp only [frameGateTag, circuitGateCost_comp, circuitGateCost_append, gateCost_literal, hId,
    Nat.zero_add]
  exact Nat.add_le_add_left (gateCost_frameBufferedWord_le _ _) _

private def firstPresent (wires : ℕ) : def_circuit (3 + (wires + wires)) 1 :=
  ((Formula.input (σ := Boolean.signature) (Fin.castAdd (wires + wires) (0 : Fin 3))).or
    (.input (Fin.castAdd (wires + wires) (1 : Fin 3)))).toCircuit

private def secondPresent (wires : ℕ) : def_circuit (3 + (wires + wires)) 1 :=
  Circuit.wiring Boolean.signature fun _ => Fin.castAdd (wires + wires) (0 : Fin 3)

private def firstAddress (wires : ℕ) : Fin wires → Fin (3 + (wires + wires)) :=
  Fin.natAdd 3 ∘ Fin.castAdd wires

private def secondAddress (wires : ℕ) : Fin wires → Fin (3 + (wires + wires)) :=
  Fin.natAdd 3 ∘ Fin.natAdd wires

private def encodeOptionalWire {inputs wires : ℕ} (cap : ℕ) (present : def_circuit inputs 1)
    (read : Fin wires → Fin inputs) : def_circuit inputs (cap + (cap + 1)) :=
  select present (literal (bufferedWord cap [] (Nat.zero_le _)))
    ((encodeWireToken wires cap).mapInputs read)

private theorem eval_encodeOptionalWire {inputs wires cap : ℕ} (present : def_circuit inputs 1)
    (read : Fin wires → Fin inputs) (input : def_bits inputs) (value : Option ℕ)
    (hP : evalCircuit present input 0 = value.isSome)
    (hR : input ∘ read = encodeTableAddress wires value)
    (hw : ∀ w, value = some w → w < wires)
    (hf : ((value.map fun w => delimit (encNat w)).getD []).length ≤ cap) :
    evalCircuit (encodeOptionalWire cap present read) input =
      bufferedWord cap ((value.map fun w => delimit (encNat w)).getD []) hf := by
  cases value with
  | none =>
    simp only [encodeOptionalWire, eval_select_bits, hP, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, eval_literal, Option.map_none, Option.getD_none]
  | some w =>
    simp only [encodeOptionalWire, eval_select_bits, hP, Option.isSome_some, ↓reduceIte,
      eval_mapInputs, hR]
    rw [encodeTableAddress_some (hw w rfl), eval_encodeWireToken ⟨w, hw w rfl⟩ hf]
    rfl

private theorem gateCost_encodeOptionalWire_le {inputs wires : ℕ} (cap : ℕ)
    (present : def_circuit inputs 1) (read : Fin wires → Fin inputs) :
    circuitGateCost (encodeOptionalWire cap present read) ≤
      circuitGateCost present + ((2 * cap + 1) + wireTokenCost wires cap + (9 * (2 * cap + 1) + 3)) := by
  simp only [encodeOptionalWire, select, circuitGateCost_comp, circuitGateCost_append,
    gateCost_literal, circuitGateCost_mapInputs]
  have hToken := gateCost_encodeWireToken_le wires cap
  have hMux := gateCost_muxCircuit_le (cap + (cap + 1))
  omega

private theorem firstPresent_correct {wires : ℕ} (op : Boolean.Op) (args : List ℕ)
    (hArity : args.length = Boolean.signature.Arity op) :
    evalCircuit (firstPresent wires) (encodeTableGate wires (op, args)) 0 = (args[0]?).isSome := by
  simp only [firstPresent, evalCircuit, Formula.eval_toCircuit, Formula.eval_or, Formula.eval_input,
    encodeTableGate, Fin.append_left]
  cases op <;> cases args <;> simp [Cslib.BitString.ofList, circuitGateTag] at hArity ⊢

private theorem secondPresent_correct {wires : ℕ} (op : Boolean.Op) (args : List ℕ)
    (hArity : args.length = Boolean.signature.Arity op) :
    evalCircuit (secondPresent wires) (encodeTableGate wires (op, args)) 0 = (args[1]?).isSome := by
  change bitsAppend (Cslib.BitString.ofList 3 (circuitGateTag op))
    (bitsAppend (encodeTableAddress wires args[0]?) (encodeTableAddress wires args[1]?))
    (Fin.castAdd (wires + wires) 0) = (args[1]?).isSome
  simp only [Fin.append_left]
  cases args with
  | nil => cases op <;> simp [Cslib.BitString.ofList, circuitGateTag] at hArity ⊢
  | cons a rest =>
    cases rest <;> cases op <;> simp [Cslib.BitString.ofList, circuitGateTag] at hArity ⊢

private theorem firstAddress_correct {wires : ℕ} (op : Boolean.Op) (args : List ℕ) :
    encodeTableGate wires (op, args) ∘ firstAddress wires = encodeTableAddress wires args[0]? := by
  funext j
  simp [encodeTableGate, firstAddress]

private theorem secondAddress_correct {wires : ℕ} (op : Boolean.Op) (args : List ℕ) :
    encodeTableGate wires (op, args) ∘ secondAddress wires = encodeTableAddress wires args[1]? := by
  funext j
  simp only [encodeTableGate, secondAddress, Function.comp_apply, Fin.append_right]

private def encodeGateBody (wires cap : ℕ) :
    def_circuit (3 + (wires + wires)) (cap + (cap + 1)) :=
  let tag := (frameGateTag cap).mapInputs (Fin.castAdd (wires + wires))
  let first := encodeOptionalWire cap (firstPresent wires) (firstAddress wires)
  let second := encodeOptionalWire cap (secondPresent wires) (secondAddress wires)
  let join := appendBufferedWords cap cap cap
  join.comp ((join.comp (tag.append first)).append second)

private theorem two_arg_tokens (args : List ℕ) (h : args.length ≤ 2) :
    ((args[0]?.map fun w => delimit (encNat w)).getD []) ++
      ((args[1]?.map fun w => delimit (encNat w)).getD []) = encList encNat args := by
  cases args with
  | nil => rfl
  | cons a args =>
    cases args with
    | nil => simp [encList_cons]
    | cons b args =>
      cases args with
      | nil => simp [encList_cons]
      | cons => simp at h

private theorem eval_encodeGateBody {wires cap : ℕ} (gate : Boolean.Op × List ℕ)
    (harity : gate.2.length = Boolean.signature.Arity gate.1)
    (hwires : ∀ w ∈ gate.2, w < wires)
    (hf : (Circuit.encGate circuitGateEncoding gate).length ≤ cap) :
    evalCircuit (encodeGateBody wires cap) (encodeTableGate wires gate) =
      bufferedWord cap (Circuit.encGate circuitGateEncoding gate) hf := by
  obtain ⟨op, args⟩ := gate
  let tag := delimit (circuitGateTag op)
  let left := (args[0]?.map fun w => delimit (encNat w)).getD []
  let right := (args[1]?.map fun w => delimit (encNat w)).getD []
  have hArgs : left ++ right = encList encNat args :=
    two_arg_tokens args (harity.trans_le (show Boolean.signature.Arity op ≤ 2 from by
      cases op <;> simp))
  have hWord : (tag ++ left) ++ right = Circuit.encGate circuitGateEncoding (op, args) := by
    rw [List.append_assoc, hArgs]
    rfl
  have hlength := congrArg List.length hWord
  simp only [List.length_append] at hlength
  have hTag : tag.length ≤ cap := by omega
  have hLeft : left.length ≤ cap := by omega
  have hRight : right.length ≤ cap := by omega
  have hPair : (tag ++ left).length ≤ cap := by simp only [List.length_append]; omega
  have hAll : ((tag ++ left) ++ right).length ≤ cap := by rw [hWord]; exact hf
  have hw (j : ℕ) (w : ℕ) (h : args[j]? = some w) : w < wires :=
    hwires w (List.mem_of_getElem? h)
  have hL := eval_encodeOptionalWire (firstPresent wires) (firstAddress wires)
    (encodeTableGate wires (op, args)) args[0]? (firstPresent_correct op args harity)
    (firstAddress_correct op args) (hw 0) hLeft
  have hR := eval_encodeOptionalWire (secondPresent wires) (secondAddress wires)
    (encodeTableGate wires (op, args)) args[1]? (secondPresent_correct op args harity)
    (secondAddress_correct op args) (hw 1) hRight
  have hT : encodeTableGate wires (op, args) ∘ Fin.castAdd (wires + wires) =
      Cslib.BitString.ofList 3 (circuitGateTag op) := left_append _ _
  change evalCircuit (encodeOptionalWire cap (firstPresent wires) (firstAddress wires))
    (encodeTableGate wires (op, args)) = bufferedWord cap left hLeft at hL
  change evalCircuit (encodeOptionalWire cap (secondPresent wires) (secondAddress wires))
    (encodeTableGate wires (op, args)) = bufferedWord cap right hRight at hR
  have hTagEval : evalCircuit (frameGateTag cap) (Cslib.BitString.ofList 3 (circuitGateTag op)) =
      bufferedWord cap tag hTag := eval_frameGateTag op hTag
  simp only [encodeGateBody, eval_comp, eval_append, eval_mapInputs, hT, hTagEval, hL, hR,
    eval_appendBufferedWords tag left hTag hLeft hPair]
  change evalCircuit (appendBufferedWords cap cap cap)
    (bitsAppend (bufferedWord cap (tag ++ left) hPair) (bufferedWord cap right hRight)) = _
  rw [eval_appendBufferedWords _ _ hPair hRight hAll]
  congr 1

/-- Serialize a gate row as one framed gate record. -/
def encodeGateToken (wires cap : ℕ) : def_circuit (3 + (wires + wires)) (cap + (cap + 1)) :=
  (frameBufferedWord cap cap).comp (encodeGateBody wires cap)

theorem eval_encodeGateToken {wires cap : ℕ} (gate : Boolean.Op × List ℕ)
    (harity : gate.2.length = Boolean.signature.Arity gate.1)
    (hwires : ∀ w ∈ gate.2, w < wires)
    (hf : (delimit (Circuit.encGate circuitGateEncoding gate)).length ≤ cap) :
    evalCircuit (encodeGateToken wires cap) (encodeTableGate wires gate) =
      bufferedWord cap (delimit (Circuit.encGate circuitGateEncoding gate)) hf := by
  have hBody : (Circuit.encGate circuitGateEncoding gate).length ≤ cap := by
    rw [length_delimit] at hf
    omega
  rw [encodeGateToken, eval_comp, eval_encodeGateBody gate harity hwires hBody, eval_frameBufferedWord]

/-- The gate bound for concatenating two words at the same capacity. -/
@[expose] def appendWordCost (cap : ℕ) : ℕ := (2 * cap + 1) * (6 * (cap + 1) + 3)

/-- The gate bound for encoding and framing one gate row. -/
@[expose] def gateTokenCost (wires cap : ℕ) : ℕ :=
  2 * appendWordCost cap + 2 * (wireTokenCost wires cap + (2 * cap + 1) + (9 * (2 * cap + 1) + 3)) +
    frameWordCost 3 cap + frameWordCost cap cap + 7

theorem gateCost_encodeGateToken_le (wires cap : ℕ) :
    circuitGateCost (encodeGateToken wires cap) ≤ gateTokenCost wires cap := by
  have hFlag : circuitGateCost (firstPresent wires) ≤ 3 := by
    unfold firstPresent
    simpa using gateCost_formula_le
      ((Formula.input (σ := Boolean.signature) (Fin.castAdd (wires + wires) (0 : Fin 3))).or
        (.input (Fin.castAdd (wires + wires) (1 : Fin 3))))
  have hSecond : circuitGateCost (secondPresent wires) = 0 := rfl
  have hTag := gateCost_frameGateTag_le cap
  have hLeft := gateCost_encodeOptionalWire_le cap (firstPresent wires) (firstAddress wires)
  have hRight := gateCost_encodeOptionalWire_le cap (secondPresent wires) (secondAddress wires)
  have hJoin : circuitGateCost (appendBufferedWords cap cap cap) ≤ appendWordCost cap :=
    gateCost_appendBufferedWords_le _ _ _
  have hFrame : circuitGateCost (frameBufferedWord cap cap) ≤ frameWordCost cap cap :=
    gateCost_frameBufferedWord_le _ _
  simp only [encodeGateToken, encodeGateBody, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_mapInputs, gateTokenCost]
  omega

end Obfuscation.Compiler

end
