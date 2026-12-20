module

public import Obfuscation.Lib.CompilerProof.ChainGame
public import Obfuscation.Lib.CompilerProof.ConstantCode

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits Turing.MultiTapeTM

/-- Model the varying literals in a well-formed compiler chain.
Public-key data remains available in the frame even though the evaluator only reads the raw key. -/
inductive ChainFields {d : CompilerDimensions} {n o : ℕ} (I : Input d n o)
    (width : ℕ) : ℕ → Type
  | zero (value : Fin (d.levelOutput n o 0) → BitSource width) : ChainFields I width 0
  | table (left right : Fin (d.levelOutput n o 1) → BitSource width) : ChainFields I width 1
  | next {i : ℕ} (within : i + 2 ≤ n) (lower : ChainFields I width (i + 1))
      (fits : I.levelFits (i + 2)) (pk : def_bits width → def_bits d.R)
      (key : Fin (I.feAt (i + 2)).keyLen → BitSource width) : ChainFields I width (i + 2)

def ChainFields.chain {d : CompilerDimensions} {n o w i : ℕ} {I : Input d n o}
    (fields : ChainFields I w i) (input : def_bits w) : Chain d n o i :=
  match fields with
  | .zero value => .zero (fun j => (value j).read input)
  | .table left right => .table (fun j => (left j).read input) (fun j => (right j).read input)
  | .next within lower _ pk key =>
    .next within (lower.chain input) (paddedSecret (pk input) (fun j => (key j).read input))

private theorem evaluator_hasTemplate {d : CompilerDimensions} {n o w i : ℕ}
    (I : Input d n o) (fields : ChainFields I w i) :
    HasCodeTemplate (fun x => I.evaluator (fields.chain x)) := by
  induction fields with
  | zero value => exact HasCodeTemplate.literal value
  | table left right =>
    exact HasCodeTemplate.select (inputs 0 (by decide))
      (HasCodeTemplate.literal left) (HasCodeTemplate.literal right)
  | @next i within lower hfits pk key ih =>
    let E := I.feAt (i + 2)
    have hOut : d.R + d.R = d.levelOutput n o (i + 1) :=
      (lowerOutput_eq d (o := o) (show i + 1 < n by omega)).symm
    have previous := (ih.comapOutputs (Fin.cast hOut)).mapInputs (Fin.castSucc : Fin (i + 1) → Fin (i + 2))
    have swapped := previous.comapOutputs (Fin.addCases (Fin.natAdd d.R) (Fin.castAdd d.R))
    have selector := HasCodeTemplate.const (w := w) (inputs (i + 1) (by omega) : def_circuit (i + 2) 1)
    have padded := (HasCodeTemplate.const (Boolean.muxCircuit d.R)).comp (selector.append swapped)
    have ct := (HasCodeTemplate.const (resizeCircuit d.R E.ctLen)).comp padded
    have rawKey := HasCodeTemplate.literal (n := i + 2) key
    have decryptor := (HasCodeTemplate.const E.dec).comp (rawKey.append ct)
    refine decryptor.of_eq (fun x => ?_)
    simp only [ChainFields.chain, Input.evaluator,
      readSecret_paddedSecret (pk x) (fun j => (key j).read x) hfits.2.2.2.1 hfits.2.2.2.2]
    rfl

/-- The output code for a well-formed chain is obtained by copying its fixed and variable bits. -/
theorem exists_emitCodeCircuit {d : CompilerDimensions} {n o w : ℕ}
    (I : Input d n o) (fields : ChainFields I w n)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize) :
    ∃ C : def_circuit w (codeLength d.outputSize n o),
      (∀ x, evalCircuit C x =
        def_code (⟨I.emit (fields.chain x), cap _⟩ : BoundedCircuit d.outputSize n o)) ∧
      circuitSize C ≤ w + 3 * codeLength d.outputSize n o := by
  have hCast : o = d.levelOutput n o n := by simp [CompilerDimensions.levelOutput]
  have hTemplate : HasCodeTemplate (fun x => I.emit (fields.chain x)) :=
    (evaluator_hasTemplate I fields).comapOutputs (Fin.cast hCast)
  exact hTemplate.exists_codeCircuit (fun x => cap (fields.chain x))

/-- A fixed upper suffix is valid when every key is a well-formed frame. -/
inductive ChainSuffix.Valid {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) :
    {i : ℕ} → ChainSuffix d n i → Prop
  | top : Valid I .top
  | push {i : ℕ} (within : i + 2 ≤ n) (fits : I.levelFits (i + 2))
      (pk : def_bits d.R) (key : def_bits (I.feAt (i + 2)).keyLen)
      {above : ChainSuffix d n (i + 2)} (valid : Valid I above) :
      Valid I (.push within (paddedSecret pk key) above)

theorem ChainSuffix.Valid.exists_finishFields {d : CompilerDimensions} {n o w i : ℕ}
    {I : Input d n o} {suffix : ChainSuffix d n i}
    (valid : suffix.Valid I) (fields : ChainFields I w i) :
    ∃ full : ChainFields I w n, ∀ x, full.chain x = suffix.finish (fields.chain x) := by
  induction valid with
  | top => exact ⟨fields, fun _ => rfl⟩
  | push within fits pk key valid ih =>
    obtain ⟨full, hfull⟩ := ih (.next within fields fits (fun _ => pk) (fun j => .inl (key j)))
    exact ⟨full, fun x => hfull x⟩

/-- The two fields that are hardwired into each encrypted program slot. -/
structure ProgramSlotFields (w wiringWidth P : ℕ) where
  wiring : Fin wiringWidth → BitSource w
  ciphertext : Fin P → BitSource w

def ProgramSlotFields.slot {w wiringWidth P : ℕ} (fields : ProgramSlotFields w wiringWidth P)
    (x : def_bits w) : ProgramSlot wiringWidth P :=
  ⟨fun j => (fields.wiring j).read x, fun j => (fields.ciphertext j).read x⟩

private theorem HasCodeTemplate.expandFull {w k : ℕ}
    {step : def_bits w → def_circuit k (2 * k)} (hstep : HasCodeTemplate step) (height : ℕ) :
    HasCodeTemplate (fun x => expandFull (step x) height) := by
  induction height with
  | zero => exact HasCodeTemplate.const _
  | succ height ih =>
    let l : Fin k → Fin (2 * k) := fun j => ⟨j.val, by have := j.isLt; omega⟩
    let r : Fin k → Fin (2 * k) := fun j => ⟨k + j.val, by have := j.isLt; omega⟩
    have hWidth : 2 ^ (height + 1) * k = 2 ^ height * k + 2 ^ height * k := by
      rw [pow_succ, Nat.mul_comm (2 ^ height) 2, Nat.two_mul, Nat.add_mul]
    exact (((ih.mapInputs l).append (ih.mapInputs r)).comp hstep).comapOutputs (Fin.cast hWidth)

theorem fixedStep_hasTemplate {w k : ℕ} (G : Generator k)
    (wiring : Fin G.wiringWidth → BitSource w) :
    HasCodeTemplate (fun x => G.fixedStep (fun j => (wiring j).read x)) :=
  (HasCodeTemplate.const G.step).comp
    ((HasCodeTemplate.literal (n := k) wiring).append (HasCodeTemplate.const (Circuit.id Boolean.signature k)))

theorem expandCircuit_hasTemplate {w k : ℕ} (G : Generator k)
    (wiring : Fin G.wiringWidth → BitSource w) (out : ℕ) :
    HasCodeTemplate (fun x => expandCircuit G (fun j => (wiring j).read x) out) :=
  (HasCodeTemplate.const (resizeCircuit (2 ^ expandHeight k out * k) out)).comp
    ((fixedStep_hasTemplate G wiring).expandFull (expandHeight k out))

private theorem wrapper_hasTemplate {w k P i o : ℕ} (G : Generator k)
    (U : def_circuit (P + i) o) (fields : Bool → ProgramSlotFields w G.wiringWidth P) :
    HasCodeTemplate (fun x => wrapper G U (fun b => (fields b).slot x)) := by
  let seed : def_circuit (i + (k + 1)) k := inputs i (by omega)
  let slot : def_circuit (i + (k + 1)) 1 := inputs (i + k) (by omega)
  let data : def_circuit (i + (k + 1)) i := inputs 0 (by omega)
  have hDecrypt (b : Bool) :=
    (HasCodeTemplate.const (xorCircuit P)).comp
      ((HasCodeTemplate.literal (n := i + (k + 1)) (fields b).ciphertext).append
        ((expandCircuit_hasTemplate G (fields b).wiring P).comp (HasCodeTemplate.const seed)))
  exact (HasCodeTemplate.const U).comp
    ((HasCodeTemplate.select slot (hDecrypt false) (hDecrypt true)).append
      (HasCodeTemplate.const data))

/-- The wrapper's code is a projection of the named slot fields, including variable wiring. -/
theorem exists_wrapperCodeCircuit {d : CompilerDimensions} {n o i w : ℕ}
    (I : Input d n o)
    (bound : ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (wrapper I.generator (I.universal i).evaluator slots) ≤ d.T)
    (fields : Bool → ProgramSlotFields w I.generator.wiringWidth d.P) :
    ∃ C : def_circuit w (codeLength d.T (d.messageWidth i) (d.levelOutput n o i)),
      (∀ x, evalCircuit C x = def_code
        (⟨wrapper I.generator (I.universal i).evaluator (fun b => (fields b).slot x), bound _⟩ :
          BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i))) ∧
      circuitSize C ≤ w + 3 * codeLength d.T (d.messageWidth i) (d.levelOutput n o i) :=
  (wrapper_hasTemplate I.generator (I.universal i).evaluator fields).exists_codeCircuit
    (fun x => bound (fun b => (fields b).slot x))

/-- Pack slot zero's wiring and ciphertext first, then the same fields for slot one. -/
def packProgramSlots {w P : ℕ} (slots : Bool → ProgramSlot w P) : def_bits ((w + P) + (w + P)) :=
  bitsAppend (bitsAppend (slots false).wiring (slots false).ciphertext)
    (bitsAppend (slots true).wiring (slots true).ciphertext)

private def packedSlotFields (w P : ℕ) (b : Bool) : ProgramSlotFields ((w + P) + (w + P)) w P :=
  let pick : Fin (w + P) → Fin ((w + P) + (w + P)) :=
    if b then Fin.natAdd (w + P) else Fin.castAdd (w + P)
  ⟨fun j => .inr (pick (Fin.castAdd P j)), fun j => .inr (pick (Fin.natAdd w j))⟩

private theorem packedSlotFields_slot {w P : ℕ} (slots : Bool → ProgramSlot w P) (b : Bool) :
    (packedSlotFields w P b).slot (packProgramSlots slots) = slots b := by
  cases b
  · apply congrArg₂ ProgramSlot.mk
    · funext j
      change (bitsAppend (bitsAppend (slots false).wiring (slots false).ciphertext)
        (bitsAppend (slots true).wiring (slots true).ciphertext))
        (Fin.castAdd (w + P) (Fin.castAdd P j)) = _
      simp only [bitsAppend, Fin.append_left]
    · funext j
      change (bitsAppend (bitsAppend (slots false).wiring (slots false).ciphertext)
        (bitsAppend (slots true).wiring (slots true).ciphertext))
        (Fin.castAdd (w + P) (Fin.natAdd w j)) = _
      simp only [bitsAppend, Fin.append_left, Fin.append_right]
  · apply congrArg₂ ProgramSlot.mk
    · funext j
      change (bitsAppend (bitsAppend (slots false).wiring (slots false).ciphertext)
        (bitsAppend (slots true).wiring (slots true).ciphertext))
        (Fin.natAdd (w + P) (Fin.castAdd P j)) = _
      simp only [bitsAppend, Fin.append_left, Fin.append_right]
    · funext j
      change (bitsAppend (bitsAppend (slots false).wiring (slots false).ciphertext)
        (bitsAppend (slots true).wiring (slots true).ciphertext))
        (Fin.natAdd (w + P) (Fin.natAdd w j)) = _
      simp only [bitsAppend, Fin.append_right]

/-- A packed pair of encrypted slots can be turned into the exact code submitted to FE Joint. -/
theorem exists_packedWrapperCodeCircuit {d : CompilerDimensions} {n o i : ℕ}
    (I : Input d n o)
    (bound : ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (wrapper I.generator (I.universal i).evaluator slots) ≤ d.T) :
    let width := I.generator.wiringWidth + d.P
    ∃ C : def_circuit (width + width) (codeLength d.T (d.messageWidth i) (d.levelOutput n o i)),
      (∀ slots, evalCircuit C (packProgramSlots slots) = def_code
        (⟨wrapper I.generator (I.universal i).evaluator slots, bound slots⟩ :
          BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i))) ∧
      circuitSize C ≤ width + width + 3 * codeLength d.T (d.messageWidth i) (d.levelOutput n o i) := by
  obtain ⟨C, hEval, hSize⟩ := exists_wrapperCodeCircuit I bound
    (packedSlotFields I.generator.wiringWidth d.P)
  refine ⟨C, fun slots => ?_, hSize⟩
  rw [hEval]
  have hSlots : (fun b => (packedSlotFields I.generator.wiringWidth d.P b).slot
      (packProgramSlots slots)) = slots := funext (packedSlotFields_slot slots)
  exact congrArg (fun slots =>
    def_code (⟨wrapper I.generator (I.universal i).evaluator slots, bound slots⟩ :
      BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i))) hSlots

theorem bitsAppend_split {n m : ℕ} (word : def_bits (n + m)) :
    bitsAppend (bitsLeft (n := n) (m := m) word) (bitsRight (n := n) (m := m) word) = word := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- Project the slot data and issuance tape, then run the level's fixed FE Joint circuit. -/
theorem exists_jointFromSlotFieldsCircuit {d : CompilerDimensions} {n o i w : ℕ}
    (I : Input d n o)
    (bound : ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (wrapper I.generator (I.universal i).evaluator slots) ≤ d.T)
    (fields : Bool → ProgramSlotFields w I.generator.wiringWidth d.P)
    (tape : Fin (I.feAt i).joint.coins → BitSource w) :
    let E := I.feAt i
    ∃ C : def_circuit w (E.pkLen + E.keyLen),
      (∀ x,
        let slots := fun b => (fields b).slot x
        let f : BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i) :=
          ⟨wrapper I.generator (I.universal i).evaluator slots, bound slots⟩
        let issued := FEJoint E f (fun j => (tape j).read x)
        evalCircuit C x = bitsAppend issued.1 issued.2) ∧
      circuitSize C ≤ circuitSize E.joint.circuit +
        (w + 3 * (codeLength d.T (d.messageWidth i) (d.levelOutput n o i) + E.joint.coins)) := by
  dsimp only
  let E := I.feAt i
  obtain ⟨readCode, hCode, hCodeSize⟩ := exists_wrapperCodeCircuit I bound fields
  let rawTape := readSourceWord tape
  refine ⟨E.joint.circuit.comp (readCode.append rawTape), ?_, ?_⟩
  · intro x
    rw [eval_comp, eval_append, hCode x]
    change E.joint.run _ (evalCircuit rawTape x) = _
    rw [show evalCircuit rawTape x = fun j => (tape j).read x from eval_readSourceWord tape x]
    exact (bitsAppend_split _).symm
  · have hTapeSize := readSourceWord_size tape
    have hBound := circuitSize_comp_le E.joint.circuit (readCode.append rawTape)
    refine hBound.trans (Nat.add_le_add_left ?_ _)
    rw [circuitSize_eq_ports_add_gateCost] at hCodeSize hTapeSize ⊢
    rw [circuitGateCost_append]
    change w + 2 * E.joint.coins + circuitGateCost rawTape ≤ w + 3 * E.joint.coins at hTapeSize
    dsimp only [E] at hTapeSize ⊢
    omega

end Obfuscation.Compiler

end
