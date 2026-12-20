module

public import Obfuscation.Lib.Univ.CompilerCircuit
public import Obfuscation.Lib.Univ.FrameCircuit
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open RegisterWindow (Reads)

abbrev RegisterCodeInput (S n o : ℕ) :=
  Fin (codeLength S n o) → Register (compilerRegisterWidth S n o)

def registerOpNumber : Boolean.Op → ℕ
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4

def registerOpOfNumber : ℕ → Boolean.Op
  | 1 => .const true
  | 2 => .not
  | 3 => .and
  | 4 => .or
  | _ => .const false

theorem registerOpNumber_lt (op : Boolean.Op) : registerOpNumber op < 5 := by
  cases op with
  | const b => cases b <;> decide
  | not | and | or => decide

theorem registerOpOfNumber_roundtrip (op : Boolean.Op) :
    registerOpOfNumber (registerOpNumber op) = op := by
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => rfl

/-- Gate records store presence, operation, arity, and both potential input numbers. -/
def registerGateField (w : ℕ) (field : Fin 5) (gate : Boolean.Op × List ℕ) : Register w :=
  BitVec.ofNat w (if field.val = 0 then 1
    else if field.val = 1 then registerOpNumber gate.1
    else if field.val = 2 then gate.2.length
    else gate.2.getD (field.val - 3) 0)

private abbrev natDecoder : PartialDecoder encNat := PartialDecoder.ofDecoder Decoder.nat

private abbrev registerGateDecoder : PartialDecoder (Circuit.encGate circuitGateEncoding) :=
  PartialDecoder.pair gateTagDecoder (PartialDecoder.list natDecoder)

private def rawCodeMemory {S n o : ℕ} (x : RegisterCodeInput S n o) : RegisterCodeInput S n o :=
  fun i => RegisterWindow.cell x (2 * i.val + 1)

private def gateCodeMemory {S n o : ℕ} (x : RegisterCodeInput S n o) : RegisterCodeInput S n o :=
  rawCodeMemory (rawCodeMemory x)

private def rawCodeLimit {S n o : ℕ} (x : RegisterCodeInput S n o) : Register (compilerRegisterWidth S n o) :=
  RegisterWindow.payloadLength (codeLength S n o) x

private def gateCodeLimit {S n o : ℕ} (x : RegisterCodeInput S n o) : Register (compilerRegisterWidth S n o) :=
  RegisterWindow.payloadLength (codeLength S n o) (rawCodeMemory x)

private def outputStart {S n o : ℕ} (x : RegisterCodeInput S n o) : Register (compilerRegisterWidth S n o) :=
  BitVec.ofNat _ (2 * (gateCodeLimit x).toNat + 1)

abbrev RegisterCodeField (S o : ℕ) := (Fin S × Fin 5) ⊕ Fin o

/-- Read the chosen gate field or designated output wire from the padded source code. -/
@[no_expose] def decodeRegisterCode {S n o : ℕ} (x : RegisterCodeInput S n o) :
    RegisterCodeField S o → Register (compilerRegisterWidth S n o)
  | .inl (j, f) => RegisterWindow.decodeField (gateCodeMemory x) (gateCodeLimit x) 0 j.val
      (fun word => (registerGateDecoder.decode word).elim 0 (registerGateField _ f))
  | .inr j => RegisterWindow.decodeField (rawCodeMemory x) (rawCodeLimit x) (outputStart x) j.val
      (fun word => (natDecoder.decode word).elim 0 (BitVec.ofNat _))

theorem compilerCodeLength_fit (S n o : ℕ) :
    codeLength S n o < 2 ^ compilerRegisterWidth S n o := by
  have hBase : 128 * (S + n + o + 1)^2 ≤ 128 * (S + n + o + 2)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  exact ((codeLength_polynomial S n o).trans hBase).trans_lt (compilerRegisterWidth_fit S n o)

private theorem wireFrameLength_le_registerWidth (S n o : ℕ) :
    15 + 4 * wireFrameLength S n ≤ compilerRegisterWidth S n o := by
  have hLog : Nat.log2 (n + S) ≤ Nat.log2 (S + n + o + 2) := Nat.log2_mono_le (by omega)
  unfold wireFrameLength compilerRegisterWidth
  omega

private theorem gateFrame_le_registerWidth {S n o : ℕ} (C : BoundedCircuit S n o)
    (g : Boolean.Op × List ℕ) (hg : g ∈ C.val.code.1) :
    (delimit (Circuit.encGate circuitGateEncoding g)).length ≤ compilerRegisterWidth S n o := by
  obtain ⟨hGates, _, _⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.val.code)).mp (by simp)
  have hCount : C.val.code.1.length ≤ S := by
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize C.val).trans C.property
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  obtain ⟨ha, hw⟩ := hGates.getElem j hj
  have hArity : (C.val.code.1[j]).2.length ≤ 2 := by
    rw [ha]
    cases (C.val.code.1[j]).1 <;> simp
  have hLen : (encList encNat (C.val.code.1[j]).2).length ≤ 2 * wireFrameLength S n :=
    length_encList_le_mul (b := Nat.log2 (n + S) + 1) encNat hArity (fun i hi => by
      have h := hw i hi
      exact length_encNat_le_log2 (j := i) (N := n + S) (by omega))
  have hTag : (circuitGateEncoding (C.val.code.1[j]).1).length = 3 := by
    cases (C.val.code.1[j]).1 <;> rfl
  rw [length_delimit, Circuit.encGate, length_encProd, hTag]
  have hFinal := wireFrameLength_le_registerWidth S n o
  omega

private theorem outputFrame_le_registerWidth {S n o : ℕ} (C : BoundedCircuit S n o)
    (v : ℕ) (hv : v ∈ C.val.code.2) :
    (delimit (encNat v)).length ≤ compilerRegisterWidth S n o := by
  obtain ⟨_, _, hOut⟩ := (Circuit.isSome_ofCode_iff (n := n) (m := o) (code := C.val.code)).mp (by simp)
  have hGates := (gateCount_le_circuitSize C.val).trans C.property
  rw [← Circuit.length_code_fst] at hGates
  have hBound := hOut v hv
  have hLen : (encNat v).length ≤ wireFrameLength S n := by
    have h := length_encNat_le_log2 (j := v) (N := n + S) (by omega)
    unfold wireFrameLength
    omega
  rw [length_delimit]
  have hFinal := wireFrameLength_le_registerWidth S n o
  omega

private theorem input_reads_code {S n o : ℕ} (C : BoundedCircuit S n o) :
    Reads (compilerRegisterInput (compilerRegisterWidth S n o) (def_code C))
      (delimit (circuitWord C.val)) := by
  let m := codeLength S n o
  have hm : (List.ofFn (def_code C)).length = m := List.length_ofFn
  rw [def_code_framed, Cslib.BitString.padWord, List.length_append] at hm
  have hLength : (delimit (circuitWord C.val)).length ≤ m := by omega
  have hAll : Reads (compilerRegisterInput (compilerRegisterWidth S n o) (def_code C))
      (List.ofFn (def_code C)) := by
    refine ⟨by simp, fun i hi => ?_⟩
    have hIn : i < m := by simpa only [List.length_ofFn] using hi
    rw [RegisterWindow.bit_at hIn, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    change (registerBit _ (def_code C ⟨i, hIn⟩) != 0) = def_code C _
    apply Bool.eq_iff_iff.mpr
    exact bne_iff_ne.trans (registerBit_nonzero (by simp [compilerRegisterWidth]) _)
  rw [def_code_framed, Cslib.BitString.padWord] at hAll
  exact hAll.takeLeft

/-- On accepted source codes the bounded reader returns the exact frozen gate and output lists. -/
theorem decodeRegisterCode_value {S n o : ℕ} (C : BoundedCircuit S n o) :
    let x := compilerRegisterInput (compilerRegisterWidth S n o) (def_code C)
    (∀ j f, decodeRegisterCode x (.inl (j, f)) =
      C.val.code.1[j.val]?.elim 0 (registerGateField _ f)) ∧
    (∀ j, decodeRegisterCode x (.inr j) = C.val.code.2[j.val]?.elim 0 (BitVec.ofNat _)) := by
  let width := compilerRegisterWidth S n o
  let m := codeLength S n o
  let x := compilerRegisterInput width (def_code C)
  let gates := encList (Circuit.encGate circuitGateEncoding) C.val.code.1
  let outs := encList encNat C.val.code.2
  let raw := delimit gates ++ outs
  have hRaw : circuitWord C.val = raw := rfl
  have hFit := compilerCodeLength_fit S n o
  have hIn : Reads x (delimit raw) := hRaw ▸ input_reads_code C
  have hRawLen : raw.length < m := by
    have h := hIn.length_le
    rw [length_delimit] at h
    omega
  have hRawMem : Reads (rawCodeMemory x) raw :=
    hIn.undelimit_odd hRawLen.le
  have hGatePrefix : Reads (rawCodeMemory x) (delimit gates) := hRawMem.takeLeft
  have hGateLen : gates.length < m := by
    have h := hGatePrefix.length_le
    rw [length_delimit] at h
    omega
  have hGateMem : Reads (gateCodeMemory x) ([] ++ gates ++ []) := by
    change Reads (fun i : Fin m => RegisterWindow.cell (rawCodeMemory x) (2 * i.val + 1)) (_ ++ _ ++ _)
    simpa only [List.nil_append, List.append_nil] using hGatePrefix.undelimit_odd (m' := m) hGateLen.le
  have hOutMem : Reads (rawCodeMemory x) (delimit gates ++ outs ++ []) := by
    simpa only [List.append_nil] using hRawMem
  have hG : gateCodeLimit x = BitVec.ofNat width ([] ++ gates).length := by
    simpa only [gateCodeLimit, List.nil_append] using RegisterWindow.payloadLength_eq hGatePrefix hGateLen
  have hRawLimit : rawCodeLimit x = BitVec.ofNat width ((delimit gates).length + outs.length) := by
    simpa only [rawCodeLimit, raw, List.length_append] using RegisterWindow.payloadLength_eq hIn hRawLen
  have hStart : outputStart x = BitVec.ofNat width (delimit gates).length := by
    unfold outputStart
    rw [hG, List.nil_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hGateLen.trans hFit), length_delimit]
  constructor
  · intro j f
    change decodeRegisterCode x (.inl (j, f)) = _
    rw [decodeRegisterCode]
    rw [hG, List.nil_append]
    have hField := RegisterWindow.decodeField_value hGateMem hFit
      (gateFrame_le_registerWidth C) j.val
      (fun word => (registerGateDecoder.decode word).elim 0 (registerGateField width f))
    simp only [List.length_nil, Nat.zero_add] at hField
    refine hField.trans ?_
    cases C.val.code.1[j.val]? <;>
      simp only [Option.elim_none, Option.elim_some, Function.comp_apply, PartialDecoder.decode_enc]; rfl
  · intro j
    change decodeRegisterCode x (.inr j) = _
    rw [decodeRegisterCode]
    rw [hRawLimit, hStart]
    have hField := RegisterWindow.decodeField_value hOutMem hFit (outputFrame_le_registerWidth C) j.val
      (fun word => (natDecoder.decode word).elim 0 (BitVec.ofNat width))
    refine hField.trans ?_
    cases C.val.code.2[j.val]? <;>
      simp only [Option.elim_none, Option.elim_some, Function.comp_apply, PartialDecoder.decode_enc]; rfl

def registerCodeWires (S n o : ℕ) : Set (RegisterFn (codeLength S n o) (compilerRegisterWidth S n o)) :=
  Set.range fun field x => decodeRegisterCode x field

/-- Word operations for framing, decoding, and all output fields. -/
def decodeRegisterCodeCost (S n o : ℕ) : ℕ :=
  let m := codeLength S n o
  let width := compilerRegisterWidth S n o
  4 + 6 * m + (5 * S + o) * ((S + o + 1) * (width * (4 * m + 3) + 2))

theorem decodeRegisterCode_synthesis (S n o : ℕ) :
    RegisterSynthesis (inputs (codeLength S n o)) (registerCodeWires S n o)
      (decodeRegisterCodeCost S n o) := by
  let m := codeLength S n o
  let width := compilerRegisterWidth S n o
  let zero : RegisterFn m width := fun _ => 0
  let s : Set (RegisterFn m width) := inputs m ∪ {zero}
  let raw (i : Fin m) (x : RegisterCodeInput S n o) := rawCodeMemory x i
  let gates (i : Fin m) (x : RegisterCodeInput S n o) := gateCodeMemory x i
  have hWidth : 0 < width := by simp [width, compilerRegisterWidth]
  have hInput (i : Fin m) : (fun x => x i) ∈ s := Or.inl ⟨i, rfl⟩
  have hCell (mem : Fin m → RegisterFn m width) (hMem : ∀ i, mem i ∈ s) (j : ℕ) :
      (fun x => RegisterWindow.cell (fun i => mem i x) j) ∈ s := by
    by_cases h : j < m
    · simpa only [RegisterWindow.cell, dite_eq_left h] using hMem ⟨j, h⟩
    · exact (show (fun x => RegisterWindow.cell (fun i => mem i x) j) = zero by
        funext x; simp only [RegisterWindow.cell, dite_eq_right h, zero]) ▸ Or.inr rfl
  have hRaw (i : Fin m) : raw i ∈ s := hCell (fun i x => x i) hInput _
  have hGate (i : Fin m) : gates i ∈ s := hCell raw hRaw _
  let gl (x : RegisterCodeInput S n o) := gateCodeLimit x
  let rl (x : RegisterCodeInput S n o) := rawCodeLimit x
  let os (x : RegisterCodeInput S n o) := outputStart x
  let L := ({gl} ∪ {rl} : Set (RegisterFn m width))
  have hLimits : RegisterSynthesis s L (2 + 6 * m) := by
    have h₁ : RegisterSynthesis s {gl} (1 + 3 * m) :=
      RegisterWindow.payloadLength_synthesis raw hRaw m (Or.inr rfl)
    have h₂ : RegisterSynthesis s {rl} (1 + 3 * m) :=
      RegisterWindow.payloadLength_synthesis (fun i x => x i) hInput m (Or.inr rfl)
    exact (h₁.union h₂).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hStart : RegisterSynthesis (s ∪ L) {os} 1 :=
    RegisterSynthesis.map (f := gl) (Or.inr (Or.inl rfl)) (fun v => BitVec.ofNat width (2 * v.toNat + 1))
  let T := s ∪ (L ∪ {os})
  have hFields : RegisterSynthesis T (registerCodeWires S n o)
      ((5 * S + o) * ((S + o + 1) * (width * (4 * m + 3) + 2))) := by
    have hCard : Fintype.card (RegisterCodeField S o) = 5 * S + o := by
      simp [RegisterCodeField, Nat.mul_comm]
    rw [← hCard]
    apply RegisterSynthesis.family
    intro f
    rcases f with ⟨j, f⟩ | j
    · have h := RegisterWindow.decodeField_synthesis (s := T) hWidth gates
        (fun i => Or.inl (hGate i)) gl zero (Or.inr (Or.inl (Or.inl rfl))) (Or.inl (Or.inr rfl))
        (Or.inl (Or.inr rfl)) j.val (fun word => (registerGateDecoder.decode word).elim 0 (registerGateField _ f))
      exact h.mono Set.Subset.rfl Set.Subset.rfl (Nat.mul_le_mul_right _ (by have := j.isLt; omega))
    · have h := RegisterWindow.decodeField_synthesis (s := T) hWidth raw
        (fun i => Or.inl (hRaw i)) rl os (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
        (Or.inl (Or.inr rfl)) j.val (fun word => (natDecoder.decode word).elim 0 (BitVec.ofNat width))
      exact h.mono Set.Subset.rfl Set.Subset.rfl (Nat.mul_le_mul_right _ (by have := j.isLt; omega))
  exact ((RegisterSynthesis.const (s := inputs m) (0 : Register width)).trans
    ((hLimits.comp hStart).trans hFields)).mono Set.Subset.rfl Set.Subset.rfl (by dsimp only [decodeRegisterCodeCost, m, width]; omega)

end Obfuscation.Universal

end
