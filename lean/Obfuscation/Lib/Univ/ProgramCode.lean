module

public import Obfuscation.Lib.Univ.AssemblyTime
public import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem codeWord_length_bound {S n o : ℕ} (C : BoundedCircuit S n o) :
    (circuitWord C.val).length ≤ codeWordBound S n o := by
  obtain ⟨hGates, hOutputs, hOutWires⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.val.code)).mp (by simp)
  have hCount : C.val.code.1.length ≤ S := by
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize C.val).trans C.property
  let b := Nat.log2 (n + S) + 1
  let w := 2 * b + 1
  have hArity (g : Boolean.Op × List ℕ) (hg : g ∈ C.val.code.1) :
      g.2.length ≤ 2 ∧ ∀ i ∈ g.2, i ≤ n + S := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    obtain ⟨ha, hw⟩ := hGates.getElem j hj
    refine ⟨ha.trans_le ?_, fun i hi => ?_⟩
    · cases (C.val.code.1[j]).1 <;> simp
    · have h := hw i hi
      omega
  have hGateSize (g : Boolean.Op × List ℕ) (hg : g ∈ C.val.code.1) :
      (Circuit.encGate circuitGateEncoding g).length ≤ 7 + 2 * w := by
    obtain ⟨ha, hw⟩ := hArity g hg
    have hArgs : (encList encNat g.2).length ≤ 2 * w :=
      length_encList_le_mul encNat ha fun i hi => length_encNat_le_log2 (hw i hi)
    have hTag : (circuitGateEncoding g.1).length = 3 := by cases g.1 <;> rfl
    rw [Circuit.encGate, Cslib.Encoding.length_encProd, hTag]
    omega
  have hEncGates := length_encList_le_mul (Circuit.encGate circuitGateEncoding) hCount hGateSize
  have hEncOutputs : (encList encNat C.val.code.2).length ≤ o * w :=
    length_encList_le_mul encNat hOutputs.le fun i hi => length_encNat_le_log2 (by
      have h := hOutWires i hi
      omega)
  rw [circuitWord, Circuit.encCode, Cslib.Encoding.length_encProd]
  change _ ≤ 2 * (S * (2 * (7 + 2 * w) + 1)) + 1 + o * w
  omega

theorem def_code_framed {S n o : ℕ} (C : BoundedCircuit S n o) :
    List.ofFn (def_code C) = Cslib.BitString.padWord (codeWordBound S n o) (circuitWord C.val) := by
  change List.ofFn (Cslib.BitString.ofList (codeLength S n o)
    (Cslib.BitString.padWord (codeWordBound S n o) (circuitWord C.val))) = _
  exact Cslib.BitString.ofFn_ofList (Cslib.BitString.length_padWord (codeWord_length_bound C))

theorem def_code_unframe {S n o : ℕ} (C : BoundedCircuit S n o) :
    Cslib.Encoding.undelimit (List.ofFn (def_code C)) = circuitWord C.val := by
  rw [def_code_framed, Cslib.BitString.padWord, Cslib.Encoding.undelimit_delimit_append]

private def readGateTag (word : List Bool) : Boolean.Op :=
  if word = [false, true, false] then .not
  else if word = [true, false, false] then .and
  else if word = [true, true, false] then .or
  else .const (word.getD 2 false)

private theorem readGateTag_polyTime :
    ComputableInPolyTime readGateTag encBits circuitGateEncoding := by
  let hRead := bitsGetDWithInput (id' (encIn := encBits)) (const 2) false
  have hConst : ComputableInPolyTime Boolean.Op.const encBool circuitGateEncoding := of_finite _
  exact ite_decide (id'.decide_eq' (const [false, true, false])) (const Boolean.Op.not)
    (ite_decide (id'.decide_eq' (const [true, false, false])) (const Boolean.Op.and)
      (ite_decide (id'.decide_eq' (const [true, true, false])) (const Boolean.Op.or) (hConst.comp hRead)))

@[no_expose] def gateTagDecoder : PartialDecoder circuitGateEncoding :=
  PartialDecoder.checked (fun word => some (readGateTag word))
    (by
      intro op
      cases op with
      | const bit => cases bit <;> decide
      | not => decide
      | and => decide
      | or => decide)
    ((optionSome circuitGateEncoding).comp readGateTag_polyTime)

def readProgramCode (word : List Bool) : Option CircuitCode :=
  (Circuit.partialDecoderCode gateTagDecoder).decode (Cslib.Encoding.undelimit word)

theorem readProgramCode_polyTime : ComputableInPolyTime readProgramCode encBits
    (encSilentOption (Circuit.encCode circuitGateEncoding)) :=
  (Circuit.partialDecoderCode gateTagDecoder).computable.comp undelimit

theorem readProgramCode_def_code {S n o : ℕ} (C : BoundedCircuit S n o) :
    readProgramCode (List.ofFn (def_code C)) = some C.val.code := by
  rw [readProgramCode, def_code_unframe, circuitWord, PartialDecoder.decode_enc]

abbrev encUnaryProgramCode : CircuitCode ↪ List Bool :=
  encProd (encList encAssemblyGate) (encList encUnary)

private theorem clampedWire_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2) (encProd encUnary encNat) encUnary := by
  let hCap := fst encUnary encNat
  let hCapBinary := unary_to_binary.comp hCap
  let hWire := snd encUnary encNat
  have hMin : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encProd encUnary encNat) encNat := by
    simpa only [Nat.min_def, Function.comp_def, decide_eq_true_eq] using
      ite' (binary_le.comp (hCapBinary.prod hWire)) hCapBinary hWire
  exact binary_to_unary_bounded hMin hCap fun _ => Nat.min_le_left _ _

/-- Read wire numbers in unary only after bounding each number by the public wire cap. -/
def clampProgramCode (cap : ℕ) (code : CircuitCode) : CircuitCode :=
  relabelCode (min cap) code

theorem clampProgramCode_polyTime : ComputableInPolyTime (fun p : ℕ × CircuitCode =>
    clampProgramCode p.1 p.2) (encProd encUnary (Circuit.encCode circuitGateEncoding))
    encUnaryProgramCode := by
  let eGate := Circuit.encGate circuitGateEncoding
  let eCode := Circuit.encCode circuitGateEncoding
  let hCap := fst encUnary eCode
  let hCode := snd encUnary eCode
  have hGate : ComputableInPolyTime
      (fun p : ℕ × (Boolean.Op × List ℕ) => (p.2.1, p.2.2.map (min p.1)))
      (encProd encUnary eGate) encAssemblyGate :=
    let h := snd encUnary eGate
    h.fst'.prod (mapWith clampedWire_polyTime (fst encUnary eGate) h.snd')
  exact (mapWith hGate hCap hCode.fst').prod (mapWith clampedWire_polyTime hCap hCode.snd')

theorem clampProgramCode_code {S n o : ℕ} (C : BoundedCircuit S n o) :
    clampProgramCode (n + S) C.val.code = C.val.code := by
  obtain ⟨hGates, _, hOutWires⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.val.code)).mp (by simp)
  have hCount := (gateCount_le_circuitSize C.val).trans C.property
  rw [← Circuit.length_code_fst] at hCount
  unfold clampProgramCode relabelCode
  apply Prod.ext
  · conv => rhs; rw [← List.map_id C.val.code.1]
    apply List.map_congr_left
    intro gate hg
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    simp only [id]
    congr 1
    change (List.map (min (n + S)) (C.val.code.1[k]).2) = (C.val.code.1[k]).2
    conv => rhs; rw [← List.map_id (C.val.code.1[k]).2]
    apply List.map_congr_left
    intro j hj
    have h := (hGates.getElem k hk).2 j hj
    exact Nat.min_eq_right (by omega)
  · conv => rhs; rw [← List.map_id C.val.code.2]
    apply List.map_congr_left
    intro j hj
    have h := hOutWires j hj
    exact Nat.min_eq_right (by omega)

end Obfuscation.Universal

end
