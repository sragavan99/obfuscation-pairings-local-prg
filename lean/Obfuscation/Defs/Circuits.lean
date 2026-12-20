module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding

@[expose] public section

namespace Obfuscation

open Cslib.Circuits
open Turing.MultiTapeTM

/-- `def:bits` is the space of fixed-length binary words. -/
abbrev def_bits (n : ℕ) := Cslib.BitString n

/-- Join two words in order. -/
abbrev bitsAppend {n m : ℕ} (x : def_bits n) (y : def_bits m) : def_bits (n + m) :=
  Fin.append x y

/-- Read the first field of a joined word. -/
abbrev bitsLeft {n m : ℕ} (x : def_bits (n + m)) : def_bits n :=
  fun i => x (Fin.castAdd m i)

/-- Read the second field of a joined word. -/
abbrev bitsRight {n m : ℕ} (x : def_bits (n + m)) : def_bits m :=
  fun i => x (Fin.natAdd n i)

/-- `def:circuit` uses the De Morgan basis with constants. -/
abbrev def_circuit (n o : ℕ) := Circuit Boolean.signature n o

/-- Size counts input ports, including unused ones, output ports, gates and incoming
wire incidences at both gates and output ports. -/
def circuitSize {n o : ℕ} (C : def_circuit n o) : ℕ :=
  n + o + C.size + o + C.code.1.foldl (fun count gate => count + gate.2.length) 0

theorem gateCount_le_circuitSize {n o : ℕ} (C : def_circuit n o) :
    C.size ≤ circuitSize C := by
  unfold circuitSize
  omega

theorem ports_le_circuitSize {n o : ℕ} (C : def_circuit n o) :
    n + o ≤ circuitSize C := by
  unfold circuitSize
  omega

private theorem wireIncidences_le (gates : List (Boolean.Op × List ℕ)) (start : ℕ)
    (bounded : ∀ gate ∈ gates, gate.2.length ≤ 2) :
    gates.foldl (fun count gate => count + gate.2.length) start ≤ start + 2 * gates.length := by
  induction gates generalizing start with
  | nil => simp
  | cons gate rest ih =>
    have first := bounded gate List.mem_cons_self
    have tail := ih (start + gate.2.length) (fun g hg => bounded g (List.mem_cons_of_mem _ hg))
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- Each De Morgan gate has no more than two incoming wire incidences. -/
theorem circuitSize_le_of_gateCount {n o g : ℕ} (C : def_circuit n o) (hg : C.size ≤ g) :
    circuitSize C ≤ n + 2 * o + 3 * g := by
  obtain ⟨valid, _, _⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.code)).mp (by simp)
  have incidences := wireIncidences_le C.code.1 0 (fun gate hgate => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgate
    obtain ⟨arity, _⟩ := valid.getElem i hi
    rw [arity]
    cases C.code.1[i].1 <;> simp)
  rw [Circuit.length_code_fst] at incidences
  unfold circuitSize
  exact (Nat.add_le_add_left incidences _).trans (by omega)

/-- Evaluate a Boolean circuit in the De Morgan interpretation. -/
abbrev evalCircuit {n o : ℕ} (C : def_circuit n o) : def_bits n → def_bits o :=
  C.eval Boolean.interpretation

/-- The one-gate circuit returning a constant bit. -/
def constBitCircuit (n : ℕ) (b : Bool) : def_circuit n 1 :=
  ⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩

/-- Circuits whose size is at most the public cap. -/
abbrev BoundedCircuit (s n o : ℕ) := { C : def_circuit n o // circuitSize C ≤ s }

/-- Three-bit tags for the five operation symbols. -/
def circuitGateTag : Boolean.Op → List Bool
  | .const b => [false, false, b]
  | .not => [false, true, false]
  | .and => [true, false, false]
  | .or => [true, true, false]

/-- Injective operation encoding used by the circuit codec. -/
def circuitGateEncoding : Boolean.Op ↪ List Bool :=
  ⟨circuitGateTag, by
    intro a b h
    cases a <;> cases b <;> simp_all [circuitGateTag]⟩

/-- The unpadded cslib gate and output list, for machines printing circuit descriptions. -/
def circuitWord {n o : ℕ} (C : def_circuit n o) : List Bool :=
  Circuit.encCode circuitGateEncoding C.code

/-- Maximal length of a framed binary wire number for a circuit at the cap. -/
def wireFrameLength (s n : ℕ) : ℕ := 2 * (Nat.log2 (n + s) + 1) + 1

/-- Cap on cslib-frontier's binary gate list and designated output list. -/
def codeWordBound (s n o : ℕ) : ℕ :=
  let w := wireFrameLength s n
  2 * (s * (2 * (7 + 2 * w) + 1)) + 1 + o * w

/-- Length of the framed circuit code including zero padding. -/
def codeLength (s n o : ℕ) : ℕ := 2 * codeWordBound s n o + 1

private theorem encList_length_le {α : Type} (enc : α ↪ List Bool) (xs : List α)
    (w : ℕ) (h : ∀ a ∈ xs, 2 * (enc a).length + 1 ≤ w) :
    (encList enc xs).length ≤ xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    rw [encList_cons, List.length_append, Cslib.Encoding.length_delimit, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem gateEncoding_length (op : Boolean.Op) : (circuitGateEncoding op).length = 3 := by
  cases op <;> rfl

private theorem encGate_length_le {s n j : ℕ} {g : Boolean.Op × List ℕ}
    (hj : j ≤ s) (ha : g.2.length = Boolean.signature.Arity g.1)
    (hw : ∀ i ∈ g.2, i < n + j) :
    (Circuit.encGate circuitGateEncoding g).length ≤ 7 + 2 * wireFrameLength s n := by
  have ha' : g.2.length ≤ 2 := ha.trans_le (by cases g.1 <;> simp)
  have hlen : (encList encNat g.2).length ≤ g.2.length * wireFrameLength s n :=
    encList_length_le _ _ _ fun i hi => by
      have h := length_encNat_le_log2 (j := i) (N := n + s) (by have := hw i hi; omega)
      unfold wireFrameLength
      omega
  rw [Circuit.encGate, Cslib.Encoding.length_encProd, gateEncoding_length]
  calc
    2 * 3 + 1 + (encList encNat g.2).length
        ≤ 7 + g.2.length * wireFrameLength s n := Nat.add_le_add_left hlen 7
    _ ≤ 7 + 2 * wireFrameLength s n := Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') _

private theorem codeWord_length_le {s n o : ℕ} (C : BoundedCircuit s n o) :
    (Circuit.encCode circuitGateEncoding C.val.code).length ≤ codeWordBound s n o := by
  obtain ⟨hg, ho, hw⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.val.code)).mp (by simp)
  have hs : C.val.code.1.length ≤ s := by
    rw [Circuit.length_code_fst]
    exact (gateCount_le_circuitSize C.val).trans C.property
  let w := wireFrameLength s n
  have gates : (encList (Circuit.encGate circuitGateEncoding) C.val.code.1).length ≤
      s * (2 * (7 + 2 * w) + 1) :=
    (encList_length_le _ _ _ (fun g hmem => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨ha, hwire⟩ := hg.getElem j hj
      have h := encGate_length_le (s := s) (n := n) (j := j) (by omega) ha
        (fun i hi => by simpa using hwire i hi)
      change _ ≤ 2 * (7 + 2 * wireFrameLength s n) + 1
      omega)).trans (Nat.mul_le_mul_right _ hs)
  have outputs : (encList encNat C.val.code.2).length ≤ o * w := by
    calc
      (encList encNat C.val.code.2).length ≤ C.val.code.2.length * w :=
        encList_length_le _ _ _ fun i hi => by
          have h := length_encNat_le_log2 (j := i) (N := n + s) (by have := hw i hi; omega)
          change _ ≤ wireFrameLength s n
          unfold wireFrameLength
          omega
      _ = o * w := congrArg (· * w) ho
  rw [Circuit.encCode, Cslib.Encoding.length_encProd]
  change _ ≤ 2 * (s * (2 * (7 + 2 * w) + 1)) + 1 + o * w
  omega

/-- `def:code` pads the injective cslib code to one length for each public circuit shape. -/
def def_code {s n o : ℕ} (C : BoundedCircuit s n o) : def_bits (codeLength s n o) :=
  Cslib.BitString.ofList _
    (Cslib.BitString.padWord (codeWordBound s n o) (Circuit.encCode circuitGateEncoding C.val.code))

theorem code_injective {s n o : ℕ} :
    Function.Injective (def_code (s := s) (n := n) (o := o)) := by
  intro a b h
  apply Subtype.ext
  apply Circuit.code_injective
  exact (Circuit.encCode circuitGateEncoding).injective
    (Cslib.BitString.word_eq_of_paddedBits_eq (codeWord_length_le a) (codeWord_length_le b) h)

/-- Circuit descriptions have a quadratic length bound in the public shape. -/
theorem codeLength_polynomial (s n o : ℕ) : codeLength s n o ≤ 128 * (s + n + o + 1)^2 := by
  have hlog := Nat.log2_le_self (n + s)
  unfold codeLength codeWordBound wireFrameLength
  nlinarith

end Obfuscation

end
