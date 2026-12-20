module

public import Obfuscation.Defs.Compiler.Generator
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Foundations.Data.BitString.Block

/-! Gate-list operations, the two-slot wrapper and the puncturable compiler tape. -/

@[expose] public section

namespace Obfuscation
namespace Compiler

open Cslib.Circuits

/-- The consecutive input wires starting at an offset. -/
def inputs {n m : ℕ} (offset : ℕ) (fit : offset + m ≤ n) : def_circuit n m :=
  .wiring Boolean.signature fun j => ⟨offset + j.val, by
    have := j.isLt
    omega⟩

/-- A literal word, with one constant gate at each output position. -/
def literal {n o : ℕ} (word : def_bits o) : def_circuit n o :=
  Circuit.pi fun j => constBitCircuit n (word j)

/-- A fixed-length word with zeros appended or excess bits discarded. -/
def resize {n out : ℕ} (word : def_bits n) : def_bits out :=
  fun j => if h : j.val < n then word ⟨j.val, h⟩ else false

/-- The circuit for copying a prefix or appending zeros. -/
def resizeCircuit (n out : ℕ) : def_circuit n out :=
  if h : out ≤ n then inputs 0 (by omega)
  else
    let source : def_circuit n (n + 1) :=
      (Circuit.id Boolean.signature n).append (literal (fun _ => false))
    source.comapOutputs fun j =>
      if h' : j.val < n then ⟨j.val, by omega⟩ else Fin.last n

/-- Fix the prefix of a circuit's inputs to a literal word. -/
def fixPrefix {p n o : ℕ} (circuit : def_circuit (p + n) o)
    (prefixBits : def_bits p) : def_circuit n o :=
  circuit.comp ((literal prefixBits).append (Circuit.id Boolean.signature n))

/-- Wordwise XOR on two consecutive input words. -/
def xorCircuit (w : ℕ) : def_circuit (w + w) w :=
  Circuit.pi fun i =>
    ((Formula.input (Fin.castAdd w i)).xor (Formula.input (Fin.natAdd w i))).toCircuit

/-- Select the second circuit's value if the control is true. -/
def select {n w : ℕ} (control : def_circuit n 1) (left right : def_circuit n w) :
    def_circuit n w :=
  (Boolean.muxCircuit w).comp (control.append (right.append left))

/-- The compiler uses the generator's public wiring sampler and binary tree step. -/
abbrev Generator := def_gen

/-- Use the given generator at every tree node, without a sampled public description. -/
abbrev Generator.unindexed {k : ℕ} (g : def_prg k) : Generator k := def_gen.unindexed g

/-- Specialize a tree step to a fixed public wiring. -/
def Generator.fixedStep {k : ℕ} (g : Generator k) (wiring : def_bits g.wiringWidth) :
    def_circuit k (2 * k) :=
  fixPrefix g.step wiring

/-- The height needed to produce at least the requested number of bits. -/
def expandHeight (k out : ℕ) : ℕ :=
  Nat.clog 2 ((out + (k - 1)) / k)

/-- Expand to every leaf at a fixed height, with the left subtree first. -/
def expandFull {k : ℕ} (step : def_circuit k (2 * k)) :
    (height : ℕ) → def_circuit k (2 ^ height * k)
  | 0 => (Circuit.id Boolean.signature k).comapOutputs (Fin.cast (by simp))
  | height + 1 =>
    let subtree := expandFull step height
    let left := subtree.mapInputs fun j => ⟨j.val, by
      have := j.isLt
      omega⟩
    let right := subtree.mapInputs fun j => ⟨k + j.val, by
      have := j.isLt
      omega⟩
    ((left.append right).comp step).comapOutputs (Fin.cast (by
      rw [pow_succ, Nat.mul_comm (2 ^ height) 2, Nat.two_mul, Nat.add_mul]))

/-- The circuit `Expand` with a fixed public wiring and the requested truncation. -/
def expandCircuit {k : ℕ} (g : Generator k) (wiring : def_bits g.wiringWidth) (out : ℕ) :
    def_circuit k out :=
  (resizeCircuit _ out).comp (expandFull (g.fixedStep wiring) (expandHeight k out))

/-- The expanded tape, in lexicographic leaf order. -/
def expand {k : ℕ} (g : Generator k) (wiring : def_bits g.wiringWidth) (out : ℕ)
    (seed : def_bits k) : def_bits out :=
  evalCircuit (expandCircuit g wiring out) seed

/-- One encrypted universal program and its public wiring. -/
structure ProgramSlot (wiringWidth P : ℕ) where
  wiring : def_bits wiringWidth
  ciphertext : def_bits P

/-- The one-time encryption of a program under its independent secret seed. -/
def ProgramSlot.make {k P : ℕ} (g : Generator k) (wiring : def_bits g.wiringWidth)
    (seed : def_bits k) (program : def_bits P) : ProgramSlot g.wiringWidth P :=
  let pad := expand g wiring P seed
  ⟨wiring, fun j => program j ^^ pad j⟩

/-- The joint-issuance function for a level. Both encrypted slots are literals and their seeds
are supplied by the message. The last input bit chooses the decrypted program. -/
def wrapper {k P i o : ℕ} (g : Generator k) (univ : def_circuit (P + i) o)
    (slots : Bool → ProgramSlot g.wiringWidth P) : def_circuit (i + (k + 1)) o :=
  let seed : def_circuit (i + (k + 1)) k := inputs i (by omega)
  let slot : def_circuit (i + (k + 1)) 1 := inputs (i + k) (by omega)
  let data : def_circuit (i + (k + 1)) i := inputs 0 (by omega)
  let decrypt (b : Bool) :=
    let entry := slots b
    (xorCircuit P).comp ((literal entry.ciphertext).append
      ((expandCircuit g entry.wiring P).comp seed))
  univ.comp ((select slot (decrypt false) (decrypt true)).append data)

/-- The on-tape format is a mode, the hole, and one seed and wiring pair at each of the
(i+1) depths. At depth zero the seed field is the root. The remaining seed fields are
the siblings of the path. -/
structure TapeKey (k w i : ℕ) where
  punctured : Bool
  hole : def_bits i
  root : def_bits k
  siblings : Fin i → def_bits k
  wirings : Fin (i + 1) → def_bits w

/-- Ordinary mode has empty hole and sibling fields. -/
def TapeKey.regular {k w i : ℕ} (root : def_bits k) (wirings : Fin (i + 1) → def_bits w) :
    TapeKey k w i :=
  ⟨false, fun _ => false, root, fun _ _ => false, wirings⟩

/-- The tape-key wire format, of the same length in the two modes. -/
def TapeKey.encode {k w i : ℕ} (key : TapeKey k w i) :
    def_bits (1 + i + (i + 1) * (k + w)) :=
  let blocks (depth : Fin (i + 1)) : def_bits (k + w) :=
    bitsAppend (Fin.cases key.root key.siblings depth) (key.wirings depth)
  bitsAppend (bitsAppend (fun _ : Fin 1 => key.punctured) key.hole)
    (Cslib.BitString.blocksEquiv.symm blocks)

/-- Read a tape key by its fixed shape. -/
def TapeKey.decode {k w i : ℕ} (word : def_bits (1 + i + (i + 1) * (k + w))) :
    TapeKey k w i :=
  let header : def_bits (1 + i) := bitsLeft word
  let payload : def_bits ((i + 1) * (k + w)) := bitsRight word
  let block : Fin (i + 1) → def_bits (k + w) := Cslib.BitString.block payload
  { punctured := (bitsLeft (n := 1) (m := i) header) 0
    hole := bitsRight (n := 1) header
    root := bitsLeft (block 0)
    siblings := fun j => bitsLeft (block j.succ)
    wirings := fun j => bitsRight (block j) }

@[simp] theorem left_append {a b : ℕ} (x : def_bits a) (y : def_bits b) :
    bitsLeft (bitsAppend x y) = x :=
  funext fun j => Fin.append_left x y j

@[simp] theorem right_append {a b : ℕ} (x : def_bits a) (y : def_bits b) :
    bitsRight (bitsAppend x y) = y :=
  funext fun j => Fin.append_right x y j

@[simp] theorem TapeKey.decode_encode {k w i : ℕ} (key : TapeKey k w i) :
    TapeKey.decode key.encode = key := by
  have unblock (words : Fin (i + 1) → def_bits (k + w)) (depth : Fin (i + 1)) :
      Cslib.BitString.block (Cslib.BitString.blocksEquiv.symm words) depth = words depth :=
    congrFun (Cslib.BitString.block_blocksEquiv_symm words) depth
  cases key
  simp only [TapeKey.decode, TapeKey.encode, bitsLeft, bitsAppend, Fin.append_left]
  simp only [left_append, right_append, unblock, Fin.cases_zero, Fin.cases_succ]

/-- The tape-key format preserves every key field. -/
theorem TapeKey.encode_injective {k w i : ℕ} :
    Function.Injective (@TapeKey.encode k w i) :=
  Function.LeftInverse.injective TapeKey.decode_encode

/-- The selected half of the output of a binary tree step. -/
def child {k : ℕ} (both : def_bits (2 * k)) (b : Bool) : def_bits k :=
  Cslib.BitString.block both (finTwoEquiv.symm b)

/-- Record the siblings at the hole of an ordinary key and delete the root. -/
def TapeKey.puncture {k i : ℕ} (g : Generator k) (key : TapeKey k g.wiringWidth i)
    (hole : def_bits i) (_ordinary : key.punctured = false) : TapeKey k g.wiringWidth i :=
  let (_, siblings) := Fin.foldl i (fun state j =>
    let both := evalCircuit (g.fixedStep (key.wirings j.castSucc)) state.1
    (child both (hole j), Function.update state.2 j (child both (!(hole j)))))
    (key.root, fun _ _ => false)
  ⟨true, hole, fun _ => false, siblings, key.wirings⟩

/-- One step on the input, current seed and prefix flag. In punctured mode the first difference
with the hole swaps in the saved sibling. -/
def TapeKey.stepCircuit {k i : ℕ} (g : Generator k) (key : TapeKey k g.wiringWidth i)
    (j : Fin i) : def_circuit (i + (k + 1)) (i + (k + 1)) :=
  let pos : Fin (i + (k + 1)) := ⟨j.val, by
    have := j.isLt
    omega⟩
  let inputBit : Formula Boolean.signature (i + (k + 1)) := .input pos
  let prefixFlag : Formula Boolean.signature (i + (k + 1)) :=
    .input ⟨i + k, by omega⟩
  let differs := if key.hole j then inputBit.not else inputBit
  let firstDifference := (prefixFlag.and differs).toCircuit
  let stillEqual := (prefixFlag.and differs.not).toCircuit
  let seed : def_circuit (i + (k + 1)) k := inputs i (by omega)
  let pair := (g.fixedStep (key.wirings j.castSucc)).comp seed
  let chooseChild : def_circuit (1 + 2 * k) k :=
    (Boolean.muxCircuit k).comp ((inputs 0 (by omega)).append
      ((inputs (1 + k) (by omega)).append (inputs 1 (by omega))))
  let next := chooseChild.comp (inputBit.toCircuit.append pair)
  let newSeed := select firstDifference next (literal (key.siblings j))
  (inputs 0 (by omega)).append (newSeed.append stillEqual)

/-- The one-path circuit for the encryption tape. At a punctured point the final output is zero. -/
def TapeKey.circuit {k i : ℕ} (g : Generator k) (key : TapeKey k g.wiringWidth i)
    (R : ℕ) : def_circuit i R :=
  let init : def_circuit i (i + (k + 1)) :=
    (Circuit.id Boolean.signature i).append
      ((literal key.root).append (literal fun _ => key.punctured))
  let path := Fin.foldl i (fun acc j => (key.stepCircuit g j).comp acc) init
  let last := (expandCircuit g (key.wirings (Fin.last i)) R).comp (inputs i (by omega))
  let prefixFlag : def_circuit (i + (k + 1)) 1 := inputs (i + k) (by omega)
  (select prefixFlag last (literal fun _ => false)).comp path

end Compiler
end Obfuscation

end
