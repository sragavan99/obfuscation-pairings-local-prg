module

public import Obfuscation.Defs.Compiler.Parameters
public import Obfuscation.Defs.Compiler.Circuits
public import Obfuscation.Defs.FE
public import Obfuscation.Defs.IO
public import Obfuscation.Defs.UnivConstruction

/-! The fixed-width FE-to-iO compiler. -/

@[expose] public section

namespace Obfuscation
namespace Compiler

open Cslib.Circuits

/-- The primitives at the shapes used by a compiler request. -/
structure Input (d : CompilerDimensions) (n o : ℕ) where
  generator : Generator d.d
  fe : FEFamily
  universal : (i : ℕ) → def_univ d.S i (d.levelOutput n o i) d.P

/-- The single-key FE instance for a level. -/
abbrev Input.feAt {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) :=
  I.fe d.mu (d.messageWidth i) d.T (d.levelOutput n o i)

/-- Take a field at its fixed offset, extending by zeros if the word is too short. -/
def field {n w : ℕ} (word : def_bits n) (offset : ℕ) : def_bits w :=
  fun j => if h : offset + j.val < n then word ⟨offset + j.val, h⟩ else false

/-- An independent coin tape for one joint-issuance call and all the level's randomness. -/
structure LevelCoins (k w i joint : ℕ) where
  slotSecret : Bool → def_bits k
  slotWiring : Bool → def_bits w
  selectedSlot : Bool
  root : def_bits k
  treeWirings : Fin (i + 1) → def_bits w
  jointTape : def_bits joint

/-- The length of the coins for two program slots, a selector, the tape tree and Joint. -/
def LevelCoins.width (k w i joint : ℕ) : ℕ :=
  2 * (k + w) + 1 + k + (i + 1) * w + joint

/-- Parse independent slices of the level coin tape in the public shape. -/
def LevelCoins.parse {k w i joint : ℕ} (word : def_bits (LevelCoins.width k w i joint)) :
    LevelCoins k w i joint :=
  let slotOffset (b : Bool) := if b then k + w else 0
  let pick := 2 * (k + w)
  let wiringStart := pick + 1 + k
  { slotSecret := fun b => field word (slotOffset b)
    slotWiring := fun b => field word (slotOffset b + k)
    selectedSlot := (field (w := 1) word pick) 0
    root := field word (pick + 1)
    treeWirings := fun j => field word (wiringStart + j.val * w)
    jointTape := field word (wiringStart + (i + 1) * w) }

/-- Encrypt each program with its own wiring and seed from the level's tape. -/
def LevelCoins.programSlots {k i joint P : ℕ} (g : Generator k)
    (coins : LevelCoins k g.sampleWiring.coins i joint) (programs : Bool → def_bits P) :
    Bool → ProgramSlot g.wiringWidth P :=
  fun b => ProgramSlot.make g (g.sampleWiring.run Fin.elim0 (coins.slotWiring b))
    (coins.slotSecret b) (programs b)

/-- The public key is padded to the ciphertext width, and the chosen slot secret is retained. -/
structure EncryptionKey (d : CompilerDimensions) (w i : ℕ) where
  publicKey : def_bits d.R
  tape : TapeKey d.d w i
  seed : def_bits d.d
  slot : Bool

/-- The fixed-width public encryption key, in its test encoding. -/
def EncryptionKey.encode {d : CompilerDimensions} {w i : ℕ} (key : EncryptionKey d w i) :
    def_bits (d.R + ((1 + i + (i + 1) * (d.d + w)) + (d.d + 1))) :=
  bitsAppend key.publicKey (bitsAppend key.tape.encode
    (bitsAppend key.seed (fun _ : Fin 1 => key.slot)))

/-- Read a public encryption key by its fixed field widths. -/
def EncryptionKey.decode {d : CompilerDimensions} {w i : ℕ}
    (word : def_bits (d.R + ((1 + i + (i + 1) * (d.d + w)) + (d.d + 1)))) :
    EncryptionKey d w i :=
  let tail : def_bits ((1 + i + (i + 1) * (d.d + w)) + (d.d + 1)) := bitsRight word
  let tape := TapeKey.decode (bitsLeft tail)
  let seedAndSlot : def_bits (d.d + 1) := bitsRight tail
  ⟨bitsLeft word, tape, bitsLeft seedAndSlot, (bitsRight seedAndSlot) 0⟩

@[simp] theorem EncryptionKey.decode_encode {d : CompilerDimensions} {w i : ℕ}
    (key : EncryptionKey d w i) : EncryptionKey.decode key.encode = key := by
  cases key
  simp only [EncryptionKey.decode, EncryptionKey.encode, left_append, right_append,
    TapeKey.decode_encode, bitsRight, bitsAppend, Fin.append_right]

/-- The public encryption key's test encoding preserves every field. -/
theorem EncryptionKey.encode_injective {d : CompilerDimensions} {w i : ℕ} :
    Function.Injective (@EncryptionKey.encode d w i) :=
  Function.LeftInverse.injective EncryptionKey.decode_encode

/-- Store the punctured tape in the same key format. -/
def EncryptionKey.puncture {d : CompilerDimensions} {i : ℕ} (G : Generator d.d)
    (key : EncryptionKey d G.wiringWidth i) (hole : def_bits i) (ordinary : key.tape.punctured = false) :
    EncryptionKey d G.wiringWidth i :=
  { key with tape := key.tape.puncture G hole ordinary }

/-- The FE message is the data, the chosen seed and the slot bit. -/
def EncryptionKey.message {d : CompilerDimensions} {w i : ℕ} (key : EncryptionKey d w i)
    (data : def_bits i) : def_bits (d.messageWidth i) :=
  bitsAppend data (bitsAppend key.seed (fun _ : Fin 1 => key.slot))

/-- Deterministic puncturable encryption with the tape obtained from the tree at the data point. -/
def penc {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i) (data : def_bits i) : def_bits d.R :=
  let E := I.feAt i
  let coins := resize (evalCircuit (key.tape.circuit I.generator d.R) data)
  resize (FEEnc E (resize key.publicKey) (key.message data) coins)

/-- The public compiler for `penc` uses the FE's supplied compiled encryption circuit. -/
def compilePEnc {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i) : def_circuit i d.R :=
  let E := I.feAt i
  let suffix : def_bits (d.d + 1) := bitsAppend key.seed (fun _ : Fin 1 => key.slot)
  let message := (Circuit.id Boolean.signature i).append (literal suffix)
  let tape := (resizeCircuit d.R E.enc.coins).comp (key.tape.circuit I.generator d.R)
  let enc := E.compileEnc (resize key.publicKey)
  (resizeCircuit E.ctLen d.R).comp (enc.comp (message.append tape))

/-- The level evaluator receives the redundant public key, the key length and the raw FE key. -/
def paddedSecret {d : CompilerDimensions} {keyWidth : ℕ} (pk : def_bits d.R)
    (key : def_bits keyWidth) : def_bits d.secretWidth :=
  let keyLength : def_bits d.secretLengthWidth := fun j => keyWidth.testBit j.val
  resize (bitsAppend pk (bitsAppend keyLength key))

/-- Decode the raw functional key if the length field agrees with the public scheme shape. -/
def readSecret {d : CompilerDimensions} (keyWidth : ℕ) (word : def_bits d.secretWidth) :
    Option (def_bits keyWidth) :=
  let storedLength : def_bits d.secretLengthWidth := field word d.R
  let validLength := Fin.foldl d.secretLengthWidth
    (fun ok j => ok && (storedLength j == keyWidth.testBit j.val)) true
  let payloadEnd := d.R + d.secretLengthWidth + keyWidth
  let validPadding := Fin.foldl (d.secretWidth - payloadEnd)
    (fun ok j => ok && !(field (w := d.secretWidth - payloadEnd) word payloadEnd j)) true
  if keyWidth ≤ d.secretKeyCap ∧ payloadEnd ≤ d.secretWidth then
    if validLength && validPadding then some (field word (d.R + d.secretLengthWidth))
    else none
  else none

/-- The conditions for the compiler's literal fixed-length format. -/
def Input.levelFits {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) : Prop :=
  let E := I.feAt i
  E.pkLen ≤ d.R ∧ E.ctLen ≤ d.R ∧ E.enc.coins ≤ d.R ∧
  E.keyLen ≤ d.secretKeyCap ∧ d.R + d.secretLengthWidth + E.keyLen ≤ d.secretWidth

/-- One level of key generation, accepting one encrypted program for each slot. Honest
obfuscation passes the same program twice. Joint uses a single wrapper circuit. -/
def issueLevel {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ)
    (programs : Bool → def_bits d.P)
    (word : def_bits (LevelCoins.width d.d I.generator.sampleWiring.coins i
      (I.feAt i).joint.coins)) :
    Option (EncryptionKey d I.generator.wiringWidth i × def_bits d.secretWidth) :=
  let E := I.feAt i
  let coins : LevelCoins d.d I.generator.sampleWiring.coins i E.joint.coins := LevelCoins.parse word
  let slots := coins.programSlots I.generator programs
  let circuit := wrapper I.generator (I.universal i).evaluator slots
  letI : Decidable (I.levelFits i) := by
    unfold Input.levelFits
    infer_instance
  if h : circuitSize circuit ≤ d.T then
    if I.levelFits i then
      let (pk, key) := FEJoint E ⟨circuit, h⟩ coins.jointTape
      let paddedPk : def_bits d.R := resize pk
      let tape := TapeKey.regular coins.root
        (fun j => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings j))
      some (⟨paddedPk, tape, coins.slotSecret coins.selectedSlot, coins.selectedSlot⟩,
        paddedSecret paddedPk key)
    else none
  else none

/-- The child circuit evaluates the same encryption key at both extensions of its input. -/
def childCircuit {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ)
    (key : EncryptionKey d I.generator.wiringWidth (i + 1)) :
    def_circuit i (d.R + d.R) :=
  let enc := compilePEnc I key
  let onExtension (b : Bool) :=
    enc.comp ((Circuit.id Boolean.signature i).append (literal (fun _ : Fin 1 => b)))
  (onExtension false).append (onExtension true)

/-- A base value or two-entry table, followed by one padded functional key at each level. -/
inductive Chain (d : CompilerDimensions) (n o : ℕ) : ℕ → Type
  | zero (value : def_bits (d.levelOutput n o 0)) : Chain d n o 0
  | table (left right : def_bits (d.levelOutput n o 1)) : Chain d n o 1
  | next {i : ℕ} (fit : i + 2 ≤ n) (lower : Chain d n o (i + 1))
      (key : def_bits d.secretWidth) : Chain d n o (i + 2)

/-- The total coins for a chain, with a fresh slice for every level above one. -/
def Input.coinWidth {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) : ℕ → ℕ
  | 0 | 1 => 0
  | i + 2 =>
    LevelCoins.width d.d I.generator.sampleWiring.coins (i + 2) (I.feAt (i + 2)).joint.coins +
      I.coinWidth (i + 1)

/-- Build the lower chain exactly once, after issuing this level's keys. -/
def Input.build {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) :
    (i : ℕ) → BoundedCircuit d.S i (d.levelOutput n o i) →
      def_bits (I.coinWidth i) → Option (Chain d n o i)
  | 0, C, _ => some (.zero (evalCircuit C.val Fin.elim0))
  | 1, C, _ => some (.table (evalCircuit C.val fun _ => false) (evalCircuit C.val fun _ => true))
  | i + 2, C, r => do
    if hi : i + 2 ≤ n then
      let program := (I.universal (i + 2)).program C
      let (ek, key) ← issueLevel I (i + 2) (fun _ => program) (bitsLeft r)
      let lower := childCircuit I (i + 1) ek
      let lower := lower.comapOutputs (Fin.cast (by
        have : i + 1 ≠ n := by omega
        simp [CompilerDimensions.levelOutput, this]))
      if hs : circuitSize lower ≤ d.S then
        let chain ← I.build (i + 1) ⟨lower, hs⟩ (bitsRight r)
        some (.next hi chain key)
      else none
    else none

/-- Hardwire the chain into a Boolean circuit. Each input bit selects its table entry or
ciphertext, after which the fixed FE decryption circuit advances to the next level. -/
def Input.evaluator {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) :
    {i : ℕ} → Chain d n o i → def_circuit i (d.levelOutput n o i)
  | 0, .zero value => literal value
  | 1, .table left right => select (inputs 0 (by decide)) (literal left) (literal right)
  | i + 2, .next hi lower padded =>
    let E := I.feAt (i + 2)
    match readSecret E.keyLen padded with
    | none => literal fun _ => false
    | some key =>
      let two : def_circuit (i + 1) (d.R + d.R) :=
        (I.evaluator lower).comapOutputs (Fin.cast (by
          have : i + 1 ≠ n := by omega
          simp [CompilerDimensions.levelOutput, this]))
      let previous : def_circuit (i + 2) (d.R + d.R) := two.mapInputs Fin.castSucc
      let selector : def_circuit (i + 2) 1 := inputs (i + 1) (by omega)
      let swapped := previous.comapOutputs (Fin.addCases (Fin.natAdd d.R) (Fin.castAdd d.R))
      let paddedCiphertext := (Boolean.muxCircuit d.R).comp (selector.append swapped)
      let ct := (resizeCircuit d.R E.ctLen).comp paddedCiphertext
      E.dec.comp ((literal key).append ct)

/-- The checked core on a public dimension record, with a fixed output circuit encoding cap. -/
def Input.compile {d : CompilerDimensions} {s n o : ℕ} (I : Input d n o)
    (C : BoundedCircuit s n o) (r : def_bits (I.coinWidth n)) :
    Option (BoundedCircuit d.outputSize n o) := do
  let source := C.val.comapOutputs (Fin.cast (by simp [CompilerDimensions.levelOutput]))
  if h : circuitSize source ≤ d.S then
    let chain ← I.build n ⟨source, h⟩ r
    let result := (I.evaluator chain).comapOutputs (Fin.cast (by
      simp [CompilerDimensions.levelOutput]))
    if hr : circuitSize result ≤ d.outputSize then some ⟨result, hr⟩ else none
  else none

end Compiler

/-- Use the padded universal construction at every level of the public compiler. -/
def compilerInput (a : CompilerScale) (lambda s n o : ℕ) (E : FEFamily) (G : GenFamily) :
    Compiler.Input (compilerDimensions a lambda n s o) n o :=
  let d := compilerDimensions a lambda n s o
  { generator := G d.d
    fe := E
    universal := fun i => paddedUniversal d.S i (d.levelOutput n o i)
      (compilerDimensions_sourceCap_pos a lambda n s o) }

/-- `def:compiler` is the compiler with checked widths and circuit caps. -/
def def_compiler (a : CompilerScale) (lambda s n o : ℕ)
    (E : FEFamily) (G : GenFamily) (C : BoundedCircuit s n o)
    (r : def_bits ((compilerInput a lambda s n o E G).coinWidth n)) :
    Option (BoundedCircuit (compilerDimensions a lambda n s o).outputSize n o) :=
  (compilerInput a lambda s n o E G).compile C r

/-- The total iO interface uses the source circuit when the checked compiler fails. -/
def def_compiler_io (a : CompilerScale) (E : FEFamily) (G : GenFamily) : IOFamily :=
  fun lambda s n o =>
    { outSize := (compilerDimensions a lambda n s o).outputSize
      coins := (compilerInput a lambda s n o E G).coinWidth n
      obfuscate := fun C r => (def_compiler a lambda s n o E G C r).getD
        ⟨C.val, C.property.trans (compilerDimensions_sourceFitsOutput a lambda n s o)⟩ }

end Obfuscation

end
