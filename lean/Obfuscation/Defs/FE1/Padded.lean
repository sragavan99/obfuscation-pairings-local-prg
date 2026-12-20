module

public import Obfuscation.Defs.FE1.Scheme
public import Obfuscation.Defs.FE1.SelectiveSecurity
public import Obfuscation.Defs.Compiler.Circuits

/-!
Provenance: new-here — `thm:fe-1key` and `conv:model`.
The concrete interface in `Defs/FE.lean` adapts [BV15] Definition 2.1.

The native public key and ciphertext are self-delimiting at the given
instance. Encryption reads the public key and takes the first native tape
width. Decryption reads the functional key's fixed-width length field and
uses that key's public instructions to take the native ciphertext prefix.
An issued public key is wired into the native encryption circuit. Its
circuit padding uses an input embedding, the compiler's shared zero for
extra output ports, and unused NOT and AND gates of costs two and three.
The NOT reads one input port and the AND reads that port twice.
One fixed circuit realization supplies these implementations at every
positive shape. At zero inputs the decryptor evaluates the functional key,
which is a circuit code. The realization certifies that evaluation law.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits Turing.MultiTapeTM
open scoped NNReal

/-- The binary field includes all lengths from zero through the bound. -/
def functionalKeyLengthWidth (bound : ℕ) : ℕ := Nat.clog 2 (bound + 1)

def paddedFunctionalKeyWidth (bound : ℕ) : ℕ := bound + functionalKeyLengthWidth bound

/-- Write the length first, then the native key and any trailing zeros. -/
def padFunctionalKey (bound : ℕ) (word : List Bool) : List Bool :=
  List.ofFn (pairingNatWord (functionalKeyLengthWidth bound) word.length) ++
    List.ofFn (Cslib.BitString.ofList bound word)

/-- Recover the native key by the encoded length, including a legitimate final zero. -/
def readPaddedFunctionalKey (bound : ℕ) (word : List Bool) : Option (List Bool) := do
  let (field, payload) ← WordParser.readFixed (functionalKeyLengthWidth bound) word
  let length := OpenPower.unsigned field
  guard (payload.length = bound ∧ length ≤ bound)
  pure (payload.take length)

/-- The padded encoder uses the length determined by the public instructions. -/
def paddedEncrypt (C : Configuration) (I : Instance) (width : ℕ)
    (publicWord : List Bool) (x : def_bits I.messageWidth) (tape : List Bool) : def_bits width :=
  let ciphertext : Option (List Bool) := do
    let (pk, _) ← PublicKey.read C I publicWord
    let length := pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    pure ((feScheme C I).encrypt pk.word x (tape.take length))
  Cslib.BitString.ofList width (ciphertext.getD [])

/-- Unframe the functional key before passing the two native words to decryption. -/
def paddedDecrypt (C : Configuration) (I : Instance) (o keyBound : ℕ)
    (key ciphertext : List Bool) : def_bits o :=
  (do
    let nativeKey ← readPaddedFunctionalKey keyBound key
    let (sk, rest) ← FunctionalKey.read C I o nativeKey
    guard rest.isEmpty
    let width := Ciphertext.wordWidth C I sk.publicKey.instructions
    pure ((feScheme C I).decrypt o nativeKey (ciphertext.take width))
    : Option (def_bits o)).getD (fun _ => false)

/-- A gate evaluated on a public input port but unused by all outputs. -/
def unusedPaddingGate {n : ℕ} (input : Fin n) (binary : Bool) : def_circuit n 0 :=
  if binary then ⟨.gate .empty ⟨.and, fun _ => .input input⟩, Fin.elim0⟩
  else ⟨.gate .empty ⟨.not, fun _ => .input input⟩, Fin.elim0⟩

/-- The single optional binary gate covers odd gaps. The remaining gap is even. -/
def paddingUnaryCount (gap : ℕ) : ℕ := (gap - 3 * (gap % 2)) / 2

def appendUnaryGates {n o : ℕ} (enc : def_circuit n o) (input : Fin n) :
    ℕ → def_circuit n o
  | 0 => enc
  | count + 1 => (appendUnaryGates enc input count).append (unusedPaddingGate input false)

def fillCircuitSize {n o : ℕ} (enc : def_circuit n o) (input : Fin n) (gap : ℕ) :
    def_circuit n o :=
  let unary := appendUnaryGates enc input (paddingUnaryCount gap)
  if gap % 2 = 0 then unary else unary.append (unusedPaddingGate input true)

/-- Extend the tape input and ciphertext output widths, preserving the native gates. -/
def padEncryptionPorts {N tape ct tapeWidth : ℕ} (enc : def_circuit (N + tape) ct)
    (tapeFit : tape ≤ tapeWidth) (ctWidth : ℕ) : def_circuit (N + tapeWidth) ctWidth :=
  (Compiler.resizeCircuit ct ctWidth).comp
    (enc.mapInputs (Fin.castLE (Nat.add_le_add_left tapeFit N)))

def padEncryptionCircuit {N tape ct tapeWidth : ℕ} (enc : def_circuit (N + tape) ct)
    (tapeFit : tape ≤ tapeWidth) (ctWidth cap : ℕ) (input : Fin (N + tapeWidth)) :
    def_circuit (N + tapeWidth) ctWidth :=
  let ports := padEncryptionPorts enc tapeFit ctWidth
  fillCircuitSize ports input (cap - circuitSize ports)

/-- The padded fields and the exact size required by clause (ii). -/
def PaddedFESuccinctness {mu N tau o : ℕ} (E : def_fe_1key mu N tau o)
    (a : ℕ) (delta : ℝ) : Prop :=
  let budget := FEBudget mu N tau a delta
  4 ≤ budget ∧
  E.pkLen = Nat.floor budget ∧ E.ctLen = Nat.floor budget ∧ E.enc.coins = Nat.floor budget ∧
  E.encSizeCap = Nat.floor (5 * budget) ∧
  ∀ (f : BoundedCircuit tau N o) j,
    let pk := (FEJoint E f j).1
    circuitSize (E.compileEnc pk) = Nat.floor (5 * budget) ∧
    ∀ x r, evalCircuit (E.compileEnc pk) (bitsAppend x r) = FEEnc E pk x r

/-- The single issued key, the native word bounds, and the circuit and word refinements. -/
def PaddedFEImplementation (C : Configuration) (I : Instance) (o : ℕ)
    (E : def_fe_1key I.security I.messageWidth I.functionCap o)
    (budget : ℝ) (keyBound setupTailBound : ℕ) : Prop :=
  E.keyLen = paddedFunctionalKeyWidth keyBound ∧
  E.joint.coins = C.setupPrefixWidth I + setupTailBound ∧
  (∀ pk x r, FEEnc E pk x r = paddedEncrypt C I E.ctLen (List.ofFn pk) x (List.ofFn r)) ∧
  (∀ key ct, FEDec E key ct = paddedDecrypt C I o keyBound (List.ofFn key) (List.ofFn ct)) ∧
  ∀ (f : BoundedCircuit I.functionCap I.messageWidth o) j,
    let native := feScheme C I
    let functionWord := List.ofFn (def_code f)
    let setupTape := List.ofFn j
    let rawKeys := native.setup o functionWord setupTape
    let issued := FEJoint E f j
    ∃ S : SetupPlan C I o,
      prepareSetup C I o functionWord setupTape = some S ∧
      S.tailWidth ≤ setupTailBound ∧
      let instructions := S.plan.instructions
      let tape := instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
      let ct := Ciphertext.wordWidth C I instructions
      (rawKeys.1.length : ℝ) ≤ budget ∧ rawKeys.2.length ≤ keyBound ∧
      (tape : ℝ) ≤ budget ∧ (ct : ℝ) ≤ budget ∧
      issued.1 = Cslib.BitString.ofList E.pkLen rawKeys.1 ∧
      List.ofFn issued.2 = padFunctionalKey keyBound rawKeys.2 ∧
      readPaddedFunctionalKey keyBound (List.ofFn issued.2) = some rawKeys.2 ∧
      ∃ (fit : tape ≤ E.enc.coins) (source : Fin (I.messageWidth + E.enc.coins))
        (enc : def_circuit (I.messageWidth + tape) ct),
        (circuitSize enc : ℝ) ≤ budget ∧
        (E.compileEnc issued.1).code = (padEncryptionCircuit enc fit E.ctLen E.encSizeCap source).code ∧
        (∀ x r, List.ofFn (evalCircuit enc (bitsAppend x r)) =
          native.encrypt rawKeys.1 x (List.ofFn r)) ∧
        ∀ x r,
          let rawCt := native.encrypt rawKeys.1 x ((List.ofFn r).take tape)
          let paddedCt := Cslib.BitString.ofList E.ctLen rawCt
          FEEnc E issued.1 x r = paddedCt ∧
          paddedDecrypt C I o keyBound (List.ofFn issued.2) (List.ofFn paddedCt) =
            native.decrypt o rawKeys.2 rawCt

/-- Circuits at the public widths required by the padded native scheme. -/
structure PaddedFECircuits (I : Instance) (o width keyWidth setupWidth encCap : ℕ) where
  joint : def_circuit (codeLength I.functionCap I.messageWidth o + setupWidth) (width + keyWidth)
  enc : def_circuit ((width + I.messageWidth) + width) width
  dec : def_circuit (keyWidth + width) o
  compileEnc : def_bits width → def_circuit (I.messageWidth + width) width
  comp : def_circuit width (codeLength encCap (I.messageWidth + width) width)

def PaddedFECircuits.toFE {I : Instance} {o width keyWidth setupWidth encCap : ℕ}
    (circuits : PaddedFECircuits I o width keyWidth setupWidth encCap) :
    def_fe_1key I.security I.messageWidth I.functionCap o where
  pkLen := width
  keyLen := keyWidth
  ctLen := width
  joint := ⟨setupWidth, circuits.joint⟩
  enc := ⟨width, circuits.enc⟩
  dec := circuits.dec
  compileEnc := circuits.compileEnc
  encSizeCap := encCap
  comp := circuits.comp

def emptyInputCircuit : def_circuit 0 0 := Circuit.wiring Boolean.signature Fin.elim0

def emptyInputFEWith (mu tau o : ℕ) (decoder : def_circuit (codeLength tau 0 o) o) :
    def_fe_1key mu 0 tau o where
  pkLen := 0
  keyLen := codeLength tau 0 o
  ctLen := 0
  joint := ⟨0, Circuit.wiring Boolean.signature (Fin.cast (Nat.zero_add _))⟩
  enc := ⟨0, emptyInputCircuit⟩
  dec := decoder
  compileEnc := fun _ => emptyInputCircuit
  encSizeCap := 0
  comp := Compiler.literal (def_code (s := 0) (n := 0) (o := 0) ⟨emptyInputCircuit, by decide⟩)

/-- On the compiler-only zero-input shape, the function code stores the one
possible computation. Positive message widths use the supplied family. -/
def extendPaddedFEFamilyWith
    (decoder : ∀ tau o, def_circuit (codeLength tau 0 o) o) (E : FEFamily) : FEFamily := fun mu N tau o =>
  match N with
  | 0 => emptyInputFEWith mu tau o (decoder tau o)
  | n + 1 => E mu (n + 1) tau o

/-- Fixed polynomials and circuits realizing the padded scheme at every valid instance. -/
structure PaddedFEData (C : Configuration) (AStar : ℕ) where
  keyBound : Polynomial ℕ
  setupTailBound : Polynomial ℕ
  zeroInputDecoder : ∀ tau o, def_circuit (codeLength tau 0 o) o
  zeroInputCorrect : ∀ tau o (f : BoundedCircuit tau 0 o),
    evalCircuit (zeroInputDecoder tau o) (def_code f) = evalCircuit f.val Fin.elim0
  circuits : ∀ (I : Instance) (o : ℕ),
    let budget := FEBudget I.security I.messageWidth I.functionCap AStar (saving C.generator)
    let scale := I.security + I.messageWidth + I.functionCap
    PaddedFECircuits I o (Nat.floor budget) (paddedFunctionalKeyWidth (keyBound.eval scale))
      (C.setupPrefixWidth I + setupTailBound.eval scale) (Nat.floor (5 * budget))
  realizes : ∀ (I : Instance), C.ValidInstance I → ∀ o,
    let budget := FEBudget I.security I.messageWidth I.functionCap AStar (saving C.generator)
    let scale := I.security + I.messageWidth + I.functionCap
    PaddedFEImplementation C I o (circuits I o).toFE budget
      (keyBound.eval scale) (setupTailBound.eval scale)

def PaddedFEData.positiveFamily {C : Configuration} {AStar : ℕ}
    (data : PaddedFEData C AStar) : FEFamily :=
  fun mu N tau o => (data.circuits ⟨mu, N, tau⟩ o).toFE

/-- The padded FE family of thm:fe-1key, with the compiler's zero-input extension. -/
def paddedFEFamily (C : Configuration) (AStar : ℕ) (data : PaddedFEData C AStar) : FEFamily :=
  extendPaddedFEFamilyWith data.zeroInputDecoder data.positiveFamily

/-- The four machines run in time polynomial in their encoded input lengths. -/
def PaddedFEPolynomialTime (E : FEFamily) : Prop :=
  ∃ runSetup : FEParameters × List Bool × List Bool → List Bool × List Bool,
    ComputableInPolyTime runSetup (encProd feParameterEncoding (encProd encBits encBits))
      (encProd encBits encBits) ∧
    ∃ runEnc : FEParameters × List Bool × List Bool × List Bool → List Bool,
      ComputableInPolyTime runEnc (encProd feParameterEncoding (encProd encBits (encProd encBits encBits)))
        encBits ∧
      ∃ runDec : FEParameters × List Bool × List Bool → List Bool,
        ComputableInPolyTime runDec (encProd feParameterEncoding (encProd encBits encBits)) encBits ∧
        ∃ printEnc : FEParameters × List Bool → List Bool,
          ComputableInPolyTime printEnc (encProd feParameterEncoding encBits) encBits ∧
          ∀ mu N tau o, 0 < mu → 0 < N → 0 < tau →
            let p := (mu, N, tau, o)
            let scheme := E mu N tau o
            (∀ (f : BoundedCircuit tau N o) j,
              let issued := FEJoint scheme f j
              runSetup (p, List.ofFn (def_code f), List.ofFn j) = (List.ofFn issued.1, List.ofFn issued.2) ∧
              printEnc (p, List.ofFn issued.1) = circuitWord (scheme.compileEnc issued.1)) ∧
            (∀ pk x r, runEnc (p, List.ofFn pk, List.ofFn x, List.ofFn r) =
              List.ofFn (FEEnc scheme pk x r)) ∧
            ∀ sk ct, runDec (p, List.ofFn sk, List.ofFn ct) = List.ofFn (FEDec scheme sk ct)

/-- Parse the native view and apply the same public padding as the FE algorithms. -/
def padSelectiveWord (C : Configuration) (I : Instance) (o keyBound : ℕ)
    (E : def_fe_1key I.security I.messageWidth I.functionCap o) (word : List Bool) :
    def_bits ((E.pkLen + E.keyLen) + E.ctLen) :=
  let fields : Option (List Bool × List Bool × List Bool) := do
    let (pk, tail) ← PublicKey.read C I word
    let (_, ciphertext) ← FunctionalKey.read C I o tail
    let ctWidth := Ciphertext.wordWidth C I pk.instructions
    pure (word.take (word.length - tail.length), tail.take (tail.length - ciphertext.length),
      ciphertext.take ctWidth)
  match fields with
  | none => fun _ => false
  | some (pk, sk, ct) => bitsAppend
      (bitsAppend (Cslib.BitString.ofList E.pkLen pk)
        (Cslib.BitString.ofList E.keyLen (padFunctionalKey keyBound sk)))
      (Cslib.BitString.ofList E.ctLen ct)

/-- A circuit for public padding at the native test width, with the exact issued-view law. -/
def PaddedViewBridge (C : Configuration) (E : FEFamily) (keyBound nativeWidth extra : Polynomial ℕ) :
    Prop :=
  ∀ (I : Instance), C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let width := nativeWidth.eval Y
    let cap := keyBound.eval (I.security + I.messageWidth + I.functionCap)
    ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o),
      let scheme := E I.security I.messageWidth I.functionCap o
      ∃ processor : def_circuit width ((scheme.pkLen + scheme.keyLen) + scheme.ctLen),
        circuitSize processor ≤ extra.eval Y ∧
        (∀ word, evalCircuit processor word = padSelectiveWord C I o cap scheme (List.ofFn word)) ∧
        ∀ x, (selectiveView C I f x width).map (evalCircuit processor) = FEView scheme f x

/-- The paper's sharp or common bound applied to the padded FE view. -/
def PaddedSelectiveGuarantee (C : Configuration) (valid : C.Valid) (E : FEFamily)
    (reductionReserve : Polynomial ℕ)
    (bound : SecurityCounts → ℕ → unitInterval → ℝ≥0 → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ (I : Instance), C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let W := C.groupW I
    let counts := C.securityCounts I (C.levels_pos valid)
    let reserve := reductionReserve.eval Y
    16 * (1 + counts.twoSidedComparisons + counts.fieldOperationBound) ≤ reserve ∧
    ∀ (t : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0),
      0 < (theta : ℝ) → epsS ≤ 1 → epsP ≤ 1 →
      (C.nativeGenerator I).Secure theta (t + reserve) epsS →
      Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) epsP →
      ∀ o, FESelective (E I.security I.messageWidth I.functionCap o) t (bound counts W theta epsS epsP)

end Obfuscation.FE1

end

