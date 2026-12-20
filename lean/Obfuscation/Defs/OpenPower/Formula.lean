module

public import Obfuscation.Defs.Formula
public import Obfuscation.Defs.LocalVariables.Basic
public import CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce
public import CslibFrontier.Computability.Circuit.Unfolding
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
Provenance: new-here — `lem:formula`.

A public scalar description records a source input or constant, an output mask,
a gate row with its semantic table and selected columns, or zero. The gate row
accesses the masks and both vectors of each predecessor through its fixed
movement code. Its Boolean selector uses a balanced disjunction of at most
64 minterms. For each selected word product, take its shifted partial products.
Add these words, the one label bit and all the mask words with cslib-frontier's
`pairWithZero` and `sumPairs`, which use balanced carry-save reduction and a
final carry-lookahead adder. The proof of `lem:formula` uses carry-save rounds
on triples and an expanded carry expression for the last addition. The library
routines implement the same truncated sum with logarithmic depth. Unfold the
chosen bit and expand OR into AND and NOT for the numerical-encoding AST.
Printing uses unary dimensions, the local public description, the scalar and
the bit index. The word tapes and group data do not enter the printer.
-/

@[expose] public section

namespace Obfuscation.OpenPower

open Cslib.Circuits LocalVariables ExpGarbling Routing Turing.MultiTapeTM

/-- One input's local address, colour and prescribed pad column. -/
structure RowInput (q ellP : ℕ) where
  offset : Offset q
  track : Track q
  colour : Bool
  column : Fin (wB ellP)

/-- The fixed information needed to print a formula for one scalar of a gate row. -/
structure RowDescription (q ellP : ℕ) where
  arity : ℕ
  arity_le : arity ≤ 6
  input : Fin arity → RowInput q ellP
  table : def_bits arity → Bool

/-- A public description of the given scalar position, including zero fillers. -/
inductive ScalarDescription (q ellP n : ℕ) where
  | zero
  | source (value : Bool ⊕ Fin n) (track : Track q) (bit : Fin (ellM ellP))
  | gate (row : RowDescription q ellP) (track : Track q) (bit : Fin (ellM ellP))
  | mask (track : Track q)

/-- Determine the predecessor movement in the little-endian address convention. -/
def predecessorOffset {q : ℕ} (cell target : Site q) : Offset q :=
  if cell = target then none
  else (List.finRange (bM q)).find? fun r => decide (flipSite r cell = target)

/-- Extract just the public data for a single scalar. -/
def scalarDescription {q n o ellP : ℕ} (layout : Layout q n o) (site : Site q)
    (s : Scalar q ellP) : ScalarDescription q ellP n :=
  let track := scalarTrack s
  let v : Position q := ⟨track, site⟩
  match scalarBand s with
  | .source k =>
    match layout.cell v with
    | .zero => .source (.inl false) track k
    | .const b => .source (.inl b) track k
    | .input i => .source (.inr i) track k
    | .gate _ => .zero
  | .gate row k =>
    match layout.cell v with
    | .gate gate =>
      if row.val < 2 ^ gate.arity then
        let colours := colourWord gate.arity row.val
        .gate ⟨gate.arity, gate.arity_le, (fun i =>
          let edge := gate.input i
          ⟨predecessorOffset site edge.position.site, edge.position.track, colours i,
            padColumn edge.useIndex (otherColourCode colours i) k⟩), gate.table⟩ track k
      else .zero
    | _ => .zero
  | .mask => if isOutput layout v then .mask track else .zero

/-- Formula arity counts global `X` bits, offset wire bits and all per-share mask bits. -/
abbrev FormulaArity (q ellP W hS n : ℕ) := variableCount q ellP W hS (n + NB ellP)

abbrev LocalFormula (q ellP W hS n : ℕ) :=
  Formula Boolean.signature (FormulaArity q ellP W hS n)

/-- A variable leaf at its official flat formula index. -/
def formulaInput {q ellP W hS n : ℕ} (entry : Variable q ellP W hS (n + NB ellP)) :
    LocalFormula q ellP W hS n :=
  .input ((variableEquiv q ellP W hS (n + NB ellP)).symm entry)

def wireBitFormula {q ellP W hS n : ℕ} (offset : Offset q) (track : Track q)
    (bit : Fin (wireCoinWidth ellP)) : LocalFormula q ellP W hS n :=
  formulaInput (.inr (.inl (offset, wireCoinSlot track bit)))

/-- A raw label bit is selected between the two vectors by its semantic bit. -/
def selectedWordBit {q ellP W hS n : ℕ} (offset : Offset q) (track : Track q)
    (select : LocalFormula q ellP W hS n) (i : Fin 2) (k : Fin ellP) :
    LocalFormula q ellP W hS n :=
  (select.and (wireBitFormula offset track (labelCoinIndex true i k))).or
    (select.not.and (wireBitFormula offset track (labelCoinIndex false i k)))

def selectedLabelBit {q ellP W hS n : ℕ} (track : Track q)
    (select : LocalFormula q ellP W hS n) (bit : Fin (ellM ellP)) : LocalFormula q ellP W hS n :=
  Fin.addCases (fun k : Fin (2 * ellP) => selectedWordBit none track select k.divNat k.modNat)
    (fun _ : Fin 1 => select.xor (wireBitFormula none track (maskCoinIndex ellP))) bit

def semanticBit {q ellP W hS n : ℕ} (arg : RowInput q ellP) : LocalFormula q ellP W hS n :=
  let mask := wireBitFormula arg.offset arg.track (maskCoinIndex ellP)
  if arg.colour then mask.not else mask

/-- The selected row's semantic truth table as a disjunction of minterms. -/
def tableFormula {q ellP W hS n : ℕ} (row : RowDescription q ellP) : LocalFormula q ellP W hS n :=
  let inputs : Fin row.arity → LocalFormula q ellP W hS n := fun j => semanticBit (row.input j)
  let entries := List.finRange (2 ^ row.arity)
  let colours := fun code : Fin (2 ^ row.arity) => colourWord row.arity code.val
  Formula.orList ((entries.filter fun i => row.table (colours i)).map fun i =>
    (Formula.minterm (colours i)).bind inputs)

/-- Pack bounded-depth bit formulas into one multi-output circuit. -/
def wordCircuit {n w : ℕ} (f : Fin w → Formula Boolean.signature n) : def_circuit n w :=
  Circuit.pi fun k => (f k).toCircuit

/-- A product of two `ellP`-bit words contributes one length-`w` word per shifted partial product. -/
def productWords {n ellP w : ℕ} (left right : Fin ellP → Formula Boolean.signature n) :
    List (def_circuit n w) :=
  (List.finRange ellP).map fun shift => wordCircuit fun bit =>
    if h : shift.val ≤ bit.val ∧ bit.val - shift.val < ellP then
      (left shift).and (right ⟨bit.val - shift.val, h.2⟩)
    else Formula.const false

/-- Addends for the two components of each pad product in `eq:exp-row`. -/
def padWords {q ellP W hS n : ℕ} (row : RowDescription q ellP) :
    List (def_circuit (FormulaArity q ellP W hS n) (openedWidth ellP W hS)) :=
  (List.finRange row.arity).flatMap fun j =>
    let op := row.input j
    (List.finRange 2).flatMap fun i =>
      productWords
        (fun k => selectedWordBit op.offset op.track (semanticBit op) i k)
        (fun k => formulaInput (.inl (Fin.natAdd n (rawBBitIndex i op.column k))))

/-- The main scalar as a one-bit term and the shifted partial products of its pads. -/
def scalarTerms {q ellP W hS n : ℕ} (description : ScalarDescription q ellP n) :
    LocalFormula q ellP W hS n ×
      List (def_circuit (FormulaArity q ellP W hS n) (openedWidth ellP W hS)) :=
  match description with
  | .zero => (Formula.const false, [])
  | .source active track bit =>
    let selected := match active with
      | .inl b => Formula.const b
      | .inr i => formulaInput (.inl (Fin.castAdd (NB ellP) i))
    (selectedLabelBit track selected bit, [])
  | .gate row track bit => (selectedLabelBit track (tableFormula row) bit, padWords row)
  | .mask track => (wireBitFormula none track (maskCoinIndex ellP), [])

/-- All mask words as independent variable inputs, with zero extension to `L_y`. -/
def maskWords {q ellP W hS n : ℕ} (s : Scalar q ellP) :
    List (def_circuit (FormulaArity q ellP W hS n) (openedWidth ellP W hS)) :=
  (List.finRange hS).map fun share => wordCircuit fun k =>
    if h : k.val < maskWidth ellP W then
      formulaInput (.inr (.inr (share, maskType s ⟨k.val, h⟩)))
    else Formula.const false

/-- The complete arithmetic circuit, with low `L_y` output bits. -/
def maskedCircuit {q ellP W hS n : ℕ} (s : Scalar q ellP) (description : ScalarDescription q ellP n) :
    def_circuit (FormulaArity q ellP W hS n) (openedWidth ellP W hS) :=
  let (low, pads) := scalarTerms (W := W) (hS := hS) description
  let single := wordCircuit fun i : Fin (openedWidth ellP W hS) =>
    if i.val = 0 then low else Formula.const false
  let words := single :: pads ++ maskWords (W := W) (hS := hS) (n := n) s
  Boolean.sumPairs _ _ (words.map Boolean.pairWithZero)

/-- Translate the unfolded De Morgan formula into the numerical encoding's AND/NOT basis. -/
def toAndNot {n : ℕ} : Formula Boolean.signature n → def_formula n
  | .input i => .leaf (.variable i)
  | .gate (.const b) _ => .leaf (.constant (if b then 1 else 0))
  | .gate .not args => .not (toAndNot (args 0))
  | .gate .and args => .and (toAndNot (args 0)) (toAndNot (args 1))
  | .gate .or args => .not (.and (.not (toAndNot (args 0))) (.not (toAndNot (args 1))))

/-- The compiled formula for one bit, independent of all message and array values. -/
def cellFormula {q ellP W hS n : ℕ} (s : Scalar q ellP) (description : ScalarDescription q ellP n)
    (k : Fin (openedWidth ellP W hS)) : def_formula (FormulaArity q ellP W hS n) :=
  toAndNot ((maskedCircuit s description).toFormula k)

/-- A framed description of the scalar's public operands. In a gate record, the arity determines
both the number of input records and the number of table entries. -/
def ScalarDescription.code {q ellP n : ℕ} : ScalarDescription q ellP n → List ℕ
  | .zero => [0]
  | .source (.inl b) track bit => [1, b.toNat, track.number.val, bit.val]
  | .source (.inr i) track bit => [2, i.val, track.number.val, bit.val]
  | .gate row track bit =>
    [3, track.number.val, bit.val, row.arity] ++
      (List.finRange row.arity).flatMap (fun i =>
        let arg := row.input i
        [(offsetCode arg.offset).val, arg.track.number.val, arg.colour.toNat, arg.column.val]) ++
      (List.finRange (2 ^ row.arity)).map (fun i => (row.table (colourWord row.arity i.val)).toNat)
  | .mask track => [4, track.number.val]

/-- Printer input, with unary dimensions and framed binary public operand numbers. -/
def formulaRequest {q ellP W hS n : ℕ} (s : Scalar q ellP) (description : ScalarDescription q ellP n)
    (k : Fin (openedWidth ellP W hS)) : List Bool :=
  encProd (encList encUnary) (encList encNat)
    ([q, ellP, W, hS, n], s.val :: k.val :: description.code)

/-- Embed the project's formula AST into the library's prefix-token encoding. -/
def formulaSyntax {n : ℕ} : def_formula n → Formula Boolean.signature n
  | .leaf (.variable i) => .input i
  | .leaf (.constant b) => Formula.const (b == 1)
  | .and p r => (formulaSyntax p).and (formulaSyntax r)
  | .not p => (formulaSyntax p).not

def formulaWord {n : ℕ} (p : def_formula n) : List Bool := Cslib.Complexity.encFormula (formulaSyntax p)

end Obfuscation.OpenPower

end
