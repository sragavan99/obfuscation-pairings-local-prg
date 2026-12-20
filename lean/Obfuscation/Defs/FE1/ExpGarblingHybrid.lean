module

public import Obfuscation.Defs.QuadSimulation
public import Obfuscation.Defs.Sharing.Simulation

/-!
Provenance: new-here — `lem:exp-garbling-hybrid`.
The label-linear exponent garbling follows the credits in `def:exp-garbling`
([GHV10, HvdHJ25]), with point and permute [Yao86, BMR90].

The laws expose the very same source-two disclosure that the
one-share simulator consumes. The exact-matrix hybrids hide every row
with an inactive input among the translated prefix of the routing
order. The next inactive vector's pad comes from one width-w_B row
challenge, and all prior hidden rows are still filled with independent
uniform powers. The final disclosure uses only the public layout and its
output value. Unused scalar coordinates are zero, and each designated
wire has one mask coordinate even for repeated output reads.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators

/-- A description and the powers required by the one-share simulator. -/
abbrev GarblingView (F : def_pairing) (κ q ellP : ℕ) :=
  Σ d : F.Desc κ, Sharing.Disclosure F κ d q ellP

abbrev garblingViewLength (F : def_pairing) (κ q ellP : ℕ) : ℕ :=
  F.descriptionLength κ +
    (groupMatrixLength F κ .two 2 (wB ellP) +
      (siteCount q * AM q ellP) * F.elementLength .two κ)

def encodeGarblingView {F : def_pairing} {κ q ellP : ℕ}
    (view : GarblingView F κ q ellP) : def_bits (garblingViewLength F κ q ellP) :=
  let ⟨d, powers⟩ := view
  bitsAppend (F.encodeDesc κ d) (bitsAppend
    (encodeGroupMatrix F κ .two d powers.matrixPower)
    (quadEncodeVector (F.encode .two κ d) fun i : Fin (siteCount q * AM q ellP) =>
      let siteAndScalar := finProdFinEquiv.symm i
      let site : Site q := siteAndScalar.1
      powers.scalarPower ((site.row, site.column), siteAndScalar.2)))

/-- There is one independent tape word at every routing position. -/
def garblingWordLaw (q width : ℕ) : PMF (Position q → def_bits width) :=
  (uniformOfFintype (Fin (D q * siteCount q) → def_bits width)).map
    fun words pos => words pos.number

def garblingHonestLaw (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) : PMF (GarblingView F κ q ellP) :=
  (F.setup κ).bind fun d =>
    (uniformBits (NB ellP)).bind fun rawB =>
      (garblingWordLaw q (wireCoinWidth ellP)).map fun coins =>
        ⟨d, Sharing.disclosureOf F κ d rawB fun index =>
          scalarExponent layout coins x rawB (gridSite index.1.1 index.1.2) index.2⟩

section

variable {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}

abbrev MatrixPower (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (ellP : ℕ) :=
  Matrix (Fin 2) (Fin (wB ellP)) (F.Carrier .two κ d)

abbrev InactivePad (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (q ellP : ℕ) :=
  Position q × (Fin (wB ellP) → F.Carrier .two κ d)

/-- Removing the numerical representation of B leaves a sum of two
scalar multiples of its public powers. -/
def sourceTwoPad (matrix : MatrixPower F κ d ellP) (words : Label ellP)
    (column : Fin (wB ellP)) : F.Carrier .two κ d :=
  ∑ row, (wordValue (labelWord words row) : F.Scalar κ d) • matrix row column

/-- A valid colour row is already hidden if it uses an inactive label
of a wire in the processed prefix. -/
def usesProcessedInactive {v : Position q} (gate : Gate v)
    (activeColour : Position q → Bool) (processed : List (Position q))
    (colours : def_bits gate.arity) : Bool :=
  (List.finRange gate.arity).any fun j =>
    let w := (gate.input j).position
    processed.contains w && (colours j != activeColour w)

/-- The one-row challenge is used only for the current wire's inactive
vector. Its active vector and every other live vector still use B. -/
def garblingPadAt (matrix : MatrixPower F κ d ellP)
    (coins : WireCoins q ellP) (values : Position q → Bool)
    (challenge : Option (InactivePad F κ d q ellP)) (v : Position q)
    (value : Bool) (column : Fin (wB ellP)) : F.Carrier .two κ d :=
  if let some (u, row) := challenge then
    if v = u ∧ value ≠ values v then row column
    else sourceTwoPad matrix (label coins v value) column
  else sourceTwoPad matrix (label coins v value) column

def hybridScalar (layout : Layout q n o) (x : def_bits n)
    (coins : WireCoins q ellP) (matrix : MatrixPower F κ d ellP)
    (processed : List (Position q)) (challenge : Option (InactivePad F κ d q ellP))
    (fresh : Sharing.OpeningIndex q ellP → F.Scalar κ d)
    (index : Sharing.OpeningIndex q ellP) : F.Carrier .two κ d :=
  let site := gridSite index.1.1 index.1.2
  let v : Position q := ⟨scalarTrack index.2, site⟩
  let values := layout.values x
  let bitPower := fun b : Bool => bracketElement F .two κ d (b.toNat : F.Scalar κ d)
  match scalarBand index.2 with
  | .source k =>
    bitPower (((sourceValue x (layout.cell v)).map (fun b => label coins v b k)).getD false)
  | .gate row k =>
    match layout.cell v with
    | .gate gate =>
      if row.val < 2 ^ gate.arity then
        let colours := colourWord gate.arity row.val
        let activeColour := fun w => labelColour (label coins w (values w))
        if usesProcessedInactive gate activeColour processed colours then
          bracketElement F .two κ d (fresh index)
        else
          let args := fun j => colours j ^^ wireMask coins (gate.input j).position
          bitPower (label coins v (gate.table args) k) +
            ∑ j, garblingPadAt matrix coins values challenge (gate.input j).position (args j)
              (padColumn (gate.input j).useIndex (otherColourCode colours j) k)
      else 0
    | _ => 0
  | .mask => if isOutput layout v then bitPower (wireMask coins v) else 0

/-- Conditional on the description and the public matrix, draw the label
tape and every replacement scalar independently. -/
def garblingLayerLaw (layout : Layout q n o) (x : def_bits n)
    (matrix : MatrixPower F κ d ellP) (processed : List (Position q))
    (challenge : Option (InactivePad F κ d q ellP)) :
    PMF (Sharing.Disclosure F κ d q ellP) :=
  (garblingWordLaw q (wireCoinWidth ellP)).bind fun coins =>
    (uniformOfFintype (Sharing.OpeningIndex q ellP → F.Scalar κ d)).map fun fresh =>
      ⟨hybridScalar layout x coins matrix processed challenge fresh, matrix⟩

end

/-- B is uniform in the field, and the indicated prefix has been processed.
The zero prefix is the law after the matrix's statistical change. -/
def garblingPrefixLaw (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) (processedCount : ℕ) :
    PMF (GarblingView F κ q ellP) :=
  (F.setup κ).bind fun d =>
    (uniformOfFintype (Matrix (Fin 2) (Fin (wB ellP)) (F.Scalar κ d))).bind fun matrix =>
      (garblingLayerLaw layout x (def_bracket F .two κ d matrix)
        ((orderedPositions q).take processedCount) none).map (fun powers => ⟨d, powers⟩)

/-- At the next position the real challenge supplies the pad of a
uniform field vector. The random challenge supplies a uniform row.
The base matrix is used in every other pad computation. -/
def garblingChallengeLaw (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length)
    (real : Bool) : PMF (GarblingView F κ q ellP) :=
  (mddhSample F κ 2 (wB ellP) 1 (uniformMDDHBase F κ 2 (wB ellP)) real).bind
    fun sample =>
      let d := sample.desc
      let matrix := def_bracket F .two κ d sample.matrix.transpose
      let row := fun j => bracketElement F .two κ d (sample.response j 0)
      (garblingLayerLaw layout x matrix ((orderedPositions q).take step.val)
        (some ((orderedPositions q).get step, row))).map (fun powers => ⟨d, powers⟩)

section

variable {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}

/-- The fully hidden simulator forms the one active row of each gate
from its active labels, fills other valid rows independently, and
sets each output mask from the designated output's value. -/
def terminalGarblingScalar (layout : Layout q n o) (output : def_bits o)
    (active : Position q → Label ellP) (matrix : MatrixPower F κ d ellP)
    (fresh : Sharing.OpeningIndex q ellP → F.Scalar κ d)
    (index : Sharing.OpeningIndex q ellP) : F.Carrier .two κ d :=
  let v : Position q := ⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩
  let bitPower := fun b : Bool => bracketElement F .two κ d (b.toNat : F.Scalar κ d)
  match scalarBand index.2 with
  | .source k => match layout.cell v with
    | .gate _ => 0
    | _ => bitPower (active v k)
  | .gate row k => match layout.cell v with
    | .gate gate =>
      if row.val < 2 ^ gate.arity then
        let colours := colourWord gate.arity row.val
        let labelAt := fun j => active (gate.input j).position
        if (List.finRange gate.arity).all (fun j => colours j == labelColour (labelAt j)) then
          bitPower (active v k) +
            ∑ j, sourceTwoPad matrix (labelAt j)
              (padColumn (gate.input j).useIndex (otherColourCode colours j) k)
        else bracketElement F .two κ d (fresh index)
      else 0
    | _ => 0
  | .mask =>
    match (List.finRange o).find? (fun j => layout.output j == v) with
    | some j => bitPower (output j ^^ labelColour (active v))
    | none => 0

end

def garblingTerminalLaw (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (output : def_bits o) : PMF (GarblingView F κ q ellP) :=
  (F.setup κ).bind fun d =>
    (uniformOfFintype (Matrix (Fin 2) (Fin (wB ellP)) (F.Scalar κ d))).bind fun matrix =>
      (garblingWordLaw q (ellM ellP)).bind fun active =>
        (uniformOfFintype (Sharing.OpeningIndex q ellP → F.Scalar κ d)).map fun fresh =>
          let power := def_bracket F .two κ d matrix
          ⟨d, ⟨terminalGarblingScalar layout output active power fresh, power⟩⟩

end Obfuscation.FE1

end
