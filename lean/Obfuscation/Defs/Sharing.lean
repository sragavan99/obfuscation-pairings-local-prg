module

public import Obfuscation.Defs.Formula
public import Obfuscation.Defs.LocalVariables.Basic
public import Obfuscation.Defs.Sharing.ConnectorTrees
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Sigma
public import CslibFrontier.Languages.Probabilistic.Sharing

/-!
Provenance: new-here — `def:sharing`.

Share `X` once globally across `h_s` shares. Use the share's bits of the output
matrix for the free entries of `U₀` and `ζ`. Each middle entry has `1 + J_loc`
positions. At position zero it holds a constant in share zero, or the global
input bit's additive shares. Each local variable has a fixed type-and-offset
position. A wire coin uses all shares and a raw mask bit uses its designated
share. Other entries are zero. Each term multiplies its three factors, and
each connector starts at zero. Equation (3) adds the incident edge bits from
the fresh slots of the corresponding shares. The sharing definitions reuse
the cell transcript and additive input-share types.
-/

@[expose] public section

namespace Obfuscation

abbrev SharingTranscript (M a : ℕ) := SharingCell M → Fin a → ZMod 2

abbrev SharingInputShares (N shares : ℕ) := Fin shares → Fin N → ZMod 2

def sharingConstant {h : ℕ} (u : Fin (h + 1)) (bit : ZMod 2) : ZMod 2 :=
  if u = 0 then bit else 0

end Obfuscation

namespace Obfuscation.Sharing

open ExpGarbling LocalVariables OpenPower Routing
open scoped BigOperators

abbrev SharingViewIndex (M a n h j : ℕ) :=
  SharingCell M × Fin a × SharingPosition n × ScalarVertex n h j

abbrev SharingView (M a n h j : ℕ) :=
  SharingCell M → Fin a → SharingPosition n → ScalarVertex n h j → ZMod 2

abbrev EmissionTemplate (a n h j : ℕ) := Fin a × SharingPosition n × ScalarVertex n h j

abbrev RawTemplate (q ellP W h : ℕ) := Fin (h + 1) × Fin (maskTypeCount q ellP W)

abbrev Template (q ellP W h S₀ : ℕ) :=
  EmissionTemplate (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W)
    ⊕ RawTemplate q ellP W h

/-- The `l²` mask reserve and a separate tree-edge reserve for every scalar. -/
abbrev FormulaSlot (n h j : ℕ) :=
  Fin (sharingMaskBlock n) ⊕ (SharingPosition n × TreeEdge (connectorLeafCount n h j))

def formulaSlotCount (n h j : ℕ) : ℕ :=
  sharingMaskBlock n + scalarCount n * treeEdgeCount (connectorLeafCount n h j)

def formulaSlotIndex (n h j : ℕ) : FormulaSlot n h j ≃ Fin (formulaSlotCount n h j) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr finProdFinEquiv
    (treeEdgeIndex _)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Exact per-cell type count in one share's array. -/
def outputTypeCount (q ellP W h S₀ : ℕ) : ℕ :=
  wireCoinCount q ellP + maskTypeCount q ellP W +
    encodedBitCount q ellP W (h + 1) * formulaSlotCount (formulaPaddingIndex S₀) h (JLoc q ellP W)

theorem slotPrefixFits (q ellP W h S₀ : ℕ) :
    wireCoinCount q ellP + maskTypeCount q ellP W ≤ outputTypeCount q ellP W h S₀ :=
  Nat.le_add_right _ _

/-- Different formula indices and different positions within a formula use distinct slots. -/
def formulaSlot {q ellP W h S₀ : ℕ} (f : Fin (encodedBitCount q ellP W (h + 1)))
    (slot : FormulaSlot (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    Fin (outputTypeCount q ellP W h S₀) :=
  Fin.natAdd (wireCoinCount q ellP + maskTypeCount q ellP W)
    (finProdFinEquiv (f, formulaSlotIndex _ _ _ slot))

/-- The three consecutive blocks in a share's per-cell array. -/
abbrev OutputSlot (q ellP W h S₀ : ℕ) :=
  (Fin (wireCoinCount q ellP) ⊕ Fin (maskTypeCount q ellP W)) ⊕
    (Fin (encodedBitCount q ellP W (h + 1)) × FormulaSlot (formulaPaddingIndex S₀) h (JLoc q ellP W))

/-- Map each block to its physical output type using the maps that read the array. -/
def outputSlot (q ellP W h S₀ : ℕ) : OutputSlot q ellP W h S₀ → Fin (outputTypeCount q ellP W h S₀)
  | .inl (.inl typ) => typ.castLE (Nat.le_trans (Nat.le_add_right _ _) (slotPrefixFits q ellP W h S₀))
  | .inl (.inr typ) => maskSlot (slotPrefixFits q ellP W h S₀) typ
  | .inr (f, slot) => formulaSlot f slot

/-- The formulas for all bits of `y`, one per cell and bit, share the cap `S₀`. -/
structure SharingPublic (q ellP W h S₀ XLen : ℕ) where
  formula : SharingCell (Routing.M q) → Fin (encodedBitCount q ellP W (h + 1)) →
    def_formula (variableCount q ellP W (h + 1) XLen)
  size_le : ∀ cell f, (formula cell f).size ≤ S₀
  fits : ∀ cell f, (formula cell f).vertexCount ≤ formulaPaddingIndex S₀ + 2

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert the one global message and sample the final share by the library completion. -/
def sharingInputSplit {XLen h : ℕ} (X : def_bits XLen) (coins : SharingInputShares XLen h) :
    SharingInputShares XLen (h + 1) :=
  Cslib.ProbComp.completeShares (h + 1) (bitValue ∘ X) coins

def slotBit {M hS P₀ : ℕ} (output : OutputMatrix hS P₀ M)
    (u : Fin hS) (slot : Fin P₀) (cell : SharingCell M) : ZMod 2 :=
  bitValue (output u slot cell.2 cell.1)

section

variable {q ellP W h S₀ XLen : ℕ}

abbrev formulaMaskSlot (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀)) : Fin (outputTypeCount q ellP W h S₀) :=
  formulaSlot f (.inl (Fin.castLE (sharingPositionCount_le_maskBlock _) (finProdFinEquiv p)))

/-- A reserved mask address uses its coordinates in the per-formula `l²` block. -/
def maskAt (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (u : Fin (h + 1)) (p : SharingPosition (formulaPaddingIndex S₀)) : ZMod 2 :=
  slotBit output u (formulaMaskSlot f p) cell

/-- Each edge in each tree uses the current share and the scalar's own edge block. -/
def edgeAt (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (u : Fin (h + 1)) (p : SharingPosition (formulaPaddingIndex S₀))
    (edge : TreeEdge (connectorLeafCount (formulaPaddingIndex S₀) h (JLoc q ellP W))) : ZMod 2 :=
  slotBit output u (formulaSlot f (.inr (p, edge))) cell

def readRawTemplate (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (cell : SharingCell (Routing.M q)) (entry : RawTemplate q ellP W h) : ZMod 2 :=
  slotBit output entry.1 (maskSlot (slotPrefixFits q ellP W h S₀) entry.2) cell

def sharingDescriptor (data : SharingPublic q ellP W h S₀ XLen)
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    FormulaSystemDescriptor (variableCount q ellP W (h + 1) XLen) (formulaPaddingIndex S₀) :=
  formulaSystemDesc (data.formula cell f) (formulaPaddingIndex S₀) (data.fits cell f)

/-- Split one middle atom among its formal positions and shares. -/
def sharingMiddleAtom (inputShares : SharingInputShares XLen (h + 1))
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (site : Site q) (u : Fin (h + 1)) (t : Fin (JLoc q ellP W + 1)) :
    FormulaAtom (variableCount q ellP W (h + 1) XLen) → ZMod 2
  | .constant bit => if t = 0 then sharingConstant u bit else 0
  | .variable i =>
    let entry := variableEquiv q ellP W (h + 1) XLen i
    if t = middlePosition entry then
      match entry with
      | .inl global => inputShares u global
      | .inr entry => bitValue (localShareBit (slotPrefixFits q ellP W h S₀) output site u entry)
    else 0

end

section

variable {n h j : ℕ}

/-- Constants belong to share zero and the strict upper entries use the free slots. -/
def sharingLeft (mask : Fin (h + 1) → SharingPosition n → ZMod 2)
    (u : Fin (h + 1)) : FormulaSquare n :=
  fun i k =>
    if i < k then mask u (i, k.castSucc)
    else if i = k then sharingConstant u 1 else 0

def sharingShift (mask : Fin (h + 1) → SharingPosition n → ZMod 2)
    (u : Fin (h + 1)) : FormulaVector n :=
  Fin.cons 0 fun i => mask u (i.succ, Fin.last (n + 1))

def sharingRight (mask : Fin (h + 1) → SharingPosition n → ZMod 2)
    (u : Fin (h + 1)) : Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2) :=
  fun i k => Fin.lastCases (Fin.lastCases (sharingConstant u 1) (fun _ => 0) k)
    (fun i' => Fin.lastCases (sharingShift mask u i')
      (fun k' => if i' = k' then sharingConstant u 1 else 0) k) i

/-- Connector vertices start at zero, and each term uses its own three indexed factors. -/
def sharingInitial (left : Fin (h + 1) → FormulaSquare n)
    (middle : Fin (h + 1) → Fin (j + 1) → FormulaSystem n)
    (right : Fin (h + 1) → Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2))
    (p : SharingPosition n) : ScalarVertex n h j → ZMod 2
  | .inl ((inner, t), (r₁, r₂, r₃)) =>
    left r₁ p.1 inner.1 * middle r₂ t inner.1 inner.2 * right r₃ inner.2 p.2
  | .inr _ => 0

/-- Equation (3) for a fixed scalar's term or connector vertex. -/
def sharingEmitAt (initial : ScalarVertex n h j → ZMod 2)
    (pads : Fin (h + 1) → TreeEdge (connectorLeafCount n h j) → ZMod 2)
    (v : ScalarVertex n h j) : ZMod 2 :=
  initial v + ∑ u, connectorIncidence u (pads u) v

end

section

variable {q ellP W h S₀ XLen : ℕ}

def sharingEmit (data : SharingPublic q ellP W h S₀ XLen)
    (inputShares : SharingInputShares XLen (h + 1))
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q)) :
    SharingView (Routing.M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W) :=
  fun cell f p =>
    let H := sharingDescriptor data cell f
    let mask := maskAt output cell f
    let middle : Fin (h + 1) → Fin (JLoc q ellP W + 1) → FormulaSystem (formulaPaddingIndex S₀) :=
      fun u t i k => sharingMiddleAtom inputShares output (gridSite cell.1 cell.2) u t (H i k)
    sharingEmitAt (sharingInitial (sharingLeft mask) middle (sharingRight mask) p)
      (fun u => edgeAt output cell f u p)

/-- An output-matrix coordinate records its share, type and (row, column) address. -/
abbrev TemplateOutputRead (q ellP W h S₀ : ℕ) :=
  Fin (h + 1) × Fin (outputTypeCount q ellP W h S₀) × SharingCell (Routing.M q)

/-- A fixed slot consists of a share, a type and an offset from the current cell. -/
abbrev TemplateSlot (q ellP W h S₀ : ℕ) :=
  Fin (h + 1) × Fin (outputTypeCount q ellP W h S₀) × Offset q

/-- Interpret a template's slot at the indicated cell. -/
def templateSlotAt (cell : SharingCell (Routing.M q))
    (slot : TemplateSlot q ellP W h S₀) : TemplateOutputRead q ellP W h S₀ :=
  let (u, typ, offset) := slot
  let site := applyOffset offset (gridSite cell.1 cell.2)
  (u, typ, (site.row, site.column))

def readTemplateOutput (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (r : TemplateOutputRead q ellP W h S₀) : Bool :=
  output r.1 r.2.1 r.2.2.2 r.2.2.1

/-- In an active position the middle factor uses one local coordinate or one global input share bit. -/
def templateMiddleRead (data : SharingPublic q ellP W h S₀ XLen)
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    Option (TemplateOutputRead q ellP W h S₀ ⊕ (Fin (h + 1) × Fin XLen)) :=
  match v with
  | .inr _ => none
  | .inl ((inner, t), (_, u, _)) =>
    match sharingDescriptor data cell f inner.1 inner.2 with
    | .constant _ => none
    | .variable i =>
      let entry := variableEquiv q ellP W (h + 1) XLen i
      if t = middlePosition entry then
        match entry with
        | .inl index => some (.inr (u, index))
        | .inr localVar =>
          (shareRead (slotPrefixFits q ellP W h S₀) u localVar).map fun (typ, offset) =>
            .inl (templateSlotAt cell (u, typ, offset))
      else none

/-- The formal middle position fixes its possible local read. A raw mask
position can be used only if the formula variable names the term's middle share. -/
def templateMiddleSlot (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    Option (TemplateSlot q ellP W h S₀) :=
  match v with
  | .inr _ => none
  | .inl ((_, t), (_, u, _)) => Fin.cases none (fun i =>
    let localVar : LocalVariable q ellP W (h + 1) := match finSumFinEquiv.symm i with
      | .inl wire => .inl ((wireVariableEquiv q ellP).symm wire)
      | .inr typ => .inr (u, typ)
    (shareRead (slotPrefixFits q ellP W h S₀) u localVar).map fun (typ, offset) => (u, typ, offset)) t

/-- The left mask coordinate is always assigned to a term. Assign the shift
coordinate for a right factor on any row other than the last. A public or
zero matrix entry may ignore its assigned coordinate. -/
def templateMaskSlots (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    Finset (TemplateSlot q ellP W h S₀) :=
  match v with
  | .inr _ => ∅
  | .inl ((inner, _), (r₁, _, r₃)) =>
    let rightSlot : Option (TemplateSlot q ellP W h S₀) := Fin.lastCases none (fun i =>
      some (r₃, formulaMaskSlot f (i, Fin.last _), none)) inner.2
    insert (r₁, formulaMaskSlot f (p.1, inner.1.castSucc), none) rightSlot.toFinset

/-- Every incident edge is assigned its share and reserved formula slot at identity offset. -/
def templateEdgeSlots (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    Finset (TemplateSlot q ellP W h S₀) :=
  (Finset.univ.sigma fun u => incidentEdges u v).image fun e =>
    (e.1, formulaSlot f (.inr (p, e.2)), none)

def templateMaskReads (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    Finset (TemplateOutputRead q ellP W h S₀) :=
  (templateMaskSlots f p v).image (templateSlotAt cell)

def templateEdgeReads (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    Finset (TemplateOutputRead q ellP W h S₀) :=
  (templateEdgeSlots f p v).image (templateSlotAt cell)

/-- Possible output-matrix slots, fixed by the template at every cell. -/
def templateSlots : Template q ellP W h S₀ → Finset (TemplateSlot q ellP W h S₀)
  | .inl (f, p, v) =>
    (templateMaskSlots f p v ∪ (templateMiddleSlot v).toFinset) ∪ templateEdgeSlots f p v
  | .inr (u, typ) => {(u, maskSlot (slotPrefixFits q ellP W h S₀) typ, none)}

/-- The publicly assigned coordinates of either a numerical emission or one raw mask bit. -/
def templateOutputReads (data : SharingPublic q ellP W h S₀ XLen)
    (cell : SharingCell (Routing.M q)) :
    Template q ellP W h S₀ → Finset (TemplateOutputRead q ellP W h S₀)
  | .inl (f, p, v) =>
    let middle := (templateMiddleRead data cell f v).bind fun r => r.elim some (fun _ => none)
    (templateMaskReads cell f p v ∪ middle.toFinset) ∪ templateEdgeReads cell f p v
  | .inr (u, typ) => {(u, maskSlot (slotPrefixFits q ellP W h S₀) typ, cell)}

/-- The only possible global input read belongs to an active middle factor. -/
def templateInputRead (data : SharingPublic q ellP W h S₀ XLen)
    (cell : SharingCell (Routing.M q)) : Template q ellP W h S₀ → Option (Fin (h + 1) × Fin XLen)
  | .inl (f, _, v) => (templateMiddleRead data cell f v).bind fun r => r.elim (fun _ => none) some
  | .inr _ => none

/-- The bit emitted by a numerical template or contributed by a raw mask-bit template. -/
def templateValue (data : SharingPublic q ellP W h S₀ XLen)
    (inputShares : SharingInputShares XLen (h + 1))
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (cell : SharingCell (Routing.M q)) : Template q ellP W h S₀ → ZMod 2
  | .inl (f, p, v) => sharingEmit data inputShares output cell f p v
  | .inr entry => readRawTemplate output cell entry

/-- `def:sharing` constructs the emissions from one global split and the output matrix. -/
def def_sharing (data : SharingPublic q ellP W h S₀ XLen) (X : def_bits XLen)
    (coins : SharingInputShares XLen h)
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q)) :
    SharingView (Routing.M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W) :=
  sharingEmit data (sharingInputSplit X coins) output

def sharingMaskedSystem (data : SharingPublic q ellP W h S₀ XLen) (X : def_bits XLen)
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    FormulaSystem (formulaPaddingIndex S₀) :=
  let atCell := fieldAssignment (slotPrefixFits q ellP W h S₀) output (gridSite cell.1 cell.2) X
  let H := def_formula_system (data.formula cell f) (formulaPaddingIndex S₀) (data.fits cell f) atCell
  let mask := maskAt output cell f
  let left := triangularMaskU fun ij => ∑ u, mask u (ij.val.1, ij.val.2.castSucc)
  let shift := triangularMaskShift fun i => ∑ u, mask u (i.succ, Fin.last _)
  triangularMask H left shift

def sharingTranscript (data : SharingPublic q ellP W h S₀ XLen) (X : def_bits XLen)
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q)) :
    SharingTranscript (Routing.M q) (encodedBitCount q ellP W (h + 1)) :=
  fun cell f => (data.formula cell f).eval
    (fieldAssignment (slotPrefixFits q ellP W h S₀) output (gridSite cell.1 cell.2) X)

end

def sharingRecombine {M a n h j : ℕ} (view : SharingView M a n h j)
    (cell : SharingCell M) (f : Fin a) : FormulaSystem n :=
  fun i k => ∑ v, view cell f (i, k) v

def sharingDecode {M a n h j : ℕ} (view : SharingView M a n h j) : SharingTranscript M a :=
  fun cell f => formulaSolve (sharingRecombine view cell f) 0

end Obfuscation.Sharing

end
