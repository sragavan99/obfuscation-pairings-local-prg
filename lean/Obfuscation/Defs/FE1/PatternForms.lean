module

public import Obfuscation.Defs.FE1.SharingParameters
public import Obfuscation.Defs.Bilinear.BilinearForm
public import Obfuscation.Defs.Bilinear.State
public import Obfuscation.Defs.OutputMatrix.Offsets
public import Obfuscation.Defs.Quad

/-!
Provenance: new-here — `lem:pattern-forms`.

Each template has six publicly ordered output-matrix slots, including
unused padding reads at the first type of share zero at the cell. Each
slot has its own row and column maps and its d seed addresses. Every
pattern within a template uses these maps. Different templates are
compiled separately. Compiling the coefficient of a numerical emission evaluates its public table at
the two values of its single possible input-share bit. The coefficients
for raw mask bits are summed in the one aggregate column per scalar.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling OpenPower Sharing

abbrev PrefixRows (q shares nG : ℕ) := Fin shares → Fin (Routing.M q) → SPRG.Row nG

abbrev SeedColumns (q shares types nG : ℕ) :=
  Fin shares → Fin types → Fin (Routing.M q) → def_bits nG

abbrev RootPattern (arity : ℕ) := def_bits (6 * arity)

variable {q ellP W h S₀ XLen arity nG n₁ n₂ : ℕ}

def slotCode (slot : TemplateSlot q ellP W h S₀) : ℕ :=
  (slot.1.val * outputTypeCount q ellP W h S₀ + slot.2.1.val) * (1 + Routing.bM q) +
    (LocalVariables.offsetEquiv q slot.2.2).val

def firstTemplateSlot (q ellP W h S₀ : ℕ) : TemplateSlot q ellP W h S₀ :=
  (0, outputSlot q ellP W h S₀ (.inl (.inl 0)), none)

def templateSlotList (template : Sharing.Template q ellP W h S₀) :
    List (TemplateSlot q ellP W h S₀) :=
  (templateSlots template).toList.mergeSort (fun a b => decide (slotCode a ≤ slotCode b))

def paddedTemplateSlot (template : Sharing.Template q ellP W h S₀) (i : Fin 6) :
    TemplateSlot q ellP W h S₀ :=
  (templateSlotList template)[i.val]?.getD (firstTemplateSlot q ellP W h S₀)

def patternAddress (template : Sharing.Template q ellP W h S₀)
    (wire : PrefixRows q (h + 1) nG) (hn : 0 < nG) :
    Bilinear.Addresses (6 * arity) (Routing.M q) nG :=
  fun p row =>
    let slot := paddedTemplateSlot template p.divNat
    let r := OutputMatrix.rowPermutation q (Routing.offsetCode slot.2.2) row
    let W := wire slot.1 r
    if ha : p.modNat.val < W.arity then W.addresses ⟨p.modNat.val, ha⟩ else ⟨0, hn⟩

def patternArrays (template : Sharing.Template q ellP W h S₀)
    (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (pattern : RootPattern arity) : Bilinear.Arrays (6 * arity) (Routing.M q) nG :=
  fun p address column =>
    let slot := paddedTemplateSlot template p.divNat
    let j := OutputMatrix.columnPermutation q (Routing.offsetCode slot.2.2) column
    if seeds slot.1 slot.2.1 j address = pattern p then 1 else 0

def rootCount (q ellP W h S₀ arity : ℕ) : ℕ := templateCount q ellP W h S₀ * 2 ^ (6 * arity)

def rootOrdinal (q ellP W h S₀ arity : ℕ) :
    (Sharing.Template q ellP W h S₀ × RootPattern arity) ≃ Fin (rootCount q ellP W h S₀ arity) :=
  (Equiv.prodCongr (templateOrdinal _ _ _ _ _) (Cslib.BitString.equivFin _)).trans finProdFinEquiv

def rootAddress (wire : PrefixRows q (h + 1) nG) (hn : 0 < nG)
    (root : Fin (rootCount q ellP W h S₀ arity)) :
    Bilinear.Addresses (6 * arity) (Routing.M q) nG :=
  patternAddress ((rootOrdinal q ellP W h S₀ arity).symm root).1 wire hn

def rootArrays (seeds : SeedColumns q (h + 1) (outputTypeCount q ellP W h S₀) nG)
    (root : Fin (rootCount q ellP W h S₀ arity)) :
    Bilinear.Arrays (6 * arity) (Routing.M q) nG :=
  let (template, pattern) := (rootOrdinal q ellP W h S₀ arity).symm root
  patternArrays template seeds pattern

/-- Apply just one of the six public PRG tables to the seed pattern. -/
def patternSlotBit (wire : PrefixRows q (h + 1) nG) (cell : SharingCell (Routing.M q))
    (template : Sharing.Template q ellP W h S₀) (pattern : RootPattern arity) (r : Fin 6) : Bool :=
  let slot := paddedTemplateSlot template r
  let row := OutputMatrix.rowPermutation q (Routing.offsetCode slot.2.2) cell.1
  let W := wire slot.1 row
  if ha : W.arity = arity then W.table (fun i => pattern (finProdFinEquiv (r, Fin.cast ha i)))
  else false

/-- Set the template's possible input-share bit and the six outputs it reads. All
other entries of this temporary assignment are irrelevant to that template. -/
def patternValue (data : Sharing.SharingPublic q ellP W h S₀ XLen) (wire : PrefixRows q (h + 1) nG)
    (cell : SharingCell (Routing.M q)) (template : Sharing.Template q ellP W h S₀)
    (pattern : RootPattern arity) (beta : Bool) : ℤ :=
  let input := templateInputRead data cell template
  let xs : SharingInputShares XLen (h + 1) := fun u x =>
    if input = some (u, x) then bitValue beta else 0
  let reads := List.finRange 6
  let output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q) :=
    fun u typ j i =>
      let r := reads.find? fun r => templateSlotAt cell (paddedTemplateSlot template r) == (u, typ, i, j)
      r.elim false (patternSlotBit wire cell template pattern)
  (templateValue data xs output cell template).val

def rootFirstList (xs : SharingInputShares XLen (h + 1)) (left : Fin n₁ → ℤ) :
    Fin (((h + 1) * XLen + 1) * n₁) → ℤ :=
  fun i =>
    let (block, a) := finProdFinEquiv.symm i
    let bit : ℤ := Fin.cases 1 (fun j =>
      let (share, input) := finProdFinEquiv.symm j
      ((xs share input).val : ℤ)) block
    bit * left a

abbrev PatternCoefficients (q ellP W h S₀ arity n₁ n₂ : ℕ) :=
  Fin (rootCount q ellP W h S₀ arity) → SharingCell (Routing.M q) → QuadForm ℤ n₁ n₂

abbrev RootColumnIndex (q ellP W h S₀ : ℕ) :=
  SharingCell (Routing.M q) × (Emission q ellP W h S₀ ⊕ Scalar q ellP)

def rootColumnCount (q ellP W h S₀ : ℕ) : ℕ :=
  (Routing.M q * Routing.M q) * (emittedTemplates q ellP W h S₀ + AM q ellP)

def rootColumnOrdinal (q ellP W h S₀ : ℕ) :
    RootColumnIndex q ellP W h S₀ ≃ Fin (rootColumnCount q ellP W h S₀) :=
  (Equiv.prodCongr finProdFinEquiv (((emissionOrdinal _ _ _ _ _).sumCongr
    (Equiv.refl _)).trans finSumFinEquiv)).trans finProdFinEquiv

def rootColumn (data : Sharing.SharingPublic q ellP W h S₀ XLen) (wire : PrefixRows q (h + 1) nG)
    (coeff : PatternCoefficients q ellP W h S₀ arity n₁ n₂)
    (column : RootColumnIndex q ellP W h S₀) :
    QuadForm ℤ (((h + 1) * XLen + 1) * n₁) n₂ :=
  fun ij =>
    let (block, a) := finProdFinEquiv.symm ij.1
    let cell := column.1
    let contribution := fun (template : Sharing.Template q ellP W h S₀) (pattern : RootPattern arity)
        (beta : Bool) =>
      patternValue data wire cell template pattern beta *
        coeff (rootOrdinal _ _ _ _ _ _ (template, pattern)) cell (a, ij.2)
    match column.2 with
    | .inl emitted =>
      let template := Sum.inl emitted
      let input := (templateInputRead data cell template).map
        (fun x => (finProdFinEquiv x).succ)
      if block = 0 then ∑ p : RootPattern arity, contribution template p false
      else if input = some block then
        ∑ p : RootPattern arity, (contribution template p true - contribution template p false)
      else 0
    | .inr scalar =>
      if block = 0 then
        ∑ u : Fin (h + 1), ∑ j : Fin (maskWidth ellP W),
          (2 : ℤ) ^ j.val * ∑ p : RootPattern arity,
            contribution (.inr (u, maskType scalar j)) p false
      else 0

end Obfuscation.FE1

end
