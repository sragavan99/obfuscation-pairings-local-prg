module

public import Obfuscation.Defs.Routing.Layout
public import Obfuscation.Defs.Indist
public import Obfuscation.Defs.Pairing
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Probability.PMF.ExactCoupling
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Provenance: new-here — `def:exp-garbling`.

At depth zero let ℓm = 2ℓp + 1, wB = 6 · 32 · ℓm, and NB = 2 · wB · ℓp.
Encryption joins x to NB fresh fair bits to give X and reads those bits as a
2 × wB array B of ℓp-bit unsigned integers. Its tape is drawn independently
of all quadratic setup matrices, using `Cslib.Probability.PMF.indepCoupling`.
The extra transmitted field is [B]₂. The root instantiation takes the width
ℓp = Cₚκ + 2W⁴ from `lem:group-params`. The integer transcript
and its decoding are defined for any given width.

Each routed wire has two pairs of ℓp-bit words and one mask bit, taken bitwise
by XOR across the hS shares at the wire's own address. The label for b is the
pair of words for b followed by b XOR the mask. The pad stream of the pair is
its integer matrix product with B. This construction uses label-linear pads
in the exponent after [GHV10, HvdHJ25].
The ℓm-column intervals are indexed by the use number in 0–5 and by the other
input colours in port order, zero-padded to five bits. At each cell reserve
n_trk(65ℓm + 1) scalar coordinates, with n_trk given by `Routing.D`. Each track has
ℓm active-source coordinates, 64ℓm gate-row coordinates, and one designated
output mask. A gate row for colours c uses the semantic inputs c XOR their
masks. Each coordinate equals the indicated output-label bit plus the sum of
the incoming pads at the selected columns, as in `eq:exp-row`. Unused coordinates are
zero. Repeated output reads share the same mask coordinate.

The raw words use little-endian bits, the B tape is ordered by row, column,
then bit. Tracks are enumerated by track number. Within a track the gate
row index is the little-endian colour tuple. The paper leaves these orders
open; they are explicit choices of the Lean formalization.
`Cslib.BitString.equivBitVec` supplies the unsigned word representation. The
output matrix is a plain array in share, type, column, row order. In the selected form, a zero source
carries an active label for the constant zero. In the complete form, a
constant table on the listed inputs gives the zero value.
-/

@[expose] public section

namespace Obfuscation.ExpGarbling

open Routing

abbrev ellM (ellP : ℕ) : ℕ := 2 * ellP + 1
abbrev wB (ellP : ℕ) : ℕ := 6 * 32 * ellM ellP
abbrev NB (ellP : ℕ) : ℕ := 2 * wB ellP * ellP
abbrev wireCoinWidth (ellP : ℕ) : ℕ := 4 * ellP + 1
abbrev wireCoinCount (q ellP : ℕ) : ℕ := D q * wireCoinWidth ellP
abbrev wireScalars (ellP : ℕ) : ℕ := 65 * ellM ellP + 1
abbrev AM (q ellP : ℕ) : ℕ := D q * wireScalars ellP

abbrev Scalar (q ellP : ℕ) := Fin (AM q ellP)
abbrev OutputMatrix (hS P0 m : ℕ) := Fin hS → Fin P0 → Fin m → Fin m → Bool
abbrev BMatrix (ellP : ℕ) := Matrix (Fin 2) (Fin (wB ellP)) ℕ
abbrev WireCoins (q ellP : ℕ) := Position q → def_bits (wireCoinWidth ellP)
abbrev Label (ellP : ℕ) := def_bits (ellM ellP)

/-- Little-endian conversion of a bit string to a fixed-width unsigned word. -/
def wordVector {n : ℕ} (bits : def_bits n) : BitVec n :=
  Cslib.BitString.equivBitVec bits

def wordValue {n : ℕ} (bits : def_bits n) : ℕ := (wordVector bits).toNat

theorem wordValue_lt {n : ℕ} (bits : def_bits n) : wordValue bits < 2 ^ n :=
  (wordVector bits).isLt

def rawBBitIndex {ellP : ℕ} (i : Fin 2) (j : Fin (wB ellP)) (k : Fin ellP) : Fin (NB ellP) :=
  finProdFinEquiv (finProdFinEquiv (i, j), k)

def matrixB {ellP : ℕ} (rawB : def_bits (NB ellP)) : BMatrix ellP :=
  fun i j => wordValue fun k : Fin ellP => rawB (rawBBitIndex i j k)

def globalMessage {n ellP : ℕ} (x : def_bits n) (rawB : def_bits (NB ellP)) :
    def_bits (n + NB ellP) := bitsAppend x rawB

/-- An explicit independent draw of the B tape beside the quadratic setup. -/
noncomputable def sampleBWithSetup {Setup : Type} (setup : PMF Setup) (ellP : ℕ) :
    PMF (Setup × def_bits (NB ellP)) :=
  Cslib.Probability.PMF.indepCoupling setup (uniformBits (NB ellP))

/-- The extra ciphertext field, as group elements in the existing bracket notation. -/
def sentB (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {ellP : ℕ}
    (rawB : def_bits (NB ellP)) : Matrix (Fin 2) (Fin (wB ellP)) (F.Carrier .two κ d) :=
  def_bracket F .two κ d (fun i j => (matrixB rawB i j : F.Scalar κ d))

def wireCoinSlot {q ellP : ℕ} (track : Track q) (k : Fin (wireCoinWidth ellP)) :
    Fin (wireCoinCount q ellP) := finProdFinEquiv (track.number, k)

def shareWireCoin {q ellP hS P0 : ℕ} (output : OutputMatrix hS P0 (M q))
    (reserve : wireCoinCount q ellP ≤ P0) (r : Fin hS) (v : Position q)
    (k : Fin (wireCoinWidth ellP)) : Bool :=
  output r ((wireCoinSlot v.track k).castLE reserve) v.site.column v.site.row

/-- The wire reads each coin bit at its own address in all shares. -/
def wireCoins {q ellP hS P0 : ℕ} (output : OutputMatrix hS P0 (M q))
    (reserve : wireCoinCount q ellP ≤ P0) : WireCoins q ellP :=
  fun v k => (List.finRange hS).foldl (fun b r => b ^^ shareWireCoin output reserve r v k) false

def labelCoinIndex {ellP : ℕ} (b : Bool) (i : Fin 2) (k : Fin ellP) :
    Fin (wireCoinWidth ellP) :=
  Fin.castSucc (finProdFinEquiv (finProdFinEquiv (if b then (1 : Fin 2) else 0, i), k))

def maskCoinIndex (ellP : ℕ) : Fin (wireCoinWidth ellP) := Fin.last (4 * ellP)

def wireMask {q ellP : ℕ} (coins : WireCoins q ellP) (v : Position q) : Bool :=
  coins v (maskCoinIndex ellP)

def label {q ellP : ℕ} (coins : WireCoins q ellP) (v : Position q) (b : Bool) : Label ellP :=
  Fin.addCases (fun k : Fin (2 * ellP) => coins v (labelCoinIndex b k.divNat k.modNat))
    (fun _ : Fin 1 => b ^^ wireMask coins v)

def labelWord {ellP : ℕ} (lab : Label ellP) (i : Fin 2) : def_bits ellP :=
  fun k => lab (Fin.castSucc (finProdFinEquiv (i, k)))

def labelColour {ellP : ℕ} (lab : Label ellP) : Bool := lab (Fin.last (2 * ellP))

def colourCode {n : ℕ} (c : def_bits n) : Fin (2 ^ n) := (wordVector c).toFin

def colourWord (n : ℕ) (i : ℕ) : def_bits n := pairingNatWord n i

/-- Skip the selected port and zero-pad the remaining colours to five bits. -/
def otherColourCode {n : ℕ} (colours : def_bits n) (j : Fin n) : Fin 32 :=
  colourCode fun (k : Fin 5) =>
    let port := if k.val < j.val then k.val else k.val + 1
    if h : port < n then colours ⟨port, h⟩ else false

/-- The interval indexed by the fixed use number and the other colours. -/
def padColumn {ellP : ℕ} (occ : Fin 6) (other : Fin 32) (k : Fin (ellM ellP)) :
    Fin (wB ellP) := finProdFinEquiv (finProdFinEquiv (occ, other), k)

def pad {ellP : ℕ} (lab : Label ellP) (B : BMatrix ellP) (col : Fin (wB ellP)) : ℕ :=
  ∑ i, wordValue (labelWord lab i) * B i col

/-- Equation `eq:exp-row` for one colour tuple and one output-label bit. -/
def gateRowExponent {q ellP : ℕ} {v : Position q} (coins : WireCoins q ellP)
    (B : BMatrix ellP) (g : Gate v) (colours : def_bits g.arity) (k : Fin (ellM ellP)) : ℕ :=
  let inputBit := fun j => colours j ^^ wireMask coins (g.input j).position
  let labelBit := label coins v (g.table inputBit) k
  labelBit.toNat + ∑ j, pad (label coins (g.input j).position (inputBit j)) B
    (padColumn (g.input j).useIndex (otherColourCode colours j) k)

/-- The fixed coordinates within one track. -/
inductive ScalarBand (ellP : ℕ) where
  | source (k : Fin (ellM ellP))
  | gate (row : Fin 64) (k : Fin (ellM ellP))
  | mask
  deriving DecidableEq

def scalarBandIndex {ellP : ℕ} (band : ScalarBand ellP) : Fin (wireScalars ellP) :=
  match band with
  | .source k => k.castLE (by simp only [wireScalars, ellM]; omega)
  | .gate row k => ⟨ellM ellP + (finProdFinEquiv (row, k)).val, by
      have h : (finProdFinEquiv (row, k)).val < 64 * ellM ellP := (finProdFinEquiv (row, k)).isLt
      change _ < 65 * ellM ellP + 1
      omega⟩
  | .mask => Fin.last (65 * ellM ellP)

def scalarIndex {q ellP : ℕ} (track : Track q) (band : ScalarBand ellP) : Scalar q ellP :=
  finProdFinEquiv (track.number, scalarBandIndex band)

def scalarTrack {q ellP : ℕ} (s : Scalar q ellP) : Track q := Track.ofNumber s.divNat

def scalarBandOfOrdinal {ellP : ℕ} (ordinal : Fin (wireScalars ellP)) : ScalarBand ellP :=
  let k := ordinal.val
  if h : k < ellM ellP then .source ⟨k, h⟩
  else if h : k < 65 * ellM ellP then
    let j : Fin (64 * ellM ellP) := ⟨k - ellM ellP, by omega⟩
    .gate j.divNat j.modNat
  else .mask

def scalarBand {q ellP : ℕ} (s : Scalar q ellP) : ScalarBand ellP :=
  scalarBandOfOrdinal s.modNat

/-- The active value at a source, including a zero source at unused positions. -/
def sourceValue {q n : ℕ} {v : Position q} (x : def_bits n) : Cell n v → Option Bool
  | .zero => some false
  | .const b => some b
  | .input j => some (x j)
  | .gate _ => none

/-- The designated output predicate ignores multiplicity of output reads. -/
def isOutput {q n o : ℕ} (layout : Layout q n o) (v : Position q) : Bool :=
  (List.finRange o).any fun j => decide (layout.output j = v)

/-- One scalar at the indicated wire and band. -/
def scalarExponentAt {q n o ellP : ℕ} (layout : Layout q n o) (coins : WireCoins q ellP)
    (x : def_bits n) (rawB : def_bits (NB ellP)) (v : Position q) (band : ScalarBand ellP) : ℕ :=
  match band with
  | .source k => ((sourceValue x (layout.cell v)).map (fun b => label coins v b k)).getD false |>.toNat
  | .gate row k =>
    match layout.cell v with
    | .gate g => if row.val < 2 ^ g.arity then
        gateRowExponent coins (matrixB rawB) g (colourWord g.arity row.val) k else 0
    | _ => 0
  | .mask => if isOutput layout v then (wireMask coins v).toNat else 0

/-- One flat cell coordinate with the whole pool of wire coins supplied by an accessor. -/
def scalarExponent {q n o ellP : ℕ} (layout : Layout q n o) (coins : WireCoins q ellP)
    (x : def_bits n) (rawB : def_bits (NB ellP)) (site : Site q) (s : Scalar q ellP) : ℕ :=
  scalarExponentAt layout coins x rawB ⟨scalarTrack s, site⟩ (scalarBand s)

/-- The raw exponent transcript derived from the common output matrix and the B tape. -/
def transcriptExponent {q n o ellP hS P0 : ℕ} (layout : Layout q n o)
    (output : OutputMatrix hS P0 (M q)) (reserve : wireCoinCount q ellP ≤ P0)
    (x : def_bits n) (rawB : def_bits (NB ellP)) : Site q → Scalar q ellP → ℕ :=
  scalarExponent layout (wireCoins output reserve) x rawB

/-- The power view of the scalar transcript, on either source side or the target side. -/
def scalarPowers (F : def_pairing) (side : PairingSide) (κ : ℕ) (d : F.Desc κ)
    {q ellP : ℕ} (exponents : Site q → Scalar q ellP → ℕ) :
    Site q → Scalar q ellP → F.Carrier side κ d :=
  fun site s => bracketElement F side κ d (exponents site s : F.Scalar κ d)

end Obfuscation.ExpGarbling

end
