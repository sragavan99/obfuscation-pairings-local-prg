module

public import Obfuscation.Defs.ExpGarbling.Basic

/-!
Provenance: new-here — `def:exp-garbling`.

Lean specifies the integer tape, the scalar transcript and the explicit
fixed index conventions in `ExpGarbling.Basic`. The ports supply the use indices.
The construction uses label-linear pads in the exponent after [GHV10, HvdHJ25].
Matrix brackets use the existing additive pairing representation
and reduce the unsigned integers only at the group interface. At depth zero
instantiate ℓp with Cₚκ + 2W⁴ from `lem:group-params`. The laws
hold at any given word width, including zero, where the B tape is empty and
label colours and mask bits still occupy their one-bit coordinates.
-/

@[expose] public section

namespace Obfuscation.Statements

open Routing ExpGarbling

/-- `def:exp-garbling` records the definition and the reservation laws of the
main garbling. For a routed circuit on n input bits let ℓm = 2ℓp + 1,
wB = 6 · 32 · ℓm, NB = 2 · wB · ℓp, and Am = n_trk(65ℓm + 1). Of the P₀ types
per share, the first n_trk(4ℓp + 1) hold the wire coins. The B tape has NB
independent fair bits independent of setup, and X is the concatenation of the
input and that tape. Each B entry is one distinct ℓp-bit word and its given
power is in source two. The active label consists of two raw words selected
by its semantic bit and a colour obtained by XOR with the wire mask. The
words and masks are the XORs of the respective bits of all shares at the
wire's own address. Track and coin indices biject onto the reserved types.
The label coordinates distinguish the two vectors, both words and their bits,
and are disjoint from the mask coordinate. Each use number and padded tuple of other colours has a
disjoint interval of ℓm B columns. For a fixed use and its own colour, the
other colours determine the full row. Each track reserves ℓm source bits,
64ℓm gate-row coordinates and one designated mask coordinate. For every
colour row and label coordinate the exponent is the output-label bit plus
the integer pads from the selected input labels and columns (`eq:exp-row`). Coordinates
outside the applicable bands or beyond the gate's rows are zero. A repeated
output uses its wire's mask without creating another coordinate. -/
def def_exp_garbling : Prop :=
  (∀ q ellP : ℕ,
    ellM ellP = 2 * ellP + 1 ∧ wB ellP = 6 * 32 * ellM ellP ∧
    NB ellP = 2 * wB ellP * ellP ∧ wireCoinCount q ellP = D q * (4 * ellP + 1) ∧
    AM q ellP = D q * (65 * ellM ellP + 1)) ∧
  (∀ (Setup : Type) (setup : PMF Setup) (ellP : ℕ) (a : Setup) (tape : def_bits (NB ellP)),
    sampleBWithSetup setup ellP (a, tape) = setup a * uniformBits (NB ellP) tape) ∧
  (∀ (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (n ellP : ℕ)
    (x : def_bits n) (tape : def_bits (NB ellP)),
    globalMessage x tape = bitsAppend x tape ∧
    Function.Bijective (fun i : Fin 2 × Fin (wB ellP) × Fin ellP =>
      rawBBitIndex i.1 i.2.1 i.2.2) ∧
    ∀ i j, matrixB tape i j = ∑ k : Fin ellP, (tape (rawBBitIndex i j k)).toNat * 2 ^ k.val ∧
      sentB F κ d tape i j = bracketElement F .two κ d (matrixB tape i j : F.Scalar κ d)) ∧
  (∀ (q ellP hS P0 : ℕ) (output : OutputMatrix hS P0 (M q))
    (reserve : wireCoinCount q ellP ≤ P0) (v : Position q),
    let coins := wireCoins output reserve
    let coinXor := fun j : Fin (wireCoinWidth ellP) => (List.finRange hS).foldl
      (fun sum r => sum ^^ output r ((wireCoinSlot v.track j).castLE reserve)
        v.site.column v.site.row) false
    (∀ b i k, labelWord (label coins v b) i k = coinXor (labelCoinIndex b i k)) ∧
    wireMask coins v = coinXor (maskCoinIndex ellP) ∧
    (∀ b, labelColour (label coins v b) = (b ^^ wireMask coins v))) ∧
  (∀ ellP : ℕ, Function.Bijective (fun i : Fin 6 × Fin 32 × Fin (ellM ellP) =>
    padColumn i.1 i.2.1 i.2.2)) ∧
  (∀ (n : ℕ), n ≤ 6 → ∀ (j : Fin n) (b : Bool),
    Function.Injective (fun c : {c : def_bits n // c j = b} => otherColourCode c.val j)) ∧
  (∀ q ellP : ℕ, Function.Bijective (fun i : Track q × ScalarBand ellP => scalarIndex i.1 i.2)) ∧
  (∀ (q n o ellP hS P0 : ℕ) (layout : Layout q n o)
    (output : OutputMatrix hS P0 (M q)) (reserve : wireCoinCount q ellP ≤ P0)
    (x : def_bits n) (tape : def_bits (NB ellP)) (v : Position q),
    let coins := wireCoins output reserve
    let scalar := fun band : ScalarBand ellP =>
      transcriptExponent layout output reserve x tape v.site (scalarIndex v.track band)
    (∀ k, scalar (.source k) =
      (((sourceValue x (layout.cell v)).map (fun b => label coins v b k)).getD false).toNat) ∧
    (∀ row k, scalar (.gate row k) =
      match layout.cell v with
      | .gate g =>
        if row.val < 2 ^ g.arity then
          let colours := colourWord g.arity row.val
          let b := fun j => colours j ^^ wireMask coins (g.input j).position
          (label coins v (g.table b) k).toNat + ∑ j,
            pad (label coins (g.input j).position (b j)) (matrixB tape)
              (padColumn (g.input j).useIndex (otherColourCode colours j) k)
        else 0
      | _ => 0) ∧
    scalar .mask = (if isOutput layout v then (wireMask coins v).toNat else 0)) ∧
  (∀ q ellP : ℕ, Function.Bijective (fun p : Track q × Fin (wireCoinWidth ellP) =>
    wireCoinSlot p.1 p.2)) ∧
  (∀ ellP : ℕ, Function.Injective (fun p : Bool × Fin 2 × Fin ellP =>
    labelCoinIndex p.1 p.2.1 p.2.2)) ∧
  (∀ (ellP : ℕ) (b : Bool) (i : Fin 2) (k : Fin ellP),
    labelCoinIndex b i k ≠ maskCoinIndex ellP)

end Obfuscation.Statements

end
