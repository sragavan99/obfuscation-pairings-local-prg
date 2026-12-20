module

public import Obfuscation.Defs.FE1.OrderComparison
public import Obfuscation.Defs.FE1.Selector

/-!
Provenance: new-here — `lem:selector`.

The auxiliary draw may use the private sums and the masked shares of the
earlier level. The local comparison assumes independence only from this
node's shifts, matrices and columns. In the paper (`lem:selector`) the
conditional auxiliary draw is also independent of the masks. The scheme
supplies that additional independence for the separate masked-share identity
in `lem:order`.

The real node samples exact field draws and repairs its matrices and columns.
The first change drops those repairs. The next laws replace a prefix of
matrix-product rows in the second source group of the receiving level.
In the last law each omission uses one independently uniform guess with the
correct payload there, including its flag, and independent uniform pairs
at all other guesses. The other guesses may therefore have zero flags.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped NNReal

variable {F : def_pairing} {κ r n : ℕ} {G C A : Type}

/-- Everything fixed before drawing this node's shifts, matrices and columns. -/
structure SelectorData (F : def_pairing) (κ r : ℕ) (G C A : Type) where
  old : F.Desc κ
  earlier : A
  sum : G × C → Fin (Bilinear.digitBase r ^ 2)
  base : G × C → QuadOmitted F κ old
  row : Fin 2 → F.Scalar κ old
  masks : G × C → SelectorMasks F κ old

/-- The source-two powers of both entries of each answer, in the receiving group. -/
abbrev SelectorPowers (F : def_pairing) (κ : ℕ) (next : F.Desc κ) (r : ℕ) (G C : Type) :=
  G × C → SelectorGuess r → SelectorPayloadBit F κ → Fin 2 → F.Carrier .two κ next

abbrev SelectorPayloads (F : def_pairing) (κ : ℕ) (G C : Type) :=
  G × C → def_bits (SelectorPayloadLength F κ)

def selectorComparisonCount (payloadLength grids digitBase : ℕ) : ℕ :=
  2 * payloadLength * grids * digitBase

def selectorRepairCharge (payloadLength grids matchings digitBase p : ℕ) : ℝ≥0 :=
  ((payloadLength * (2 * grids + matchings) * digitBase : ℕ) : ℝ≥0) / (p : ℝ≥0)

def selectorRowOrdinal {L g D : ℕ} (bit : Fin L) (grid : Fin g) (digit : Fin D) (entry : Fin 2) : ℕ :=
  ((bit.val * g + grid.val) * D + digit.val) * 2 + entry.val

/-- The high and low shares at the two actual digits. The uniform shifts are absent. -/
def SelectorData.correctPayloads (data : SelectorData F κ r G C A) : SelectorPayloads F κ G C :=
  fun pair =>
    let digits := privateSumDigits r (data.sum pair)
    selectorJoinPayload
      (selectorWriteShare (selectorHighShare (data.base pair) data.row (data.masks pair) digits.1))
      (selectorWriteShare (selectorLowShare data.row (data.masks pair) digits.2))

variable [Fintype G] [Fintype C]

/-- Independent pairs of uniform digit shifts, one pair per omission. -/
def selectorShiftLaw (r : ℕ) (G C : Type) [Fintype G] [Fintype C] :
    PMF (G × C → SelectorGuess r) := by
  classical
  let zero : SelectorDigit r := ⟨0, pow_pos (by decide) _⟩
  letI : Nonempty (G × C → SelectorGuess r) := ⟨fun _ => (zero, zero)⟩
  exact PMF.uniformOfFintype _

/-- Fix the masks and the old data. The remaining selection draws are independent. -/
def selectorConditionalCoins (next : F.Desc κ) (data : SelectorData F κ r G C A) :
    PMF (SelectorCoins F κ data.old next r G C) := by
  classical
  exact (selectorShiftLaw r G C).bind fun shifts =>
    (PMF.uniformOfFintype _).bind fun matrices =>
      (PMF.uniformOfFintype _).map fun columns => ⟨shifts, matrices, columns, data.masks⟩

def selectorPowersOnTape (next : F.Desc κ) (data : SelectorData F κ r G C A)
    (tape : SelectorCoins F κ data.old next r G C) : SelectorPowers F κ next r G C :=
  fun pair guess bit entry =>
    bracketElement F .two κ next
      (selectorOutput tape (data.base pair) data.row pair (data.sum pair).val guess bit entry)

def selectorRepairedPowers (next : F.Desc κ) (data : SelectorData F κ r G C A) :
    PMF (SelectorPowers F κ next r G C) :=
  (selectorConditionalCoins next data).map (selectorPowersOnTape next data)

/-- A product row runs across all matching and low-digit-guess columns of the stack. -/
abbrev SelectorProductIndex (F : def_pairing) (κ r : ℕ) (G C : Type) :=
  (SelectorPayloadBit F κ × G × SelectorDigit r × Fin 2) × (C × SelectorDigit r)

/-- With repairs removed, replace precisely the rows whose ordinal is below `switched`. -/
def selectorRowsPowers (next : F.Desc κ) (data : SelectorData F κ r G C A) (switched : ℕ) :
    PMF (SelectorPowers F κ next r G C) := by
  classical
  exact (selectorConditionalCoins next data).bind fun tape =>
    (PMF.uniformOfFintype (SelectorProductIndex F κ r G C → F.Scalar κ next)).map
      fun rows pair guess bit entry =>
        let ordinal := selectorRowOrdinal bit (Fintype.equivFin G pair.1) guess.1 entry
        let product :=
          if ordinal < switched then rows ((bit, pair.1, guess.1, entry), (pair.2, guess.2))
          else (tape.rawMatrix bit pair.1 guess.1).mulVec (tape.rawColumn bit pair.2 guess.2) entry
        let delta := selectorDifference tape pair (data.sum pair).val guess
        let b := selectorPayload tape (data.base pair) data.row pair guess bit
        bracketElement F .two κ next (product * delta + if entry = 0 then selectorBitValue b else 0)

/-- The final selector law uses the written payloads and a fresh random placement. -/
def selectorSimulatedPowers (next : F.Desc κ) (payloads : SelectorPayloads F κ G C) :
    PMF (SelectorPowers F κ next r G C) := by
  classical
  exact (selectorShiftLaw r G C).bind fun correctGuesses =>
    (PMF.uniformOfFintype ((G × C) × SelectorGuess r × SelectorPayloadBit F κ × Fin 2 →
      F.Scalar κ next)).map fun random pair guess bit entry =>
        bracketElement F .two κ next
          (if guess = correctGuesses pair then
            if entry = 0 then selectorBitValue (payloads pair bit) else 0
          else random (pair, guess, bit, entry))

/-- At one omission the endpoint uses a fresh uniform sharing of the omitted triple. -/
def selectorOmittedPayload {old : F.Desc κ} (omitted : QuadOmitted F κ old)
    (fresh : SelectorMasks F κ old) : def_bits (SelectorPayloadLength F κ) :=
  let (hi, lo) := selectorUniformShares omitted fresh
  selectorJoinPayload (selectorWriteShare hi) (selectorWriteShare lo)

/-- Compose fresh independent sharings of the omitted triples with the final selector law. -/
def selectorOmittedPowers {old : F.Desc κ} (next : F.Desc κ)
    (omitted : G × C → QuadOmitted F κ old) : PMF (SelectorPowers F κ next r G C) := by
  classical
  exact (PMF.uniformOfFintype (G × C → SelectorMasks F κ old)).bind fun fresh =>
    selectorSimulatedPowers next fun pair => selectorOmittedPayload (omitted pair) (fresh pair)

/-- The processing sees the node's shifts, matrices and columns only through its powers. -/
abbrev SelectorProcessor (F : def_pairing) (κ r n : ℕ) (G C A : Type) :=
  (next : F.Desc κ) → SelectorData F κ r G C A → SelectorPowers F κ next r G C → BitLaw n

def selectorGivenGroup (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A)
    (powers : (next : F.Desc κ) → SelectorData F κ r G C A → PMF (SelectorPowers F κ next r G C))
    (next : F.Desc κ) : BitLaw n :=
  (aux next).bind fun data => (powers next data).bind (run next data)

def selectorRepairedView (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) : BitLaw n :=
  (F.setup κ).bind (selectorGivenGroup aux run selectorRepairedPowers)

def selectorRowsView (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) (switched : ℕ) : BitLaw n :=
  (F.setup κ).bind (selectorGivenGroup aux run fun next data => selectorRowsPowers next data switched)

def selectorSimulatedView (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) : BitLaw n :=
  (F.setup κ).bind (selectorGivenGroup aux run fun next data =>
    selectorSimulatedPowers next data.correctPayloads)

end Obfuscation.FE1

end
