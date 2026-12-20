module

public import Obfuscation.Defs.FE1.SelectorPayload

/-!
Provenance: new-here — `def:selector` and `lem:selector-correct`.

The grid and matching indices are separate, so matrix and column entries are shared
along their respective axes. A shift and three masks belong to each grid–matching pair.
The payload contains the two written masked shares. Recovery compares target words and calls the
group circuits for the three products at the previous level.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {F : def_pairing} {κ r u v : ℕ} {old next : F.Desc κ} {G C : Type}

/-- The raw draws before pointwise deterministic repair. -/
structure SelectorCoins (F : def_pairing) (κ : ℕ) (old next : F.Desc κ)
    (r : ℕ) (G C : Type) where
  shifts : G × C → SelectorGuess r
  rawMatrix : SelectorPayloadBit F κ → G → SelectorDigit r → Matrix (Fin 2) (Fin 2) (F.Scalar κ next)
  rawColumn : SelectorPayloadBit F κ → C → SelectorDigit r → Fin 2 → F.Scalar κ next
  masks : G × C → SelectorMasks F κ old

def repairSelectorMatrix {R : Type} [CommRing R] [DecidableEq R]
    (mat : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  if mat.det = 0 then 1 else mat

def repairSelectorColumn {R : Type} [CommRing R] [DecidableEq R] (col : Fin 2 → R) : Fin 2 → R :=
  if col = 0 then fun i => if i = 0 then 1 else 0 else col

def SelectorCoins.matrix (tape : SelectorCoins F κ old next r G C) (bit : SelectorPayloadBit F κ)
    (grid : G) (digit : SelectorDigit r) : Matrix (Fin 2) (Fin 2) (F.Scalar κ next) :=
  repairSelectorMatrix (tape.rawMatrix bit grid digit)

def SelectorCoins.column (tape : SelectorCoins F κ old next r G C) (bit : SelectorPayloadBit F κ)
    (matching : C) (digit : SelectorDigit r) : Fin 2 → F.Scalar κ next :=
  repairSelectorColumn (tape.rawColumn bit matching digit)

def SelectorCoins.unshift (tape : SelectorCoins F κ old next r G C) (pair : G × C)
    (guess : SelectorGuess r) : SelectorGuess r :=
  (xorSelectorDigit guess.1 (tape.shifts pair).1, xorSelectorDigit guess.2 (tape.shifts pair).2)

/-- Two independent uniform e-bit shifts for one triple. -/
def selectorUniformShifts (r : ℕ) : PMF (SelectorGuess r) :=
  let zero : SelectorDigit r := ⟨0, pow_pos (by decide) _⟩
  haveI : Nonempty (SelectorGuess r) := ⟨(zero, zero)⟩
  PMF.uniformOfFintype _

/-- Independent raw draws in the exact-field game, before applying the repair functions. -/
def selectorExactCoinsLaw (F : def_pairing) (κ : ℕ) (old next : F.Desc κ) (r : ℕ)
    (G C : Type) [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C] :
    PMF (SelectorCoins F κ old next r G C) :=
  let zero : SelectorDigit r := ⟨0, pow_pos (by decide) _⟩
  haveI : Nonempty (G × C → SelectorGuess r) := ⟨fun _ => (zero, zero)⟩
  (PMF.uniformOfFintype (G × C → SelectorGuess r)).bind fun shifts =>
    (PMF.uniformOfFintype _).bind fun mat =>
      (PMF.uniformOfFintype _).bind fun col =>
        (PMF.uniformOfFintype _).map fun masks => ⟨shifts, mat, col, masks⟩

def selectorWrittenHigh (tape : SelectorCoins F κ old next r G C)
    (base : QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old)
    (pair : G × C) (guess : SelectorDigit r) : SelectorWrittenTriple F κ :=
  selectorWriteShare (selectorHighShare base row (tape.masks pair)
    (xorSelectorDigit guess (tape.shifts pair).1))

def selectorWrittenLow (tape : SelectorCoins F κ old next r G C)
    (row : Fin 2 → F.Scalar κ old) (pair : G × C) (guess : SelectorDigit r) :
    SelectorWrittenTriple F κ :=
  selectorWriteShare (selectorLowShare row (tape.masks pair)
    (xorSelectorDigit guess (tape.shifts pair).2))

def selectorJoinPayload (hi lo : SelectorWrittenTriple F κ) : def_bits (SelectorPayloadLength F κ) :=
  let joined := bitsAppend (fun _ : Fin 1 => false) (bitsAppend hi lo)
  have h : SelectorPayloadLength F κ = 1 + (SelectorPayWidth F κ + SelectorPayWidth F κ) := by
    simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
      selectorPayWidth, Bilinear.payloadLength]
    omega
  fun i => joined (Fin.cast h i)

/-- The expected flag bit is always zero. -/
def selectorPayload (tape : SelectorCoins F κ old next r G C)
    (base : QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old)
    (pair : G × C) (guess : SelectorGuess r) : def_bits (SelectorPayloadLength F κ) :=
  selectorJoinPayload (selectorWrittenHigh tape base row pair guess.1)
    (selectorWrittenLow tape row pair guess.2)

def selectorBitValue {R : Type} [Zero R] [One R] (bit : Bool) : R :=
  if bit then 1 else 0

def selectorDifference (tape : SelectorCoins F κ old next r G C)
    (pair : G × C) (sum : ℕ) (guess : SelectorGuess r) : F.Scalar κ next :=
  let unshifted := tape.unshift pair guess
  let actual : F.Scalar κ next := sum
  let high : F.Scalar κ next := Bilinear.digitBase r * unshifted.1.val
  let low : F.Scalar κ next := unshifted.2.val
  actual - high - low

def selectorMaskedOutput (tape : SelectorCoins F κ old next r G C)
    (pair : G × C) (sum : ℕ) (guess : SelectorGuess r) (uBit : SelectorPayloadBit F κ) :
    Fin 2 → F.Scalar κ next :=
  let R := tape.matrix uBit pair.1 guess.1
  let q := tape.column uBit pair.2 guess.2
  fun i => R.mulVec q i * selectorDifference tape pair sum guess

/-- The two scalars of equation (10), for one bit of one guess. -/
def selectorOutput (tape : SelectorCoins F κ old next r G C)
    (base : QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old)
    (pair : G × C) (sum : ℕ) (guess : SelectorGuess r) (uBit : SelectorPayloadBit F κ) :
    Fin 2 → F.Scalar κ next :=
  let masked := selectorMaskedOutput tape pair sum guess uBit
  let bit := selectorBitValue (selectorPayload tape base row pair guess uBit)
  fun i => masked i + if i = 0 then bit else 0

def selectorGuessOrder (r : ℕ) : List (SelectorGuess r) :=
  (List.finRange (Bilinear.digitBase r)).flatMap fun i =>
    (List.finRange (Bilinear.digitBase r)).map fun j => (i, j)

/-- The flag is zero precisely when both words equal the encoded identity. -/
def selectorFindZeroFlag {width : ℕ} (r : ℕ) (zero : def_bits width)
    (flag : SelectorGuess r → Fin 2 → def_bits width) : Option (SelectorGuess r) :=
  (selectorGuessOrder r).find? fun g => decide (flag g 0 = zero ∧ flag g 1 = zero)

abbrev SelectorTargetWords (F : def_pairing) (κ r : ℕ) :=
  SelectorGuess r → SelectorPayloadBit F κ → Fin 2 → def_bits (F.elementLength .target κ)

/-- Encode the target values supplied by the decrypted column pairs. -/
def selectorTargetWords (F : def_pairing) (κ : ℕ) (next : F.Desc κ)
    (outputs : SelectorGuess r → SelectorPayloadBit F κ → Fin 2 → F.Scalar κ next) :
    SelectorTargetWords F κ r :=
  fun guess bit i => F.encode .target κ next (bracketElement F .target κ next (outputs guess bit i))

/-- Identify the zero flag using both group elements, and decode the two written shares. -/
def selectorRecoverShares (F : def_pairing) (κ r : ℕ)
    (zero one : def_bits (F.elementLength .target κ))
    (readBit : def_bits (F.elementLength .target κ) → Bool) (words : SelectorTargetWords F κ r) :
    Option (SelectorGuess r × SelectorEncodedTriple F κ × SelectorEncodedTriple F κ) := do
  let guess ← selectorFindZeroFlag r zero (fun g => words g (selectorFlagBit F κ))
  let first := fun bit => words guess bit 0
  if (List.finRange (SelectorPayloadLength F κ)).all
      (fun bit => decide (first bit = zero ∨ first bit = one)) then
    have h : 1 + (SelectorPayWidth F κ + SelectorPayWidth F κ) = SelectorPayloadLength F κ := by
      simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
        selectorPayWidth, Bilinear.payloadLength]
      omega
    let payload : def_bits (1 + (SelectorPayWidth F κ + SelectorPayWidth F κ)) :=
      fun i => readBit (first (Fin.cast h i))
    let shares := bitsRight payload
    let hi ← selectorReadShare F κ (bitsLeft shares)
    let lo ← selectorReadShare F κ (bitsRight shares)
    return (guess, hi, lo)
  else none

def selectorRecover (F : def_pairing) (κ r : ℕ) (next : F.Desc κ)
    (oldDescription : def_bits (F.descriptionLength κ)) (words : SelectorTargetWords F κ r) :
    Option (SelectorGuess r × SelectorEncodedTriple F κ) := do
  let zero := F.encode .target κ next (bracketElement F .target κ next 0)
  let one := F.encode .target κ next (bracketElement F .target κ next 1)
  let (guess, hi, lo) ← selectorRecoverShares F κ r zero one (fun x => decide (x = one)) words
  return (guess, selectorMultiplyShares F κ oldDescription hi lo)

end Obfuscation.FE1

end
