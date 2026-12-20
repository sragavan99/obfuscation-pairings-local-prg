module

public import Mathlib.Data.Nat.Log

/-!
Provenance: new-here — the descent forest in `sec:bd-descents` and `lem:digit-facts`.

The matching cap determines e and D. The two encoding length bounds
determine the common payload length L and list factor A_M. The paper invokes
weighted descent 4LD^2 times at a node with private sums.
-/

@[expose] public section

namespace Obfuscation.Bilinear

def digitExponent (r : ℕ) : ℕ :=
  Nat.clog 4 (r + 1)

def digitBase (r : ℕ) : ℕ :=
  2 ^ digitExponent r

/-- The paper's n_pay counts one G₂ and two G₁ encodings, each with a delimiter. -/
def payloadShareLength (ℓ₁ ℓ₂ : ℕ) : ℕ :=
  ℓ₂ + 2 * ℓ₁ + 3

/-- A zero flag and two shares, with the same length at every node. -/
def payloadLength (ℓ₁ ℓ₂ : ℕ) : ℕ :=
  1 + 2 * payloadShareLength ℓ₁ ℓ₂

/-- The paper's (A_M). -/
def listFactor (ℓ₁ ℓ₂ : ℕ) : ℕ :=
  payloadLength ℓ₁ ℓ₂

/-- The paper's (F_M). -/
def forestFactor (ℓ₁ ℓ₂ pBits : ℕ) : ℕ :=
  8 + 16 * listFactor ℓ₁ ℓ₂ * pBits ^ 2

/-- The number of weighted invocations at a nonfinal node with private sums. -/
def weightedInvocations (ℓ₁ ℓ₂ r : ℕ) : ℕ :=
  4 * payloadLength ℓ₁ ℓ₂ * digitBase r ^ 2

/-- Four matrix words per grid and two column words per matching, for each
payload bit and digit. -/
def selectorFieldDrawCount (L D grids matchings : ℕ) : ℕ :=
  L * D * (4 * grids + 2 * matchings)

end Obfuscation.Bilinear

end
