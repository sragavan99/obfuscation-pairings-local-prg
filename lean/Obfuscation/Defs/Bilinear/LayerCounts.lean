module

public import Obfuscation.Defs.Bilinear.Children

/-!
Provenance: new-here — `lem:layer` (v), `lem:costs`, `lem:history-rows` and `lem:node-costs`.

The counts read only the public shape. A nonfinal node has one private sum
per grid and matching, and a copy of the exceptional set in each grid.
The zero-based round index gives k minus its value remaining tables per
bucket column and address, including the current round.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

variable {k M m : ℕ}

def gridCount (s : Schedule k) (ν : Step k) (a : Addresses k M m) (shape : Shape M) : ℕ :=
  (grids shape (a ν.round) (s.B M ν.round)).card

def matchingCount (s : Schedule k) (ν : Step k) (M : ℕ) : ℕ :=
  (roundPartition (M := M) s ν).matchings.card

def privateSumCount (s : Schedule k) (ν : Step k) (a : Addresses k M m) (shape : Shape M) : ℕ :=
  gridCount s ν a shape * matchingCount s ν M

def leftoverCount (s : Schedule k) (ν : Step k) (a : Addresses k M m) (shape : Shape M) : ℕ :=
  leftoverCellCount shape (a ν.round) (s.B M ν.round)

def exceptionalCount (s : Schedule k) (ν : Step k) (a : Addresses k M m) (shape : Shape M) : ℕ :=
  gridCount s ν a shape * (roundPartition (M := M) s ν).exceptional.card

def tableCount (shape : Shape M) (ν : Fin k) (m w : ℕ) : ℕ :=
  (k - ν.val) * m * shape.bucketCount * w

end Obfuscation.Bilinear

end
