module

public import Obfuscation.Defs.Bilinear.TileSchedule
public import Obfuscation.Defs.Bilinear.TileReadout
public import Obfuscation.Defs.Bilinear.BilinearForm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
Provenance: new-here — `cor:tile`.

The paper makes the decoding identity, the membership descriptions of the
second list, and the fixed-k polynomial time explicit. Its first list keeps
the arrays in both branches. The machine prints both the membership
expressions and the coefficient matrices from M, m and one address map
at fixed k, without receiving α or the arrays. Its single output must
therefore satisfy the length bound at the supremum α* of the admissible α,
by continuity. For M > 1 this is α* = log₂(M/m)/log₂ M, including α* = 1
when m = 1. The endpoint is allowed by lem:tile-schedule, and the
warm-up estimates use m ≤ M^(1−α*) and β₁ ≤ 1. The floors of log₂(M/m)/d
are computed by the integer comparisons m · 2^(d·j) ≤ M, and the
recursive branch test is (2k)^4 · m³ ≤ M³. The bound for α* implies
the advertised bound for every admissible α. For M = 1 the direct lists
suffice, with α* = 1. The warm-up omits the zero-coefficient constants 1
on the second side of cor:layer-realise.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Bilinear
open Turing.MultiTapeTM

/-- `cor:tile` computes the public second-list expressions and decoding matrices. -/
def cor_tile : Prop :=
  ∀ k, 0 < k →
    ∃ run : TileInput → TileOutput,
      ComputableInPolyTime run tileInputEncoding tileOutputEncoding ∧
      ∀ M m α, Setup k M m α → ∀ a : Addresses k M m,
        let input := tileInput a
        let out := run input
        (tileInputEncoding input).length ≤ 4 * M + 2 + k * M * (2 * M + 1) ∧
        out.Valid k M m ∧
        ∀ X : Arrays k M m,
          let l₁ := tileFirstList X
          let l₂ := tileSecondList X out
          ((l₁.length + l₂.length : ℕ) : ℝ) ≤
            (tileLengthConstant k : ℝ) * (M : ℝ) ^ (2 - tileSaving k α) ∧
          ∀ i j : Fin M,
            arrayProduct a X i j =
              bilinearValue l₁.get (tileMatrix out i j) l₂.get

end Obfuscation.Statements

end
