module

public import Obfuscation.Lib.Bilinear.TileProgramInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap

/-!
Outside Lean: cslib-frontier's polynomial-time natural arithmetic, encoding conversions
(`unary_div'`, `unary_mod'`, `unary_pow`, `unary_le'`, `unary_to_binary`), and list and
branch composition (`range`, `mapWithInput`, `cons'`, `ite_decide`).

Checks the direct tile printer and the integer test that selects the recursive tile printer.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

private theorem tileDirectSum_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : TileInput × ℕ => tileDirectSum k p.1 p.2)
      (encProd TileNaturalInputEncoding encUnary)
      (encList (encList (encProd encNat (encProd encNat encNat)))) := by
  let input := encProd TileNaturalInputEncoding encUnary
  let hP := ComputableInPolyTime.fst input encUnary
  let hQ := ComputableInPolyTime.snd input encUnary
  let hWidth := hP.fst'.fst'
  let hCell := hP.snd'
  have hRow := ComputableInPolyTime.unary_div' hCell hWidth
  have hCol := ComputableInPolyTime.unary_mod' hCell hWidth
  have hAddress := tileAddress_polyTime.comp (hP.fst'.prod (hQ.prod hRow))
  have hEntry := (ComputableInPolyTime.unary_to_binary.comp hQ).prod
    ((ComputableInPolyTime.unary_to_binary.comp hAddress).prod (ComputableInPolyTime.unary_to_binary.comp hCol))
  have hWord := ComputableInPolyTime.mapWithInput
    (f := fun (p : TileInput × ℕ) q =>
      (q, p.1.2.2[q * p.1.1 + p.2 / p.1.1]?.getD 0, p.2 % p.1.1))
    (ComputableInPolyTime.const (List.range k)) hEntry
  exact ComputableInPolyTime.cons' hWord (ComputableInPolyTime.const [])

theorem tileDirectOutput_polyTime (k : ℕ) :
    ComputableInPolyTime (tileDirectOutput k) TileNaturalInputEncoding tileOutputEncoding := by
  let hWidth := ComputableInPolyTime.fst encUnary (encProd encUnary (encList encUnary))
  have hCells := ComputableInPolyTime.range.comp ((ComputableInPolyTime.unary_pow 2).comp hWidth)
  have hSums := ComputableInPolyTime.mapWithInput hCells (tileDirectSum_polyTime k)
  have hTerm := (ComputableInPolyTime.const (0 : ℕ) (encOut := encNat)).prod
    (ComputableInPolyTime.unary_to_binary.prod (ComputableInPolyTime.const (1 : ℤ) (encOut := encIntBin)))
  have hTerms := ComputableInPolyTime.cons' hTerm (ComputableInPolyTime.const [])
  exact hSums.prod ((ComputableInPolyTime.map hTerms).comp hCells)

def tileProgram (k : ℕ) (recursive : TileInput → TileOutput) (input : TileInput) : TileOutput :=
  let p := tileNaturalInput input
  if (2 * k) ^ 4 * p.2.1 ^ 3 ≤ p.1 ^ 3 then recursive p else tileDirectOutput k p

theorem tileProgram_polyTime (k : ℕ) {recursive : TileInput → TileOutput}
    (hRec : ComputableInPolyTime recursive TileNaturalInputEncoding tileOutputEncoding) :
    ComputableInPolyTime (tileProgram k recursive) tileInputEncoding tileOutputEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileNaturalInputEncoding)
  have hCube := ComputableInPolyTime.unary_pow 3
  have hLeft := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ((2 * k) ^ 4))
    (hCube.comp hP.snd'.fst')
  have hRight := hCube.comp hP.fst'
  have hTest := ComputableInPolyTime.unary_le' hLeft hRight
  exact (ComputableInPolyTime.ite_decide hTest hRec (tileDirectOutput_polyTime k)).comp tileNaturalInput_polyTime

theorem tileProgram_on_input {k M m : ℕ} {α : ℝ} (H : Setup k M m α)
    (a : Addresses k M m) (recursive : TileInput → TileOutput) :
    tileProgram k recursive (tileInput a) =
      if (2 * k) ^ 4 * m ^ 3 ≤ M ^ 3 then recursive (tileInput a) else tileDirectOutput k (tileInput a) := by
  unfold tileProgram
  rw [tileNaturalInput_eq (tileSetup_addresses_le H) a]
  rfl

end Obfuscation.Bilinear

end
