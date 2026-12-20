module

public import Obfuscation.Lib.Bilinear.TileProgramInput
public import Obfuscation.Lib.Bilinear.TileSymbolic
public import Obfuscation.Lib.Bilinear.RoundPublicRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: Lean's `List.map_ofFn` and `List.map_map`, and cslib-frontier's
polynomial-time list and unary arithmetic laws (`mapWithInput`, `range`, `unary_sub`,
`unary_add'`, `unary_to_binary`).

Checks the polynomial-time enumeration of the remaining factors of a tile product
from its global row and column, and explains their agreement with symbolic array indices.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Cslib.Encoding Turing.MultiTapeTM

abbrev TileWordInputEncoding := encProd TileNaturalInputEncoding
  (encProd encUnary (encProd encUnary encUnary))

def tileRawRemainingWord (k : ℕ) (p : TileInput) (q row column : ℕ) : List TileEntry :=
  (List.range (k - q)).map fun i => (q + i, tileAddress p (q + i) row, column)

theorem tileRawRemainingWord_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : TileInput × ℕ × ℕ × ℕ =>
      tileRawRemainingWord k p.1 p.2.1 p.2.2.1 p.2.2.2)
      TileWordInputEncoding (encList (encProd encUnary (encProd encUnary encUnary))) := by
  let hP := ComputableInPolyTime.id' (encIn := TileWordInputEncoding)
  let hInput := ComputableInPolyTime.fst TileWordInputEncoding encUnary
  let hIndex := ComputableInPolyTime.snd TileWordInputEncoding encUnary
  have hDim := ComputableInPolyTime.unary_sub.comp ((ComputableInPolyTime.const k).prod hP.snd'.fst')
  have hRound := ComputableInPolyTime.unary_add' hInput.snd'.fst' hIndex
  have hAddress := tileAddress_polyTime.comp (hInput.fst'.prod (hRound.prod hInput.snd'.snd'.fst'))
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hDim)
    (hRound.prod (hAddress.prod hInput.snd'.snd'.snd'))

theorem tileRawRemainingWord_eq {k M m : ℕ} (a : Addresses k M m) (q : Fin k) (row col : Fin M) :
    tileRawRemainingWord k (tileInput a) q.val row.val col.val =
      (TileSymbolicState.remainingWord q (fun d => a d row) col).map TileArrayIndex.code := by
  unfold tileRawRemainingWord TileSymbolicState.remainingWord
  rw [range_eq_finRange, List.map_map, List.map_ofFn, ← List.ofFn_id (n := k - q.val), List.map_ofFn]
  congr 1
  funext i
  let d := (TileSymbolicState.remainingEquiv q i).val
  change (d.val, tileAddress (tileInput a) d.val row.val, col.val) = (d.val, (a d row).val, col.val)
  rw [tileAddress_eq]

theorem tileSum_to_binary : ComputableInPolyTime (fun s : TileSum => s)
    (encList (encList (encProd encUnary (encProd encUnary encUnary))))
    (encList (encList (encProd encNat (encProd encNat encNat)))) := by
  let h := ComputableInPolyTime.id' (encIn := encProd encUnary (encProd encUnary encUnary))
  have hMap := ComputableInPolyTime.map (ComputableInPolyTime.map
    ((ComputableInPolyTime.unary_to_binary.comp h.fst').prod
      ((ComputableInPolyTime.unary_to_binary.comp h.snd'.fst').prod
        (ComputableInPolyTime.unary_to_binary.comp h.snd'.snd'))))

  exact hMap.of_enc_eq fun s => by simp

end Obfuscation.Bilinear

end
