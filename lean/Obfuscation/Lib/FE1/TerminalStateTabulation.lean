module

public import Obfuscation.Lib.FE1.TerminalMonomialWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time `mapWithInput`, `range`,
`zipIdx`, `listHeadDWithInput`, and `listTail`; Mathlib's finite ordinal
and list transport laws. Checks tabulation of the live symbolic state
in its sorted history, bucket, column and row order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalTabulationInput (A : Type) := A × ℕ × TerminalRawShape
abbrev TerminalTabulationInputEncoding {A : Type} (enc : A ↪ List Bool) :=
  encProd enc (encProd encUnary TerminalRawShapeEncoding)

abbrev TerminalIndexQueryEncoding {A : Type} (enc : A ↪ List Bool) :=
  encProd enc (encProd encUnary (encProd encUnary encUnary))

abbrev TerminalIndexQuery (A : Type) := A × ℕ × ℕ × ℕ

def terminalTabulate {A : Type} (col : TerminalIndexQuery A → TerminalRawColumn)
    (mul : TerminalIndexQuery A → TerminalRawMonomial) (p : TerminalTabulationInput A) : TerminalRawState :=
  p.2.2.zipIdx.map fun (hist, h) =>
    (hist.tail, (List.range (hist.headD 0)).map fun b =>
      ((List.range p.2.1).map (fun y => col (p.1, h, b, y)),
        hist.tail.map (fun r => mul (p.1, h, b, r))))

theorem terminalTabulate_polyTime {A : Type} {enc : A ↪ List Bool} {col : TerminalIndexQuery A → TerminalRawColumn}
    {mul : TerminalIndexQuery A → TerminalRawMonomial}
    (hCol : ComputableInPolyTime col (TerminalIndexQueryEncoding enc) TerminalRawColumnEncoding)
    (hMul : ComputableInPolyTime mul (TerminalIndexQueryEncoding enc) TerminalRawMonomialEncoding) :
    ComputableInPolyTime (terminalTabulate col mul) (TerminalTabulationInputEncoding enc) TerminalRawStateEncoding := by
  let input := TerminalTabulationInputEncoding enc
  let hP := ComputableInPolyTime.id' (encIn := input)
  let historyEnc := encProd (encList encUnary) encUnary
  let hEnv := encProd input historyEnc
  let bEnv := encProd hEnv encUnary
  let hHist := ComputableInPolyTime.snd input historyEnc
  let hWithH := ComputableInPolyTime.fst hEnv encUnary
  let hWithB := ComputableInPolyTime.fst bEnv encUnary
  let hY := ComputableInPolyTime.snd bEnv encUnary
  let hTail := ComputableInPolyTime.listTail encUnary
  have hQuery := hWithB.fst'.fst'.fst'.prod (hWithB.fst'.snd'.snd'.prod (hWithB.snd'.prod hY))
  have hCols := ComputableInPolyTime.mapWithInput
    (f := fun (p : (TerminalTabulationInput A × (List ℕ × ℕ)) × ℕ) y => col (p.1.1.1, p.1.2.2, p.2, y))
    (ComputableInPolyTime.range.comp hWithH.fst'.snd'.fst') (hCol.comp hQuery)
  have hMuls := ComputableInPolyTime.mapWithInput
    (f := fun (p : (TerminalTabulationInput A × (List ℕ × ℕ)) × ℕ) r => mul (p.1.1.1, p.1.2.2, p.2, r))
    (hTail.comp hWithH.snd'.fst') (hMul.comp hQuery)
  have hCount := ComputableInPolyTime.listHeadDWithInput hHist.fst' (ComputableInPolyTime.const 0)
  have hBuckets := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalTabulationInput A × (List ℕ × ℕ)) b =>
      ((List.range p.1.2.1).map (fun y => col (p.1.1, p.2.2, b, y)),
        p.2.1.tail.map (fun r => mul (p.1.1, p.2.2, b, r))))
    (ComputableInPolyTime.range.comp hCount) (hCols.prod hMuls)
  exact ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.zipIdx (encList encUnary)).comp hP.snd'.snd')
    ((hTail.comp hHist.fst').prod hBuckets)

theorem terminalTabulate_eq {k M B : ℕ} {r : Fin k} (T : TerminalSymbolicState M r B)
    {A : Type} (p : A) (col : TerminalIndexQuery A → TerminalRawColumn)
    (mul : TerminalIndexQuery A → TerminalRawMonomial)
    (hc : ∀ (b : T.shape.Bucket) (y : Fin B),
      col (p, b.1.val, b.2.val, y.val) = ((T.column b y).val, terminalRawMonomial (T.weight b y)))
    (hm : ∀ (b : T.shape.Bucket) (row : T.shape.Row b.1),
      mul (p, b.1.val, b.2.val, row.val.val) = terminalRawMonomial (T.multiplier b row)) :
    terminalTabulate col mul (p, B, T.shape.code) = terminalRawState T := by
  rw [terminalTabulate, Shape.code, zipIdx_map_finRange, List.map_map, terminalRawState]
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_apply, List.tail_cons, List.headD_cons]
  congr 1
  rw [range_eq_finRange (T.shape.buckets h), List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply]
  congr 1
  · rw [range_eq_finRange B, List.map_map]
    apply List.map_congr_left
    intro y _
    exact hc ⟨h, b⟩ y
  · let ordered := (T.shape.rows h).sort
    let f := fun row : Fin M => mul (p, h.val, b.val, row.val)
    have hRows : ordered.attach.map (fun i => f i.val) = ordered.map f := List.attach_map_val
    rw [List.map_map]
    change ordered.map f = _
    refine hRows.symm.trans ?_
    apply List.map_congr_left
    intro row _
    exact hm ⟨h, b⟩ ⟨row.val, (Finset.mem_sort _).mp row.property⟩

end Obfuscation.FE1

end
