module

public import Obfuscation.Lib.FE1.TerminalStateTabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time `ite'`, `decide_eq'`,
`optionSome`, `cons'`, unary arithmetic and unary-to-binary conversion.
Checks the raw monomial table lookup, root state, and the encoding of both
kinds of weighted factors.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM PublicWorkNetwork

abbrev TerminalRawTableInput :=
  (TerminalRootLiteralTable × TerminalRawState) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev TerminalRawTableInputEncoding := encProd (encProd TerminalRootLiteralTableEncoding TerminalRawStateEncoding)
  (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))))

def terminalRawTable (p : TerminalRawTableInput) : TerminalRawMonomial :=
  let ((literals, state), round, q, history, bucket, y, addr) := p
  let c := terminalRawColumn (state, history, bucket, y)
  let m := some [terminalReadRootLiteral (literals, q, addr, c.1)]
  if q = round then terminalRawMonomialMul m c.2 else m

theorem terminalRawTable_polyTime :
    ComputableInPolyTime terminalRawTable TerminalRawTableInputEncoding TerminalRawMonomialEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawTableInputEncoding)
  let hR := h.snd'.fst'
  let hQ := h.snd'.snd'.fst'
  let hH := h.snd'.snd'.snd'.fst'
  let hB := h.snd'.snd'.snd'.snd'.fst'
  let hY := h.snd'.snd'.snd'.snd'.snd'.fst'
  let hA := h.snd'.snd'.snd'.snd'.snd'.snd'
  have hCol := terminalRawColumn_polyTime.comp (h.fst'.snd'.prod (hH.prod (hB.prod hY)))
  have hLit := terminalReadRootLiteral_polyTime.comp (h.fst'.fst'.prod (hQ.prod (hA.prod hCol.fst')))
  have hTerm := (ComputableInPolyTime.optionSome (encList rawPointerEncoding)).comp
    (ComputableInPolyTime.cons' hLit (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hQ hR)
    (terminalRawMonomialMul_polyTime.comp (hTerm.prod hCol.snd')) hTerm

theorem terminalRawTable_eq {k M m B : ℕ} {r : Fin k} (T : TerminalSymbolicState M r B)
    (literals : Fin k → Fin m → Fin M → BitPointer) (q : Remaining r)
    (b : T.shape.Bucket) (y : Fin B) (addr : Fin m) :
    terminalRawTable ((terminalRootLiteralTable literals, terminalRawState T),
      r.val, q.val.val, b.1.val, b.2.val, y.val, addr.val) = terminalRawMonomial (T.table literals q b y addr) := by
  unfold terminalRawTable TerminalSymbolicState.table
  dsimp only
  rw [terminalRawColumn_eq, terminalReadRootLiteral_eq]
  by_cases hq : q.val = r
  · simp only [hq, ite_true, terminalRawMonomial_mul]
    rfl
  · have hn : q.val.val ≠ r.val := fun hn => hq (Fin.ext hn)
    simp only [hq, hn, ite_false]
    rfl

abbrev TerminalWeightField := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev TerminalWeightFieldEncoding := encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

def terminalWeightPointer (p : TerminalWeightField) : RawPointer :=
  ([p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2], false)

theorem terminalWeightPointer_polyTime :
    ComputableInPolyTime terminalWeightPointer TerminalWeightFieldEncoding rawPointerEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalWeightFieldEncoding)
  let bin := ComputableInPolyTime.unary_to_binary
  have hList := ComputableInPolyTime.cons' (bin.comp h.fst')
    (ComputableInPolyTime.cons' (bin.comp h.snd'.fst')
      (ComputableInPolyTime.cons' (bin.comp h.snd'.snd'.fst')
        (ComputableInPolyTime.cons' (bin.comp h.snd'.snd'.snd'.fst')
          (ComputableInPolyTime.cons' (bin.comp h.snd'.snd'.snd'.snd') (ComputableInPolyTime.const [])))))
  exact hList.prod (ComputableInPolyTime.const false)

abbrev TerminalRootStateInput := (ℕ × ℕ) × TerminalRawShape
abbrev TerminalRootStateInputEncoding := encProd (encProd encUnary encUnary) TerminalRawShapeEncoding

def terminalRawRootColumn (p : TerminalIndexQuery (ℕ × ℕ)) : TerminalRawColumn :=
  let start := p.2.2.1 * p.1.2
  let column := start + p.2.2.2
  ((if column < p.1.1 then column else start), some [])

def terminalRawRootState (p : TerminalRootStateInput) : TerminalRawState :=
  terminalTabulate terminalRawRootColumn (fun _ => some []) (p.1, p.1.2, p.2)

theorem terminalRawRootState_polyTime :
    ComputableInPolyTime terminalRawRootState TerminalRootStateInputEncoding TerminalRawStateEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalIndexQueryEncoding (encProd encUnary encUnary))
  have hStart := ComputableInPolyTime.unary_mul' h.snd'.snd'.fst' h.fst'.snd'
  have hColumn := ComputableInPolyTime.unary_add' hStart h.snd'.snd'.snd'
  have hTest := ComputableInPolyTime.unary_lt' hColumn h.fst'.fst'
  have hR : ComputableInPolyTime terminalRawRootColumn
      (TerminalIndexQueryEncoding (encProd encUnary encUnary)) TerminalRawColumnEncoding :=
    (ComputableInPolyTime.ite_decide hTest hColumn hStart).prod (ComputableInPolyTime.const (some []))
  let hInput := ComputableInPolyTime.id' (encIn := TerminalRootStateInputEncoding)
  exact (terminalTabulate_polyTime hR (ComputableInPolyTime.const (some []))).comp
    (hInput.fst'.prod (hInput.fst'.snd'.prod hInput.snd'))

theorem terminalRawRootState_eq {k M : ℕ} (s : Schedule k) (hk : 0 < k) (hM : 0 < M) :
    let T := TerminalSymbolicState.root s hk hM
    terminalRawRootState ((M, s.B M (firstRound hk)), T.shape.code) = terminalRawState T := by
  dsimp only [terminalRawRootState]
  apply terminalTabulate_eq
  · intro b y
    have hb : b.2.val < M ⌈/⌉ s.B M (firstRound hk) := by
      simpa [TerminalSymbolicState.root, State.rebucket, State.rebucketShape, State.root] using b.2.isLt
    have hmod : b.2.modNat.val = b.2.val := Nat.mod_eq_of_lt hb
    unfold TerminalSymbolicState.root terminalRawRootColumn rebucketColumn
    dsimp only
    by_cases h : b.2.val * s.B M (firstRound hk) + y.val < M
    · have h' : b.2.modNat.val * s.B M (firstRound hk) + y.val < M := hmod.symm ▸ h
      rw [ite_eq_left h, dite_eq_left h']
      change (b.2.val * s.B M (firstRound hk) + y.val, some []) =
        (b.2.modNat.val * s.B M (firstRound hk) + y.val, some [])
      rw [hmod]
    · have h' : ¬b.2.modNat.val * s.B M (firstRound hk) + y.val < M := hmod.symm ▸ h
      rw [ite_eq_right h, dite_eq_right h']
      change (b.2.val * s.B M (firstRound hk), some []) = (b.2.modNat.val * s.B M (firstRound hk), some [])
      rw [hmod]
  · intro b row
    rfl

end Obfuscation.FE1

end
