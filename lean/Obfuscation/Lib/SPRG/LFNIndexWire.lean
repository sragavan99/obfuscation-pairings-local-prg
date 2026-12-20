module

public import Obfuscation.Lib.SPRG.LFNIndexSampler

/-!
Outside Lean: `CslibFrontier.Foundations.Data.BitString.Parity` (`Cslib.parity`),
`CslibFrontier.Foundations.Data.BitString.List` (`BitString.ofList_ofFn`), and
`Mathlib.Data.Fin.Tuple.Basic` (`Fin.append_left`, `Fin.append_right`).

A public row uses the k canonical
seed addresses and a row/column pair of addresses for each of the A bucket hits.
Its table XORs the decoded LFN predicate and the parity of the A pair products.
The equality with the LFN prefix plus the bucket noise holds on every seed.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNIndex

open Cslib
open Obfuscation.Theorem (lfnActivityOnset lfnDimension lfnDimension_pos lfnBucketWidth)
open Obfuscation.SPRG.LFNSeed (active_pos dimension_le noise readBit_eq secret seedAddress seedAddress_lt)

def hitPort {A : ℕ} (h : Fin A) (column : Bool) : Fin (2 * A) := by
  have hlt := h.isLt
  refine ⟨2 * h.val + column.toNat, ?_⟩
  cases column with
  | false => simp
  | true => simp; omega

theorem hitPort_div {A : ℕ} (h : Fin A) (column : Bool) : (hitPort h column).val / 2 = h.val := by
  cases column with
  | false => simp [hitPort]
  | true => simp [hitPort]; omega

theorem hitPort_column {A : ℕ} (h : Fin A) (column : Bool) :
    decide ((hitPort h column).val % 2 = 1) = column := by
  cases column <;> simp [hitPort, Nat.add_mod]

def tableProductParity {A : ℕ} (bits : def_bits (2 * A)) : Bool :=
  parity A (fun h => bits (hitPort h false) && bits (hitPort h true))

def seedHeadAddress {n k : ℕ} (hn : 0 < n) (raw : def_bits (localBlockLength n k)) (p : Fin k) : Fin n :=
  lfnDecodeAddress hn (BitString.block (bitsLeft raw) p)

def activeRow {m k : ℕ} (A i : ℕ) (hm : 0 < m)
    (raw : def_bits (localBlockLength (lfnDimension A m) k)) : Row m where
  arity := k + 2 * A
  addresses := Fin.append
    (fun p => ⟨(seedHeadAddress (lfnDimension_pos A m) raw p).val % m, Nat.mod_lt _ hm⟩)
    (fun r => ⟨seedAddress A m i (r.val / 2) (decide (r.val % 2 = 1)) % m, Nat.mod_lt _ hm⟩)
  table := fun x => lfnTableEval (bitsRight (n := k * lfnAddressWidth (lfnDimension A m)) raw)
    (bitsLeft x) ^^ tableProductParity (bitsRight x)

theorem activeRow_eval {m A k : ℕ} (hA : 2 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (raw : def_bits (localBlockLength (lfnDimension A m) k)) (j : Fin (lfnBucketWidth A m))
    (s : def_bits m) :
    (activeRow A j.val (active_pos ha) raw).eval s =
      (evalRow (k := k) (lfnDimension_pos A m) raw (secret A s) ^^ noise A s j) := by
  let hm := active_pos ha
  let head := fun p : Fin k => seedHeadAddress (lfnDimension_pos A m) raw p
  let wire := activeRow A j.val hm raw
  let b : def_bits (k + 2 * A) := fun p => s (wire.addresses p)
  have hFirst : bitsLeft (m := 2 * A) b = fun p => (secret A s) (head p) := by
    funext p
    let left : Fin k → Fin m := fun a => ⟨(head a).val % m, Nat.mod_lt _ hm⟩
    let right : Fin (2 * A) → Fin m := fun r =>
      ⟨seedAddress A m j.val (r.val / 2) (decide (r.val % 2 = 1)) % m, Nat.mod_lt _ hm⟩
    change s (Fin.append left right (Fin.castAdd (2 * A) p)) = _
    rw [Fin.append_left]
    have hlt := (head p).isLt.trans_le (dimension_le (A := A) hm)
    rw [show secret A s (head p) = s ⟨(head p).val, hlt⟩ from readBit_eq _ _ hlt]
    exact congrArg s (Fin.ext (Nat.mod_eq_of_lt hlt))
  have hSecond : ∀ (h : Fin A) (column : Bool), bitsRight (n := k) b (hitPort h column) =
      LFNSeed.readBit s (seedAddress A m j.val h.val column) := by
    intro h column
    let left : Fin k → Fin m := fun a => ⟨(head a).val % m, Nat.mod_lt _ hm⟩
    let right : Fin (2 * A) → Fin m := fun r =>
      ⟨seedAddress A m j.val (r.val / 2) (decide (r.val % 2 = 1)) % m, Nat.mod_lt _ hm⟩
    change s (Fin.append left right (Fin.natAdd k (hitPort h column))) = _
    rw [Fin.append_right]
    have hlt := seedAddress_lt ha hA j.isLt h.isLt column
    rw [readBit_eq _ _ hlt]
    apply congrArg s
    apply Fin.ext
    simp only [right, hitPort_div, hitPort_column, Nat.mod_eq_of_lt hlt]
  change (lfnTableEval _ (bitsLeft b) ^^ tableProductParity (bitsRight b)) = _
  rw [hFirst]
  simp only [tableProductParity, hSecond, evalRow, head, seedHeadAddress, noise]

def encodedRow {m k A : ℕ} (I : def_bits (indexWidth A k m)) (i : ℕ) :
    def_bits (localBlockLength (lfnDimension A m) k) :=
  let width := localBlockLength (lfnDimension A m) k
  BitString.ofList width (BitString.listRow width i ((List.ofFn I).drop (m + 1)))

def defaultRow {m : ℕ} (d : ℕ) (hm : 0 < m) : Row m :=
  ⟨d, fun _ => ⟨0, hm⟩, fun _ => false⟩

def wire {m : ℕ} (A k : ℕ) (I : def_bits (indexWidth A k m)) (i : ℕ) : Row m :=
  if ha : lfnActivityOnset A ≤ m then activeRow A i (active_pos ha) (encodedRow I i)
  else if hm : 0 < m then defaultRow (k + 2 * A) hm else ⟨0, Fin.elim0, fun _ => false⟩

theorem wire_arity {m : ℕ} (A k : ℕ) (hm : 0 < m) (I : def_bits (indexWidth A k m)) (i : ℕ) :
    (wire A k I i).arity = k + 2 * A := by
  by_cases ha : lfnActivityOnset A ≤ m <;> simp [wire, ha, hm, activeRow, defaultRow]

theorem wire_inactive {m : ℕ} (A k : ℕ) (hm : 0 < m) (ha : m < lfnActivityOnset A)
    (I : def_bits (indexWidth A k m)) (i : ℕ) (s : def_bits m) : (wire A k I i).eval s = false := by
  rw [wire, dite_eq_right (Nat.not_le_of_lt ha), dite_eq_left hm]
  rfl

theorem IndexCompiler.encodedRow_eq {A k m : ℕ} {rho : ℝ} (Q : IndexCompiler A k rho)
    (ha : lfnActivityOnset A ≤ m) (fit : lfnBucketWidth A m ≤ lfnStretch (lfnDimension A m) rho)
    (F : def_bits (sourceWidth A k rho m)) (j : Fin (lfnBucketWidth A m)) :
    encodedRow (evalCircuit (Q.circuit m) F) j.val =
      canonicalRow (lfnDimension_pos A m) (BitString.block F (Fin.castLE fit j)) := by
  unfold encodedRow
  rw [Q.evalWord, indexWord, ite_eq_left ha, List.drop_left' (headerWord_length m)]
  exact (congrArg (BitString.ofList _) (canonicalPrefixWord_row (lfnDimension_pos A m) fit F j)).trans
    (BitString.ofList_ofFn _)

/-- The active evaluation factors into the retained source outputs with the bucket noise. -/
theorem IndexCompiler.eval_wire {A k m out : ℕ} {rho : ℝ} (Q : IndexCompiler A k rho)
    (hk : 0 < k) (hA : 2 ≤ A) (ha : lfnActivityOnset A ≤ m) (hEll : out ≤ lfnBucketWidth A m)
    (hLM : lfnBucketWidth A m ≤ lfnStretch (lfnDimension A m) rho)
    (F : def_bits (sourceWidth A k rho m)) (s : def_bits m) (j : Fin out) :
    (wire A k (evalCircuit (Q.circuit m) F) j.val).eval s =
      (lfnXor (fun r : Fin out => localEval (lfnDimension_pos A m) F (secret A s) (Fin.castLE (hEll.trans hLM) r))
        (fun r => noise A s (Fin.castLE hEll r))) j := by
  let i := Fin.castLE hEll j
  have hRow := Q.encodedRow_eq ha hLM F i
  unfold wire
  rw [dite_eq_left ha]
  change (activeRow A i.val (active_pos ha) (encodedRow (evalCircuit (Q.circuit m) F) i.val)).eval s = _
  let raw := BitString.block F (Fin.castLE hLM i)
  let canonical := canonicalRow (lfnDimension_pos A m) raw
  calc
    _ = (activeRow A i.val (active_pos ha) canonical).eval s :=
      congrArg (fun word => (activeRow A i.val (active_pos ha) word).eval s) hRow
    _ = (evalRow (lfnDimension_pos A m) canonical (secret A s) ^^ noise A s i) := activeRow_eval hA ha _ _ _
    _ = (evalRow (lfnDimension_pos A m) raw (secret A s) ^^ noise A s i) :=
      congrArg (· ^^ noise A s i) (canonicalRow_eval hk _ _ _)
    _ = _ := congrArg (· ^^ noise A s i) (evalRow_block (lfnDimension_pos A m) F _ _)

end Obfuscation.SPRG.LFNIndex

end
