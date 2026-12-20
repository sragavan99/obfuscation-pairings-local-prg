module

public import Obfuscation.Proofs.lem_canonical_description
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: `CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation`
(`CircuitValue.exists_uniformCircuitFamily`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString`
(`bitsRowWithInput`, `bitsBinaryValue`, `binary_to_unary_bounded`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`
(`bitsTakeWithInput`, `bitsDropWithInput`, `bitsGetDWithInput`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives` (`bitsCons`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv`
(`binary_mod'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog`
(`binary_clog_two`), `CslibFrontier.Foundations.Data.BitString.List` (`listRow_eq_ofFn`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`binaryValue_reverse_ofFn`),
`CslibFrontier.Foundations.Data.List.Lookup` (`List.getD_ofFn_of_lt`), and
`Mathlib.Data.Fin.Tuple.Basic` (`Fin.addCases`, `Fin.append_left`, `Fin.append_right`).

This file evaluates a fixed-width LFN row from its address fields and table.
It compiles that evaluator uniformly and applies the canonical probing procedure
to each retained row. The canonical row
agrees with the source row on every seed, including when source addresses repeat.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNIndex

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem (CanonicalDescriptionUniform probeInputEncoding)

theorem computable_lfnAddressWidth : ComputableInPolyTime lfnAddressWidth encUnary encUnary :=
  binary_clog_two.comp unary_to_binary

theorem computable_localBlockLength (k : ℕ) :
    ComputableInPolyTime (fun n => localBlockLength n k) encUnary encUnary :=
  unary_add' (unary_mul' (const k) computable_lfnAddressWidth) (const (2 ^ k))

/-- Evaluate the table in one row of the description. -/
def evalRow {n k : ℕ} (hn : 0 < n) (row : def_bits (localBlockLength n k))
    (seed : def_bits n) : Bool :=
  lfnTableEval (bitsRight (n := k * lfnAddressWidth n) row) fun p =>
    seed (lfnDecodeAddress hn (BitString.block (bitsLeft row) p))

theorem evalRow_block {n out k : ℕ} (hn : 0 < n) (F : LocalDesc n out k)
    (s : def_bits n) (j : Fin out) :
    evalRow (k := k) hn (BitString.block F j) s = localEval hn F s j := rfl

theorem binaryValue_ofFn {n : ℕ} (x : def_bits n) :
    BitString.binaryValue (List.ofFn x) = (lfnBinaryIndex x).val := by
  rw [lfnBinaryIndex, ← BitString.binaryValue_reverse_ofFn, ← Cslib.ForMathlib.List.reverse_ofFn,
    List.reverse_reverse]

/-- Read one indexed address field in the address-and-table encoding. -/
def rowAddress (n : ℕ) (addresses : List Bool) (p : ℕ) : ℕ :=
  BitString.binaryValue (BitString.listRow (lfnAddressWidth n) p addresses) % n

theorem computable_rowAddress {α : Type} {enc : α ↪ List Bool}
    {n p : α → ℕ} {addresses : α → List Bool}
    (hN : ComputableInPolyTime n enc encUnary) (hPort : ComputableInPolyTime p enc encUnary)
    (hAddresses : ComputableInPolyTime addresses enc encBits) :
    ComputableInPolyTime (fun a => rowAddress (n a) (addresses a) (p a)) enc encUnary := by
  have hBin := bitsBinaryValue.comp
    (bitsRowWithInput (computable_lfnAddressWidth.comp hN) hPort hAddresses)
  exact binary_to_unary_bounded (binary_mod' hBin (unary_to_binary.comp hN)) hN
    (fun a => by
      by_cases h : 0 < n a
      · exact (Nat.mod_lt _ h).le
      · have hz : n a = 0 := Nat.eq_zero_of_not_pos h
        have hword : BitString.listRow (lfnAddressWidth (n a)) (p a) (addresses a) = [] := by
          simp [hz, lfnAddressWidth, BitString.listRow]
        unfold rowAddress
        rw [hword, hz]
        decide)

theorem rowAddress_ofFn {n k : ℕ} (hn : 0 < n) (fields : def_bits (k * lfnAddressWidth n))
    (r : Fin k) : rowAddress n (List.ofFn fields) r.val =
      (lfnDecodeAddress hn (BitString.block fields r)).val := by
  rw [rowAddress, BitString.listRow_eq_ofFn _ r, BitString.ofList_ofFn, binaryValue_ofFn]
  rfl

theorem rowWord_fields {n k : ℕ} (row : def_bits (localBlockLength n k)) :
    List.ofFn row = List.ofFn (bitsLeft (m := 2 ^ k) row) ++
      List.ofFn (bitsRight (n := k * lfnAddressWidth n) row) := by
  let addresses := bitsLeft (n := k * lfnAddressWidth n) row
  let table := bitsRight (n := k * lfnAddressWidth n) row
  have hRow : bitsAppend addresses table = row := by
    funext i
    exact Fin.addCases (fun j => Fin.append_left addresses table j)
      (fun j => Fin.append_right addresses table j) i
  exact (congrArg List.ofFn hRow.symm).trans (List.ofFn_fin_append addresses table)

private def rowEvaluationWord (k : ℕ) (p : ℕ × List Bool) : List Bool :=
  let (n, word) := p
  let addrWidth := k * lfnAddressWidth n
  let addresses := word.take addrWidth
  let table := BitString.listRow (2 ^ k) 0 (word.drop addrWidth)
  let seed := word.drop (localBlockLength n k)
  let arguments := (List.range k).map fun r => seed.getD (rowAddress n addresses r) false
  [table.getD (BitString.binaryValue arguments) false]

private theorem computable_rowEvaluationWord (k : ℕ) :
    ComputableInPolyTime (rowEvaluationWord k) (encProd encUnary encBits) encBits := by
  let h := id' (encIn := encProd encUnary encBits)
  have addrWidth := unary_mul' (const k) (computable_lfnAddressWidth.comp h.fst')
  have addresses := bitsTakeWithInput h.snd' addrWidth
  have table := bitsRowWithInput (const (2 ^ k)) (const 0) (bitsDropWithInput h.snd' addrWidth)
  have seed := bitsDropWithInput h.snd' ((computable_localBlockLength k).comp h.fst')
  let r := id' (encIn := encProd (encProd encUnary encBits) encUnary)
  have arguments : ComputableInPolyTime (fun p : ℕ × List Bool => (List.range k).map fun a =>
      (p.2.drop (localBlockLength p.1 k)).getD
        (rowAddress p.1 (p.2.take (k * lfnAddressWidth p.1)) a) false) (encProd encUnary encBits) encBits := by
    apply mapToBitsWithInput (range.comp (const k))
    exact bitsGetDWithInput (seed.comp r.fst')
      (computable_rowAddress r.fst'.fst' r.snd' (addresses.comp r.fst')) false
  have entry := binary_to_unary_bounded (bitsBinaryValue.comp arguments) (const (2 ^ k))
    (fun p => by simpa only [Function.comp_apply, List.length_map, List.length_range] using
      (BitString.binaryValue_lt_two_pow ((List.range k).map fun r =>
        (p.2.drop (localBlockLength p.1 k)).getD
          (rowAddress p.1 (p.2.take (k * lfnAddressWidth p.1)) r) false)).le)
  exact bitsCons (bitsGetDWithInput table entry false) (const [])

private theorem rowEvaluationWord_eval {n k : ℕ} (hn : 0 < n)
    (row : def_bits (localBlockLength n k)) (seed : def_bits n) :
    rowEvaluationWord k (n, List.ofFn (bitsAppend row seed)) = [evalRow (k := k) hn row seed] := by
  let addresses := bitsLeft (n := k * lfnAddressWidth n) row
  let table := bitsRight (n := k * lfnAddressWidth n) row
  have hInput : List.ofFn (bitsAppend row seed) =
      List.ofFn addresses ++ (List.ofFn table ++ List.ofFn seed) := by
    change List.ofFn (Fin.append row seed) = _
    rw [List.ofFn_fin_append]
    exact (congrArg (· ++ List.ofFn seed) (rowWord_fields (n := n) (k := k) row)).trans
      (List.append_assoc _ _ _)
  have hArguments : ((List.range k).map fun r =>
      (List.ofFn seed).getD (rowAddress n (List.ofFn addresses) r) false) =
        List.ofFn (fun r : Fin k => seed (lfnDecodeAddress hn (BitString.block addresses r))) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [rowAddress_ofFn hn addresses ⟨i, hi⟩]
    exact List.getD_ofFn_of_lt seed (Fin.isLt _) false
  have hDrop : (List.ofFn (bitsAppend row seed)).drop (localBlockLength n k) = List.ofFn seed := by
    change (List.ofFn (Fin.append row seed)).drop (localBlockLength n k) = _
    rw [List.ofFn_fin_append, List.drop_left' List.length_ofFn]
  have hTake : (List.ofFn (bitsAppend row seed)).take (k * lfnAddressWidth n) = List.ofFn addresses := by
    rw [hInput, List.take_left' List.length_ofFn]
  have hTable : BitString.listRow (2 ^ k) 0
      ((List.ofFn (bitsAppend row seed)).drop (k * lfnAddressWidth n)) = List.ofFn table := by
    rw [hInput, List.drop_left' List.length_ofFn, BitString.listRow_zero, BitString.ofList_ofFn_append]
  simp only [rowEvaluationWord, hDrop, hTake, hTable, hArguments, binaryValue_ofFn, evalRow,
    lfnTableEval, addresses, table]
  exact congrArg (fun x => [x]) (List.getD_ofFn_of_lt _ (Fin.isLt _) false)

theorem exists_rowEvaluator (k : ℕ) :
    ∃ E : (n : ℕ) → def_circuit (localBlockLength n k + n) 1,
      ComputableInPolyTime (fun n => (E n).code) encUnary Boolean.encCode ∧
      ∀ n (hn : 0 < n) row seed,
        localPRGEval (E n) row seed 0 = evalRow (k := k) hn row seed := by
  obtain ⟨E, hE, hCorrect⟩ := CircuitValue.exists_uniformCircuitFamily
    (unary_add' (computable_localBlockLength k) id') (const 1) (computable_rowEvaluationWord k)
  refine ⟨E, hE, fun n hn row seed => ?_⟩
  change (E n).eval Boolean.interpretation (bitsAppend row seed) 0 = _
  rw [hCorrect, rowEvaluationWord_eval hn]
  rfl

/-- The row evaluator used as the input to the existing canonical probing algorithm. -/
def rowEvaluator (k n : ℕ) : def_circuit (localBlockLength n k + n) 1 :=
  (exists_rowEvaluator k).choose n

def canonicalRun (k : ℕ) := (canonicalDescriptionUniform k).choose

private theorem canonicalRun_spec (k : ℕ) :
    ComputableInPolyTime (canonicalRun k) probeInputEncoding encBits ∧
    ∀ n out width (hn : 0 < n) (E : def_circuit (width + n) out) (I : def_bits width),
      canonicalRun k (n, out, width, circuitWord E, List.ofFn I) =
        List.ofFn (prgProbedDescription (d := k) hn E I) :=
  (canonicalDescriptionUniform k).choose_spec

/-- The canonical block in the fixed address-and-table encoding. -/
def canonicalRow {n k : ℕ} (hn : 0 < n) (row : def_bits (localBlockLength n k)) :
    def_bits (localBlockLength n k) :=
  BitString.block (prgProbedDescription (d := k) hn (rowEvaluator k n) row) (0 : Fin 1)

def canonicalRowWord (k : ℕ) (p : ℕ × List Bool) : List Bool :=
  let width := localBlockLength p.1 k
  BitString.listRow width 0 (canonicalRun k (p.1, 1, width, circuitWord (rowEvaluator k p.1), p.2))

theorem computable_canonicalRowWord (k : ℕ) :
    ComputableInPolyTime (canonicalRowWord k) (encProd encUnary encBits) encBits := by
  let h := id' (encIn := encProd encUnary encBits)
  have width := (computable_localBlockLength k).comp h.fst'
  have code := Compiler.computable_projectCodeWord.comp ((exists_rowEvaluator k).choose_spec.1.comp h.fst')
  have run := (canonicalRun_spec k).1.comp (h.fst'.prod ((const 1).prod (width.prod (code.prod h.snd'))))
  exact bitsRowWithInput width (const 0) run

theorem canonicalRowWord_eq {n k : ℕ} (hn : 0 < n) (row : def_bits (localBlockLength n k)) :
    canonicalRowWord k (n, List.ofFn row) = List.ofFn (canonicalRow hn row) := by
  let word : def_bits (1 * localBlockLength n k) :=
    prgProbedDescription (d := k) hn (rowEvaluator k n) row
  calc
    _ = BitString.listRow (localBlockLength n k) 0 (List.ofFn word) :=
      congrArg (BitString.listRow (localBlockLength n k) 0)
        ((canonicalRun_spec k).2 n 1 (localBlockLength n k) hn (rowEvaluator k n) row)
    _ = _ := by
      have h := BitString.listRow_eq_ofFn (localBlockLength n k) (0 : Fin 1) (List.ofFn word)
      rw [BitString.ofList_ofFn] at h
      exact h

theorem canonicalRow_eval {n k : ℕ} (hk : 0 < k) (hn : 0 < n)
    (row : def_bits (localBlockLength n k)) (s : def_bits n) :
    evalRow (k := k) hn (canonicalRow hn row) s = evalRow (k := k) hn row s := by
  let f := fun p : Fin k => lfnDecodeAddress hn (BitString.block (bitsLeft (m := 2 ^ k) row) p)
  have hLocal : IsLocal k (localPRGEval (rowEvaluator k n) row) := by
    intro j
    refine ⟨Finset.univ.image f, Finset.card_image_le.trans_eq (by simp), ?_⟩
    intro x y hxy
    have h0 : j = 0 := Subsingleton.elim _ _
    subst j
    unfold rowEvaluator
    rw [(exists_rowEvaluator k).choose_spec.2 n hn row x, (exists_rowEvaluator k).choose_spec.2 n hn row y]
    unfold evalRow
    congr 1
    funext p
    exact hxy (f p) (Finset.mem_image_of_mem f (Finset.mem_univ p))
  obtain ⟨_, _, H⟩ := Obfuscation.lem_canonical_description k hk
  have hCanonical := (H hn (rowEvaluator k n)).2 row hLocal
  change localEval hn (prgProbedDescription (d := k) hn (rowEvaluator k n) row) s 0 = _
  rw [hCanonical.2.1]
  exact (exists_rowEvaluator k).choose_spec.2 n hn row s

end Obfuscation.SPRG.LFNIndex

end
