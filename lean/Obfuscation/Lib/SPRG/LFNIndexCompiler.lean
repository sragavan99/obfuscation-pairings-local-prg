module

public import Obfuscation.Lib.SPRG.LFNIndexCanonical
public import Obfuscation.Lib.SPRG.LFNIndexGeometry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-!
Outside Lean: `CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation`
(`CircuitValue.exists_uniformCircuitFamily`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder`
(`Decoder.list`, `Decoder.decode_enc`, `Decoder.computableInPolyTime`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString`
(`bitsRowsWithInput`, `flatMapToBitsWithInput`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`
(`bitsAppend`, `listGetDWithInput`, `length_list'`), and
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops` (`polyBounded`).

The indexed word has a unary seed-length header. At active lengths the header
is followed by the canonical blocks for the first L source rows. The uniform
sampler printer gets the width of the raw source description from its circuit's
output list. The compiler size bound counts ports and incidences. The active
branch also leaves room for the other terms of the transfer bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNIndex

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem (lfnActivityOnset lfnDimension lfnBucketWidth)

def headerWord (m : ℕ) : List Bool := encUnary m ++ [false]

theorem headerWord_length (m : ℕ) : (headerWord m).length = m + 1 := by
  simp [headerWord, encUnary_apply]

theorem computable_headerWord : ComputableInPolyTime headerWord encUnary encBits :=
  ComputableInPolyTime.bitsAppend (of_eq (fun _ => rfl)) (const [false])

theorem headerWord_findIdx (m : ℕ) (tail : List Bool) :
    (headerWord m ++ tail).findIdx (! ·) = m := by
  simp only [headerWord, encUnary_apply, List.append_assoc, List.singleton_append]
  induction m with
  | zero => simp [List.findIdx_cons]
  | succ m ih => simp [List.replicate_succ, List.findIdx_cons, ih]

def sourceWidth (A k : ℕ) (rho : ℝ) (m : ℕ) : ℕ :=
  localDescLength (lfnDimension A m) (lfnStretch (lfnDimension A m) rho) k

def indexWidth (A k m : ℕ) : ℕ :=
  m + 1 + if lfnActivityOnset A ≤ m then localDescLength (lfnDimension A m) (lfnBucketWidth A m) k else 0

theorem computable_indexWidth (A k : ℕ) :
    ComputableInPolyTime (indexWidth A k) encUnary encUnary :=
  unary_add' (unary_add' id' (const 1)) (ite_decide (computable_active A)
    (unary_mul' (computable_bucketWidth A) ((computable_localBlockLength k).comp (computable_dimension A)))
    (const 0))

def canonicalPrefixWord (n L k : ℕ) (word : List Bool) : List Bool :=
  (BitString.listRows L (localBlockLength n k) word).flatMap (fun r => canonicalRowWord k (n, r))

private theorem canonicalRowWord_length (n k : ℕ) (word : List Bool) :
    (canonicalRowWord k (n, word)).length = localBlockLength n k :=
  BitString.length_listRow _ _ _

theorem canonicalPrefixWord_length (n L k : ℕ) (word : List Bool) :
    (canonicalPrefixWord n L k word).length = localDescLength n L k := by
  unfold canonicalPrefixWord localDescLength
  let words := BitString.listRows L (localBlockLength n k) word
  calc
    (words.flatMap (fun r => canonicalRowWord k (n, r))).length = words.length * localBlockLength n k := by
      induction words with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.length_append, canonicalRowWord_length, ih, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ = L * localBlockLength n k := by rw [BitString.length_listRows]

theorem canonicalPrefixWord_row {n L M k : ℕ} (hn : 0 < n) (fit : L ≤ M)
    (F : LocalDesc n M k) (j : Fin L) :
    BitString.listRow (localBlockLength n k) j.val (canonicalPrefixWord n L k (List.ofFn F)) =
      List.ofFn (canonicalRow hn (BitString.block F (Fin.castLE fit j))) := by
  let word : def_bits (M * localBlockLength n k) := F
  let rows := BitString.listRows L (localBlockLength n k) (List.ofFn word)
  have hJ : j.val < rows.length := by simp [rows]
  have hRead : rows[j.val] = List.ofFn (BitString.block word (Fin.castLE fit j)) := by
    have h := BitString.listRow_eq_ofFn (localBlockLength n k) (Fin.castLE fit j) (List.ofFn word)
    rw [BitString.ofList_ofFn] at h
    simpa only [rows, BitString.listRows, List.getElem_map, List.getElem_range, Fin.val_castLE] using h
  have hPrefix := BitString.listRow_flatMap_append (fun r => canonicalRowWord k (n, r)) rows
    (fun r _ => canonicalRowWord_length n k r) [] j.val hJ
  rw [List.append_nil] at hPrefix
  exact hPrefix.trans ((congrArg (fun r => canonicalRowWord k (n, r)) hRead).trans
    (canonicalRowWord_eq hn _))

def indexWord (A k : ℕ) (p : ℕ × List Bool) : List Bool :=
  headerWord p.1 ++ if lfnActivityOnset A ≤ p.1 then
    canonicalPrefixWord (lfnDimension A p.1) (lfnBucketWidth A p.1) k p.2 else []

theorem indexWord_length (A k m : ℕ) (word : List Bool) :
    (indexWord A k (m, word)).length = indexWidth A k m := by
  by_cases h : lfnActivityOnset A ≤ m <;>
    simp [indexWord, indexWidth, h, headerWord_length, canonicalPrefixWord_length]

theorem computable_indexWord (A k : ℕ) :
    ComputableInPolyTime (indexWord A k) (encProd encUnary encBits) encBits := by
  let h := id' (encIn := encProd encUnary encBits)
  have hn := (computable_dimension A).comp h.fst'
  have hL := (computable_bucketWidth A).comp h.fst'
  have rowWidth := (computable_localBlockLength k).comp hn
  have rows := bitsRowsWithInput hL rowWidth h.snd'
  have part : ComputableInPolyTime
      (fun p : ℕ × List Bool => canonicalPrefixWord (lfnDimension A p.1) (lfnBucketWidth A p.1) k p.2)
      (encProd encUnary encBits) encBits := by
    unfold canonicalPrefixWord
    apply flatMapToBitsWithInput rows
    exact (computable_canonicalRowWord k).comp ((hn.comp (fst _ _)).prod (snd _ _))
  exact ComputableInPolyTime.bitsAppend (computable_headerWord.comp h.fst')
    (ite_decide ((computable_active A).comp h.fst') part (const []))

def sourceFields (print : ℕ → List Bool) (n : ℕ) : List (List Bool) :=
  (Decoder.list Decoder.bits).decode (print n)

def sourceCode (print : ℕ → List Bool) (n : ℕ) : CircuitCode :=
  Compiler.projectCodeDecoder.decode ((sourceFields print n).getD 1 [])

theorem computable_sourceFields {print : ℕ → List Bool}
    (hp : ComputableInPolyTime print encUnary encBits) :
    ComputableInPolyTime (sourceFields print) encUnary (encList encBits) :=
  (Decoder.list Decoder.bits).computableInPolyTime.comp hp

theorem computable_sourceCode {print : ℕ → List Bool}
    (hp : ComputableInPolyTime print encUnary encBits) :
    ComputableInPolyTime (sourceCode print) encUnary Boolean.encCode :=
  Compiler.computable_projectCodeDecoder.comp (listGetDWithInput (computable_sourceFields hp) (const 1) [])

theorem sourceCode_eq {k : ℕ} {rho : ℝ} {S : LFNSamplerFamily k rho} {print : ℕ → List Bool}
    (hprint : ∀ n (hn : 0 < n), print n = lfnSamplerDescription (S n hn))
    (n : ℕ) (hn : 0 < n) : sourceCode print n = (S n hn).circuit.code := by
  simp only [sourceCode, sourceFields, hprint n hn, lfnSamplerDescription, Decoder.decode_enc,
    List.getD_cons_succ, List.getD_cons_zero, circuitWord]

private theorem computable_sourceWidth {k : ℕ} {rho : ℝ} {S : LFNSamplerFamily k rho}
    (A : ℕ) (hS : LFNUniform S) : ComputableInPolyTime (sourceWidth A k rho) encUnary encUnary := by
  obtain ⟨print, hPrint, hprint⟩ := hS
  have code := (computable_sourceCode hPrint).comp (computable_dimension A)
  exact (length_list' code.snd').of_enc_eq (fun m => by
    change encUnary (sourceWidth A k rho m) = encUnary ((sourceCode print (lfnDimension A m)).2.length)
    rw [sourceCode_eq hprint (lfnDimension A m) (Obfuscation.Theorem.lfnDimension_pos A m)]
    simp [sourceWidth, Circuit.code])

/-- The active index processor and the fixed polynomial reserve for its circuit overhead. -/
structure IndexCompiler (A k : ℕ) (rho : ℝ) where
  circuit : ∀ m, def_circuit (sourceWidth A k rho m) (indexWidth A k m)
  codePoly : ComputableInPolyTime (fun m => (circuit m).code) encUnary Boolean.encCode
  evalWord : ∀ m F, List.ofFn (evalCircuit (circuit m) F) = indexWord A k (m, List.ofFn F)
  overheadMajorant : Polynomial ℕ
  overhead_le : ∀ m, circuitSize (circuit m) + 2 * sourceWidth A k rho m + 2 * lfnBucketWidth A m
    ≤ overheadMajorant.eval m

theorem exists_indexCompiler {k : ℕ} {rho : ℝ} {S : LFNSamplerFamily k rho} (A : ℕ)
    (hS : LFNUniform S) : Nonempty (IndexCompiler A k rho) := by
  have hW := computable_sourceWidth A hS
  have hI := computable_indexWidth A k
  obtain ⟨E, hE, hEval⟩ := CircuitValue.exists_uniformCircuitFamily hW hI (computable_indexWord A k)
  have gates : ComputableInPolyTime (fun m => (E m).size) encUnary encUnary :=
    (length_list' hE.fst').of_enc_eq (fun m => congrArg encUnary (Circuit.length_code_fst (E m)).symm)
  have budget := unary_add'
    (unary_add' (unary_add' hW (unary_mul' (const 2) hI)) (unary_mul' (const 3) gates))
    (unary_add' (unary_mul' (const 2) hW) (unary_mul' (const 2) (computable_bucketWidth A)))
  obtain ⟨p, hp⟩ := budget.polyBounded.exists_polynomial
  refine ⟨⟨E, hE, ?_, p, ?_⟩⟩
  · intro m F
    refine List.ext_getElem (by simp [indexWord_length]) fun i hi hj => ?_
    simp only [List.getElem_ofFn, hEval]
    exact List.getD_eq_getElem _ _ hj
  · intro m
    have hSize := circuitSize_le_of_gateCount (E m) le_rfl
    have hPoly := hp m
    simp only [encUnary_apply, List.length_replicate] at hPoly
    omega

end Obfuscation.SPRG.LFNIndex

end
