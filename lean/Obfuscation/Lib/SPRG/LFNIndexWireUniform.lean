module

public import Obfuscation.Lib.SPRG.LFNIndexWire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString`
(`bitsRowWithInput`),
`PolyTime.Nat` (`unary_add'`), `PolyTime.Nat.Binary` (`binary_min_unary'`),
`PolyTime.Nat.Div` (`unary_mod'`),
`PolyTime.List` (`bitsAppend`, `bitsDropWithInput`, `bitsTakeWithInput`, `bitsGetDWithInput`),
`Internal.PolyTimePiPrimitives` (`ofFn`), `Internal.PolyTimeListToBits` (`listToBits`),
`Internal.PolyTimeNatFrontends` (`unary_to_binary`),
`Internal.PolyTimePrimitives` (`bool_xor`, `fst'`, `snd'`),
`CslibFrontier.Foundations.Data.BitString.List` (`ofFn_ofList`, `length_listRow`),
`CslibFrontier.Foundations.Data.List.Lookup` (`List.getD_ofFn_of_lt`), and
`Mathlib.Data.Fin.Tuple.Basic` (`Fin.addCases`, `Fin.append_left`, `Fin.append_right`).

The Wire program takes the unary seed length, skips the
fixed index header and extracts the requested canonical block. It prints the stored and
bucket addresses and enumerates the fixed-size truth table in the structured-seed
codec. The agreement claim covers supported index words and valid positions.
The total machine uses the modular address decoder and caps a binary position
by L before converting it to unary. At inactive lengths it prints the zero row.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNIndex

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem (lfnActivityOnset lfnDimension lfnDimension_pos lfnBucketWidth)
open Obfuscation.SPRG.LFNSeed (seedAddress)

private def activeAddresses (A k m i : ℕ) (word : List Bool) : Fin (k + 2 * A) → ℕ :=
  let n := lfnDimension A m
  let fields := word.take (k * lfnAddressWidth n)
  Fin.append (fun p : Fin k => rowAddress n fields p.val % m)
    (fun r : Fin (2 * A) => seedAddress A m i (r.val / 2) (decide (r.val % 2 = 1)) % m)

private def activeTable (A k m : ℕ) (word : List Bool) (a : Fin (2 ^ (k + 2 * A))) : Bool :=
  let input := (BitString.equivFin (k + 2 * A)).symm a
  let table := word.drop (k * lfnAddressWidth (lfnDimension A m))
  let sourceEntry := lfnBinaryIndex (bitsLeft (m := 2 * A) input)
  table.getD sourceEntry.val false ^^ tableProductParity (bitsRight (n := k) input)

private def activeRowWord (A k m i : ℕ) (word : List Bool) : List Bool :=
  encList encNat (List.ofFn (activeAddresses A k m i word)) ++ List.ofFn (activeTable A k m word)

private theorem computable_activeRowWord {α : Type} {enc : α ↪ List Bool}
    {m i : α → ℕ} {word : α → List Bool} (A k : ℕ)
    (hm : ComputableInPolyTime m enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => activeRowWord A k (m x) (i x) (word x)) enc encBits := by
  have hn := (computable_dimension A).comp hm
  have hwidth := unary_mul' (const k) (computable_lfnAddressWidth.comp hn)
  have fields := bitsTakeWithInput hw hwidth
  have table := bitsDropWithInput hw hwidth
  unfold activeRowWord
  apply ComputableInPolyTime.bitsAppend
  · have addresses : ComputableInPolyTime (fun x => List.ofFn (activeAddresses A k (m x) (i x) (word x)))
        enc (encList encNat) := by
      apply ComputableInPolyTime.ofFn
      intro r
      refine Fin.addCases (fun p => ?_) (fun p => ?_) r
      · simpa only [activeAddresses, Fin.append_left, Function.comp_def] using
          (unary_to_binary.comp (unary_mod' (computable_rowAddress hn (const p.val) fields) hm))
      · simpa only [activeAddresses, Fin.append_right, Function.comp_def] using
          (unary_to_binary.comp (unary_mod' (computable_seedAddress A hm hi (const (p.val / 2))
            (const (decide (p.val % 2 = 1)))) hm))
    exact addresses.of_enc_eq (fun _ => rfl)
  · apply listToBits.comp
    apply ComputableInPolyTime.ofFn
    intro a
    let input := (BitString.equivFin (k + 2 * A)).symm a
    exact bool_xor.comp ((bitsGetDWithInput table (const (lfnBinaryIndex (bitsLeft (m := 2 * A) input)).val) false).prod
      (const (tableProductParity (bitsRight (n := k) input))))

private theorem activeRowWord_eq {A k m i : ℕ} (hm : 0 < m)
    (row : def_bits (localBlockLength (lfnDimension A m) k)) :
    activeRowWord A k m i (List.ofFn row) = (activeRow A i hm row).machineWord := by
  let n := lfnDimension A m
  let fields := bitsLeft (n := k * lfnAddressWidth n) row
  let table := bitsRight (n := k * lfnAddressWidth n) row
  have hFields : (List.ofFn row).take (k * lfnAddressWidth n) = List.ofFn fields := by
    rw [rowWord_fields (n := n) (k := k), List.take_left' List.length_ofFn]
  have hTable : (List.ofFn row).drop (k * lfnAddressWidth n) = List.ofFn table := by
    rw [rowWord_fields (n := n) (k := k), List.drop_left' List.length_ofFn]
  unfold activeRowWord Row.machineWord
  refine congrArg₂ List.append (congrArg (encList encNat) ?_) ?_
  · apply congrArg List.ofFn
    funext r
    refine Fin.addCases (fun p => ?_) (fun p => ?_) r
    · simp only [activeAddresses, activeRow, Fin.append_left]
      change rowAddress n ((List.ofFn row).take (k * lfnAddressWidth n)) p.val % m =
        (seedHeadAddress (lfnDimension_pos A m) row p).val % m
      rw [hFields]
      exact congrArg (· % m) (rowAddress_ofFn (lfnDimension_pos A m) fields p)
    · simp only [activeAddresses, activeRow, Fin.append_right]
  · apply congrArg List.ofFn
    funext a
    let input := (BitString.equivFin (k + 2 * A)).symm a
    let entry := lfnBinaryIndex (bitsLeft (m := 2 * A) input)
    change (((List.ofFn row).drop (k * lfnAddressWidth n)).getD entry.val false ^^
      tableProductParity (bitsRight (n := k) input)) =
      (table entry ^^ tableProductParity (bitsRight (n := k) input))
    rw [hTable]
    exact congrArg (· ^^ tableProductParity (bitsRight (n := k) input))
      (List.getD_ofFn_of_lt table entry.isLt false)

private def defaultRowWord (d : ℕ) : List Bool :=
  encList encNat (List.ofFn (fun _ : Fin d => 0)) ++ List.ofFn (fun _ : Fin (2 ^ d) => false)

private def wireWord (A k : ℕ) (p : ℕ × List Bool × ℕ) : List Bool :=
  let m := p.1
  if lfnActivityOnset A ≤ m then
    let i := min (lfnBucketWidth A m) p.2.2
    let row := BitString.listRow (localBlockLength (lfnDimension A m) k) i (p.2.1.drop (m + 1))
    activeRowWord A k m i row
  else defaultRowWord (k + 2 * A)

private theorem computable_wireWord (A k : ℕ) :
    ComputableInPolyTime (wireWord A k) (encProd encUnary (encProd encBits encNat)) encBits := by
  let p := id' (encIn := encProd encUnary (encProd encBits encNat))
  have hm := p.fst'
  have hi := binary_min_unary' ((computable_bucketWidth A).comp hm) p.snd'.snd'
  have hwidth := (computable_localBlockLength k).comp ((computable_dimension A).comp hm)
  have hrow := bitsRowWithInput hwidth hi (bitsDropWithInput p.snd'.fst' (unary_add' hm (const 1)))
  exact ite_decide ((computable_active A).comp hm) (computable_activeRowWord A k hm hi hrow)
    (const (defaultRowWord (k + 2 * A)))

/-- One polynomial-time program prints the typed Wire from the unary length, index and position. -/
theorem IndexCompiler.wireUniform {A k : ℕ} {rho : ℝ} (Q : IndexCompiler A k rho)
    (S : LFNSamplerFamily k rho) :
    ∃ run : ℕ × List Bool × ℕ → List Bool,
      ComputableInPolyTime run (encProd encUnary (encProd encBits encNat)) encBits ∧
      ∀ m, 0 < m → ∀ I : def_bits (indexWidth A k m), I ∈ (lfnSamplerLaw (Q.sampler S m)).support →
        ∀ i, (lfnActivityOnset A ≤ m → i < lfnBucketWidth A m) →
          run (m, List.ofFn I, i) = (wire A k I i).machineWord := by
  refine ⟨wireWord A k, computable_wireWord A k, fun m hm I _ i hi => ?_⟩
  unfold wireWord wire
  by_cases ha : lfnActivityOnset A ≤ m
  · rw [ite_eq_left ha, dite_eq_left ha, Nat.min_eq_right (hi ha).le]
    let n := lfnDimension A m
    let row := BitString.listRow (localBlockLength n k) i ((List.ofFn I).drop (m + 1))
    have hRow : List.ofFn (encodedRow I i) = row := BitString.ofFn_ofList (BitString.length_listRow ..)
    exact (congrArg (activeRowWord A k m i) hRow.symm).trans (activeRowWord_eq hm (encodedRow I i))
  · rw [ite_eq_right ha, dite_eq_right ha, dite_eq_left hm]
    rfl

end Obfuscation.SPRG.LFNIndex

end
