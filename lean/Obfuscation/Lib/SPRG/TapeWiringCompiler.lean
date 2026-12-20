module

public import Obfuscation.Defs.SPRG.CompiledWiring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` (`id'`, `const`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`comp`, `prod`, `fst'`, `snd'`, `of_enc_eq`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat`
(`unary_mul'`, `unary_add'`, `unary_pow`), its `.Log` module (`unary_clog_const`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends` (`unary_to_binary`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization` (`bitsToNat`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives` (`range`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`
(`length_bits`, `bitsTakeWithInput`, `bitsDropWithInput`, `bitsAppend`, `listTakeWithInput`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString`
(`bitsLow`, `bitsReplicate`, `flatMapToBitsWithInput`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder`
(`computableInPolyTime_frames`, `encList_eq_encList_bits_map`), its `.Prefix` module (`frames_encList_append`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip` (`ofBits_encNat`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`BitString.lowBits_eq_ofFn_equivFin_symm`),
`CslibFrontier.Foundations.Data.BitString.List.Binary` (`BitString.lowBits_mod_two_pow`),
`CslibFrontier.Foundations.Data.BitString.List` (`BitString.ofFn_ofList_eq_take`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.ofFn_blocksEquiv_symm`),
`Mathlib.Data.List.OfFn` (`List.ofFn_fin_append`), and `Init.Data.List.OfFn` (`List.map_ofFn`).

The compiler in `lem:tape-wiring` reads delimiters from the Wire machine's address prefix.
The compiler emits the same addresses at the fixed row width and copies the truth table.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.TapeWiring

open Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem computable_addressWidth : ComputableInPolyTime addressWidth encUnary encUnary :=
  (unary_clog_const 2).comp (unary_add' id' (const 1))

theorem computable_tapeLength (e : ℕ) :
    ComputableInPolyTime (fun m => tapeLength m e) encUnary encUnary :=
  unary_mul' id' ((unary_pow e).comp ((unary_clog_const 2).comp (unary_add' id' (const 2))))

theorem computable_frameHeaderWidth :
    ComputableInPolyTime (fun q => Nat.clog 2 (q + 1)) encUnary encUnary :=
  (unary_clog_const 2).comp (unary_add' id' (const 1))

private theorem list_binaryField (width value : ℕ) :
    List.ofFn (binaryField width value) = BitString.lowBits width value := by
  unfold binaryField
  rw [← BitString.lowBits_eq_ofFn_equivFin_symm, BitString.lowBits_mod_two_pow]

private def frameList (capacity : ℕ) (word : List Bool) : List Bool :=
  BitString.lowBits (Nat.clog 2 (capacity + 1)) word.length ++
    (word ++ List.replicate capacity false).take capacity

private theorem computable_frameList {α : Type} {enc : α ↪ List Bool}
    {capacity : α → ℕ} {word : α → List Bool}
    (hcap : ComputableInPolyTime capacity enc encUnary)
    (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => frameList (capacity a) (word a)) enc encBits :=
  ComputableInPolyTime.bitsAppend
    (bitsLow (computable_frameHeaderWidth.comp hcap) (unary_to_binary.comp (length_bits.comp hword)))
    (bitsTakeWithInput (ComputableInPolyTime.bitsAppend hword ((bitsReplicate false).comp hcap)) hcap)

private theorem frameList_eq (capacity : ℕ) (word : List Bool) :
    frameList capacity word = List.ofFn (frame capacity word) := by
  dsimp only [frameList, frame, framedWidth, bitsAppend]
  rw [List.ofFn_fin_append, list_binaryField]
  congr 1
  change _ = List.ofFn (BitString.ofList capacity word)
  exact (BitString.ofFn_ofList_eq_take capacity word).symm

private def compileRow (m d : ℕ) (word : List Bool) : List Bool :=
  let fields := (frames word).take d
  fields.flatMap (fun field => BitString.lowBits (addressWidth m) (ofBits field)) ++
    word.drop (encList encBits fields).length

private theorem computable_compileRow {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {word : α → List Bool} (d : ℕ)
    (hm : ComputableInPolyTime m enc encUnary) (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => compileRow (m a) d (word a)) enc encBits := by
  let fields := listTakeWithInput (computableInPolyTime_frames.comp hw) (const d)
  let width := computable_addressWidth.comp hm
  exact ComputableInPolyTime.bitsAppend
    (flatMapToBitsWithInput fields (bitsLow (width.comp (fst' id')) (bitsToNat.comp (snd' id'))))
    (bitsDropWithInput hw (length_bits.comp (fields.of_enc_eq (encD := encBits) (fun _ => rfl))))

private theorem compileRow_eq {m : ℕ} (row : Row m) :
    compileRow m row.arity row.machineWord = List.ofFn row.word := by
  let addresses := List.ofFn (fun i => (row.addresses i).val)
  let table := List.ofFn (fun a => row.table ((BitString.equivFin row.arity).symm a))
  have hlength : (addresses.map encNat).length = row.arity := by simp [addresses]
  have hfields : (frames row.machineWord).take row.arity = addresses.map encNat := by
    change (frames (encList encNat addresses ++ table)).take row.arity = _
    rw [frames_encList_append, ← hlength, List.take_append_length]
  dsimp only [compileRow, Row.word, rowWidth, bitsAppend]
  rw [hfields, ← encList_eq_encList_bits_map]
  change (_ ++ (encList encNat addresses ++ table).drop (encList encNat addresses).length) = _
  rw [List.drop_append_length, List.ofFn_fin_append, BitString.ofFn_blocksEquiv_symm]
  apply congrArg (· ++ table)
  simp only [List.flatMap_def, Function.comp_def, ofBits_encNat, addresses,
    List.map_ofFn, list_binaryField]

private theorem compileRow_cast {m d : ℕ} (row : Row m) (hd : row.arity = d) :
    compileRow m d row.machineWord = List.ofFn ((hd ▸ row.word) : def_bits (rowWidth m d)) := by
  subst d
  exact compileRow_eq row

private theorem range_eq_ofFn_val (n : ℕ) :
    List.range n = List.ofFn (fun j : Fin n => j.val) := by
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp

private def compileTapeWord (d e : ℕ) (publicString : ℕ × List Bool → List Bool)
    (wireWord : ℕ × List Bool × ℕ → List Bool) (p : ℕ × ℕ × List Bool) : List Bool :=
  let m := p.1
  let r := p.2.1
  let index := p.2.2
  frameList (tapeLength m e) (publicString (m, index)) ++
    (List.range r).flatMap (fun j => compileRow m d (wireWord (m, index, j)))

private theorem computable_compileTapeWord (d e : ℕ)
    {publicString : ℕ × List Bool → List Bool}
    {wireWord : ℕ × List Bool × ℕ → List Bool}
    (hp : ComputableInPolyTime publicString (encProd encUnary encBits) encBits)
    (hw : ComputableInPolyTime wireWord (encProd encUnary (encProd encBits encNat)) encBits) :
    ComputableInPolyTime (compileTapeWord d e publicString wireWord)
      (encProd encUnary (encProd encUnary encBits)) encBits := by
  let input := encProd encUnary (encProd encUnary encBits)
  let p := id' (encIn := input)
  have hm := p.fst'
  have hr := p.snd'.fst'
  have hi := p.snd'.snd'
  have hm' := hm.comp (fst input encUnary)
  have hi' := hi.comp (fst input encUnary)
  exact ComputableInPolyTime.bitsAppend
    (computable_frameList ((computable_tapeLength e).comp hm) (hp.comp (hm.prod hi)))
    (flatMapToBitsWithInput (range.comp hr)
      (computable_compileRow d hm'
        (hw.comp (hm'.prod (hi'.prod (unary_to_binary.comp (snd input encUnary)))))))

/-- The compiler machine matches the framed public string and the first `r` Wire rows. -/
theorem exists_compileTapeWiring (B : Family) (e : ℕ)
    (hArity : ∀ m, 0 < m → (B.atLength m).FixedArity B.arity)
    (hPublic : B.PublicUniform) (hWire : B.WireUniform) :
    ∃ compile : ℕ × ℕ × List Bool → List Bool,
      ComputableInPolyTime compile (encProd encUnary (encProd encUnary encBits)) encBits ∧
      ∀ (m r : ℕ), 0 < m → ∀ (hr : r ≤ outputLength m B.stretch),
        let A := B.atLength m
        ∀ I ∈ A.indexLaw.support,
          compile (m, r, List.ofFn I) = List.ofFn (A.tapeWiring B.arity e I hr) := by
  obtain ⟨publicString, hp, hPublic_eq⟩ := hPublic
  obtain ⟨wireWord, hw, hWire_eq⟩ := hWire
  refine ⟨compileTapeWord B.arity e publicString wireWord, computable_compileTapeWord _ _ hp hw, ?_⟩
  intro m r hm hr
  dsimp only [compileTapeWord, AtLength.tapeWiring, tapeWiringLength, publicFieldLength, bitsAppend]
  intro I hI
  rw [hPublic_eq m hm I hI, frameList_eq, List.ofFn_fin_append]
  congr 1
  dsimp only [AtLength.slotWiring, slotWiringLength]
  rw [BitString.ofFn_blocksEquiv_symm, List.flatMap_def,
    range_eq_ofFn_val r, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  have hRow := hWire_eq m hm I hI (Fin.castLE hr j)
  change wireWord (m, List.ofFn I, j.val) = _ at hRow
  rw [hRow, dite_eq_left (hArity m hm I hI (Fin.castLE hr j))]
  exact compileRow_cast _ (hArity m hm I hI (Fin.castLE hr j))

end Obfuscation.SPRG.TapeWiring

end
