module

public import Obfuscation.Lib.SPRG.CompiledWiringLaw
public import Obfuscation.Lib.SPRG.TapeWiringCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.Fin.Tuple.Take

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` (`id'`, `const`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`comp`, `prod`, `fst'`, `snd'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat` (`unary_add'`, `unary_mul'`),
its `.Binary` and `.BinaryDiv` modules (`binary_min_unary'`, `binary_mod'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends` (`unary_to_binary`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization` (`bitsToNat`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`
(`length_bits`, `bitsTakeWithInput`, `bitsDropWithInput`, `bitsGetDWithInput`, `listGetDWithInput`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString`
(`bitsRowWithInput`, `bitsRowsWithInput`, `mapToBitsWithInput`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder`
(`computableInPolyTime_frames`, `frames_encList`),
`CslibFrontier.Foundations.Data.BitString.List`
(`BitString.listRows_eq_ofFn`, `BitString.listRow_eq_ofFn`, `BitString.ofList_ofFn`),
`CslibFrontier.Foundations.Data.BitString.Counter` (`BitString.lsbValue_eq_foldr_bit`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`BitString.lsbValue_ofFn`),
`CslibFrontier.Foundations.Data.List.Lookup` (`List.getD_ofFn_of_lt`),
`Mathlib.Data.List.OfFn` (`List.ofFn_fin_append`),
`Mathlib.Data.Fin.Tuple.Take` (`Fin.ofFn_take_eq_take_ofFn`), and `Init.Data.List.OfFn` (`List.map_ofFn`).

The evaluator in `lem:tape-wiring` gets the coin count from the printed sampler word. The evaluator
runs the sampler on the decoded public string and the correct prefix of the tape,
then evaluates the requested row on its seed bits.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.TapeWiring

open Cslib Turing.MultiTapeTM ComputableInPolyTime

private theorem list_split {a b : ℕ} (word : def_bits (a + b)) :
    List.ofFn word = List.ofFn (bitsLeft word) ++ List.ofFn (bitsRight word) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact (Fin.append_left (bitsLeft word) (bitsRight word) i).symm
  · exact (Fin.append_right (bitsLeft word) (bitsRight word) i).symm

private theorem ofBits_ofFn {n : ℕ} (word : def_bits n) :
    ofBits (List.ofFn word) = (BitString.equivFin n word).val := by
  rw [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn]

private def unframeList (capacity : ℕ) (word : List Bool) : List Bool :=
  let width := Nat.clog 2 (capacity + 1)
  (word.drop width).take (min capacity (ofBits (word.take width)))

private theorem computable_unframeList {α : Type} {enc : α ↪ List Bool}
    {capacity : α → ℕ} {word : α → List Bool}
    (hc : ComputableInPolyTime capacity enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => unframeList (capacity a) (word a)) enc encBits := by
  have hwidth := computable_frameHeaderWidth.comp hc
  exact bitsTakeWithInput (bitsDropWithInput hw hwidth)
    (binary_min_unary' hc (bitsToNat.comp (bitsTakeWithInput hw hwidth)))

private theorem unframeList_eq {capacity : ℕ} (word : def_bits (framedWidth capacity)) :
    unframeList capacity (List.ofFn word) = unframe word := by
  let width := Nat.clog 2 (capacity + 1)
  have hSplit : List.ofFn word = List.ofFn (bitsLeft (n := width) word) ++
      List.ofFn (bitsRight (n := width) word) := list_split word
  have hHead : (List.ofFn word).take width = List.ofFn (bitsLeft (n := width) word) := by
    rw [hSplit, List.take_left' List.length_ofFn]
  have hBody : (List.ofFn word).drop width = List.ofFn (bitsRight (n := width) word) := by
    rw [hSplit, List.drop_left' List.length_ofFn]
  change ((List.ofFn word).drop width).take (min capacity (ofBits ((List.ofFn word).take width))) = _
  rw [hHead, hBody, ofBits_ofFn]
  let count := (BitString.equivFin width (bitsLeft (n := width) word)).val
  let body := List.ofFn (bitsRight (n := width) word)
  change body.take (min capacity count) = body.take count
  by_cases h : count ≤ capacity
  · rw [Nat.min_eq_right h]
  · have hb : body.length = capacity := List.length_ofFn
    rw [Nat.min_eq_left (by omega), List.take_of_length_le (by omega : body.length ≤ capacity),
      List.take_of_length_le (by omega : body.length ≤ count)]

private def patternBits (m d : ℕ) (row seed : List Bool) : List Bool :=
  (BitString.listRows d (addressWidth m) row).map
    (fun field => seed.getD (min m (ofBits field % m)) false)

private theorem computable_patternBits {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {row seed : α → List Bool} (d : ℕ)
    (hm : ComputableInPolyTime m enc encUnary)
    (hr : ComputableInPolyTime row enc encBits)
    (hs : ComputableInPolyTime seed enc encBits) :
    ComputableInPolyTime (fun a => patternBits (m a) d (row a) (seed a)) enc encBits := by
  have hFields := bitsRowsWithInput (const d) (computable_addressWidth.comp hm) hr
  have hm' := hm.comp (fst enc encBits)
  have hAddr := bitsToNat.comp (snd enc encBits)
  have hIndex := binary_min_unary' hm' (binary_mod' hAddr (unary_to_binary.comp hm'))
  exact mapToBitsWithInput hFields (bitsGetDWithInput (hs.comp (fst enc encBits)) hIndex false)

private def evalRowList (m d : ℕ) (row seed : List Bool) : Bool :=
  (row.drop (d * addressWidth m)).getD (min (2 ^ d) (ofBits (patternBits m d row seed))) false

private theorem computable_evalRowList {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {row seed : α → List Bool} (d : ℕ)
    (hm : ComputableInPolyTime m enc encUnary)
    (hr : ComputableInPolyTime row enc encBits)
    (hs : ComputableInPolyTime seed enc encBits) :
    ComputableInPolyTime (fun a => evalRowList (m a) d (row a) (seed a)) enc encBool :=
  bitsGetDWithInput (bitsDropWithInput hr (unary_mul' (const d) (computable_addressWidth.comp hm)))
    (binary_min_unary' (const (2 ^ d)) (bitsToNat.comp (computable_patternBits d hm hr hs))) false

private theorem evalRowList_eq {m d : ℕ} (hm : 0 < m) (word : def_bits (rowWidth m d))
    (seed : def_bits m) :
    evalRowList m d (List.ofFn word) (List.ofFn seed) = (readRow (d := d) hm word).eval seed := by
  let fields := bitsLeft (n := d * addressWidth m) (m := 2 ^ d) word
  let table := bitsRight (n := d * addressWidth m) (m := 2 ^ d) word
  have hSplit : List.ofFn word = List.ofFn fields ++ List.ofFn table := list_split word
  have hAddressList :
      BitString.listRows d (addressWidth m) (List.ofFn word) =
        List.ofFn (fun i : Fin d => List.ofFn (BitString.block fields i)) := by
    rw [hSplit, BitString.listRows_eq_ofFn, BitString.ofList_ofFn_append]
  have hPattern : patternBits m d (List.ofFn word) (List.ofFn seed) =
      List.ofFn (fun i : Fin d => seed ((readRow (d := d) hm word).addresses i)) := by
    unfold patternBits
    rw [hAddressList, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    dsimp only [Function.comp_def]
    rw [ofBits_ofFn, Nat.min_eq_right (Nat.mod_lt _ hm).le]
    exact List.getD_ofFn_of_lt seed (Nat.mod_lt _ hm) false
  unfold evalRowList
  rw [hPattern, ofBits_ofFn, Nat.min_eq_right (Fin.isLt _).le]
  have hTable : (List.ofFn word).drop (d * addressWidth m) = List.ofFn table := by
    rw [hSplit, List.drop_left' List.length_ofFn]
  rw [hTable]
  exact List.getD_ofFn_of_lt table (Fin.isLt _) false

private def samplerCoins (word : List Bool) : ℕ :=
  ((frames word).getD 1 []).length

private theorem computable_samplerCoins :
    ComputableInPolyTime samplerCoins encBits encUnary :=
  length_bits.comp (listGetDWithInput computableInPolyTime_frames (const 1) [])

private theorem samplerCoins_samplerWord {n o : ℕ} (A : def_algo n o) :
    samplerCoins (samplerWord A) = A.coins := by
  rw [samplerCoins, samplerWord, frames_encList]
  simp [List.getD_eq_getElem?_getD]

private def evaluateTapeWord (d e : ℕ) (sampler : ℕ × List Bool × List Bool → List Bool)
    (printer : ℕ → List Bool) (p : ℕ × ℕ × List Bool × List Bool × ℕ) : Bool :=
  let m := p.1
  let r := p.2.1
  let word := p.2.2.1
  let tape := p.2.2.2.1
  let j := p.2.2.2.2
  let pubWidth := publicFieldLength m e
  let publicString := unframeList (tapeLength m e) (word.take pubWidth)
  let row := BitString.listRow (rowWidth m d) (min r j) (word.drop pubWidth)
  let seed := sampler (m, publicString, tape.take (samplerCoins (printer m)))
  evalRowList m d row seed

private theorem computable_evaluateTapeWord (d e : ℕ)
    {sampler : ℕ × List Bool × List Bool → List Bool} {printer : ℕ → List Bool}
    (hs : ComputableInPolyTime sampler (encProd encUnary (encProd encBits encBits)) encBits)
    (hc : ComputableInPolyTime printer encUnary encBits) :
    ComputableInPolyTime (evaluateTapeWord d e sampler printer)
      (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encNat)))) encBool := by
  have p := id' (encIn := encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encNat))))
  have hm := p.fst'
  have hr := p.snd'.fst'
  have hw := p.snd'.snd'.fst'
  have ht := p.snd'.snd'.snd'.fst'
  have hj := p.snd'.snd'.snd'.snd'
  have hCapacity := (computable_tapeLength e).comp hm
  have hPubWidth := unary_add' (computable_frameHeaderWidth.comp hCapacity) hCapacity
  have hRowWidth := unary_add' (unary_mul' (const d) (computable_addressWidth.comp hm)) (const (2 ^ d))
  have hCoins := computable_samplerCoins.comp (hc.comp hm)
  have hRow := bitsRowWithInput hRowWidth (binary_min_unary' hr hj)
    (bitsDropWithInput hw hPubWidth)
  have hSeed := hs.comp (hm.prod ((computable_unframeList hCapacity (bitsTakeWithInput hw hPubWidth)).prod
    (bitsTakeWithInput ht hCoins)))
  exact computable_evalRowList d hm hRow hSeed

/-- The evaluator machine reads compiled fields and evaluates the indicated prefix position. -/
theorem exists_evalTapeWiring (B : Family) (hB : B.Valid) (e : ℕ) :
    ∃ run : ℕ × ℕ × List Bool × List Bool × ℕ → Bool,
      ComputableInPolyTime run
        (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encNat)))) encBool ∧
      ∀ (m r : ℕ), 0 < m → ∀ (hr : r ≤ outputLength m B.stretch),
        let A := B.atLength m
        ∀ I ∈ A.indexLaw.support, (A.publicString I).length ≤ tapeLength m e →
        ∀ (hq : A.seedSampler.coins ≤ tapeLength m e)
          (u : def_bits (tapeLength m e)) (j : Fin r),
          run (m, r, List.ofFn (A.tapeWiring B.arity e I hr), List.ofFn u, j.val) =
            A.tapeEval hq I u (Fin.castLE hr j) := by
  obtain ⟨_, _, hShape, _, _, _, ⟨sampler, hs, hSampler⟩, ⟨printer, hp, hPrinter⟩⟩ := hB
  refine ⟨evaluateTapeWord B.arity e sampler printer, computable_evaluateTapeWord _ _ hs hp, ?_⟩
  intro m r hm hr
  dsimp only
  intro I hI hFit hq u j
  let A := B.atLength m
  let frameWord := frame (tapeLength m e) (A.publicString I)
  let rows : def_bits (r * rowWidth m B.arity) := A.slotWiring B.arity I hr
  let tape := Fin.take A.seedSampler.coins hq u
  have hLength : (List.ofFn frameWord).length = publicFieldLength m e := List.length_ofFn
  have hWord : List.ofFn (A.tapeWiring B.arity e I hr) = List.ofFn frameWord ++ List.ofFn rows :=
    List.ofFn_fin_append _ _
  have hPublic : unframeList (tapeLength m e) (List.ofFn frameWord) = A.publicString I :=
    (unframeList_eq frameWord).trans (unframe_frame _ hFit)
  have hTape : (List.ofFn u).take (samplerCoins (printer m)) = List.ofFn tape := by
    rw [hPrinter m hm, samplerCoins_samplerWord]
    exact (Fin.ofFn_take_eq_take_ofFn hq u).symm
  have hSeed : sampler (m, A.publicString I, List.ofFn tape) = List.ofFn (A.seedFromTape hq I u) :=
    hSampler m hm (A.publicString I) ((hShape m hm).2.2.1 I hI).1 tape
  dsimp only [evaluateTapeWord]
  rw [hWord, List.take_left' hLength, List.drop_left' hLength, Nat.min_eq_right j.isLt.le,
    hPublic, hTape, hSeed, BitString.listRow_eq_ofFn _ j, BitString.ofList_ofFn, evalRowList_eq hm]
  change (readSlotRow hm rows j).eval (A.seedFromTape hq I u) = A.tapeEval hq I u (Fin.castLE hr j)
  rw [A.readSlotRow_slotWiring hm (hShape m hm).1 I hI hr j]
  exact (hShape m hm).2.1 I hI _ (Fin.castLE hr j) |>.symm

end Obfuscation.SPRG.TapeWiring

end
