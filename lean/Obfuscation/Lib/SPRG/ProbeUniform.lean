module

public import Obfuscation.Statements.lem_canonical_description
public import Obfuscation.Defs.SPRG.Hypothesis
public import Obfuscation.Lib.LFNProbeFlags
public import Obfuscation.Lib.CompilerProof.UniformCircuitCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.List.OfFnPositions
public import Mathlib.Data.List.GetD

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.EvaluationTime`
(`computableInPolyTime_evalCircuitOutputs`, `evalCircuitOutputs_code`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo` (`listsUpTo`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy` (`dedup`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`
(`mapWithInput`, `anyWithInput`, `filterWithInput`, `listGetDWithInput`, `bitsAppend`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString`
(`bitsGetDWithInput`, `bitsLow`, `mapToBitsWithInput`, `flatMapToBitsWithInput`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership` (`contains`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat` (`unary_add'`, `unary_sub'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog` (`binary_clog_two`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup` (`getElem?`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives` (`range`, `bitsReverse`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends`
(`unary_to_binary`, `binary_testBit`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives` (`optionSome`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives` (`decide_eq'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`bool_not`, `bool_and'`, `bool_xor`, `of_enc_eq`),
`CslibFrontier.Foundations.Data.List.ListsUpTo` (`List.mem_listsUpTo`),
`CslibFrontier.Foundations.Data.List.OfFnPositions` (`Cslib.ForMathlib.List.reverse_ofFn`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`BitString.equivFin_symm_apply`),
`CslibFrontier.Foundations.Data.BitString.List.Binary` (`BitString.lowBits_eq_ofFn`),
`CslibFrontier.Foundations.Data.BitString.Block`
(`BitString.ofFn_blocksEquiv_symm`, `BitString.block_blocksEquiv_symm`),
`Mathlib.Data.List.Sort` (`List.Pairwise.eq_of_mem_iff`, `List.sortedLT_range`),
`Mathlib.Data.List.Dedup` (`List.mem_dedup`), `Mathlib.Data.List.GetD` (`List.getD_map`),
and `Mathlib.Data.Finset.Card` (`Finset.card_le_card`, `List.toFinset_card_le`).

The uniform program enumerates supports of at most d coordinates and evaluates
the existing local description probes. Its output uses the project's circuit
decoder, address order and row encoding.
-/

@[expose] public section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem (ProbeInput probeInputEncoding CanonicalDescriptionUniform)

private def probeSupports (n d : ℕ) : List (List ℕ) :=
  (((List.range n).listsUpTo d).map fun S => (List.range n).filter (S.contains ·)).dedup

private def probeSeed (n : ℕ) (S : List ℕ) : List Bool :=
  (List.range n).map (S.contains ·)

private def probeOutput (code : CircuitCode) (index seed : List Bool) (j : ℕ) : Bool :=
  (evalCircuitOutputs code (index ++ seed)).getD j false

private def detectedAddresses (n d : ℕ) (code : CircuitCode) (index : List Bool) (j : ℕ) : List ℕ :=
  (List.range n).filter fun a => (probeSupports n d).any fun S =>
    S.contains a && (probeOutput code index (probeSeed n S) j ^^
      probeOutput code index (probeSeed n (S.filter fun b => !decide (b = a))) j)

private def tableSeed (n d : ℕ) (addresses : List ℕ) (entry : ℕ) : List Bool :=
  (List.range n).map fun a => (List.range d).any fun r =>
    decide (addresses[r]? = some a) && entry.testBit (d - (r + 1))

private def probeBlock (n d : ℕ) (code : CircuitCode) (index : List Bool) (j : ℕ) : List Bool :=
  let addresses := detectedAddresses n d code index j
  let fields := (List.range d).flatMap fun r =>
    (BitString.lowBits (lfnAddressWidth n) (addresses.getD r 0)).reverse
  fields ++ (List.range (2 ^ d)).map fun entry => probeOutput code index (tableSeed n d addresses entry) j

private def probeWord (d : ℕ) (p : ProbeInput) : List Bool :=
  let (n, out, _, word, index) := p
  let code := Compiler.projectCodeDecoder.decode word
  (List.range out).flatMap (probeBlock n d code index)

private theorem computable_probeSupports {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (d : ℕ) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => probeSupports (n x) d) enc (encList (encList encUnary)) := by
  unfold probeSupports
  apply dedup
  apply mapWithInput ((range.comp hn).listsUpTo d)
  let h := id' (encIn := encProd enc (encList encUnary))
  apply filterWithInput (range.comp (hn.comp h.fst'))
  exact contains (h.snd'.comp (fst _ _)) (snd _ _)

private theorem computable_probeSeed {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    {S : α → List ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encUnary)) :
    ComputableInPolyTime (fun x => probeSeed (n x) (S x)) enc encBits :=
  mapToBitsWithInput (range.comp hn) (contains (hS.comp (fst _ _)) (snd _ _))

private theorem computable_probeOutput {α : Type} {enc : α ↪ List Bool}
    {code : α → CircuitCode} {index seed : α → List Bool} {j : α → ℕ}
    (hCode : ComputableInPolyTime code enc Boolean.encCode)
    (hIndex : ComputableInPolyTime index enc encBits)
    (hSeed : ComputableInPolyTime seed enc encBits)
    (hJ : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => probeOutput (code x) (index x) (seed x) (j x)) enc encBool :=
  bitsGetDWithInput
    (computableInPolyTime_evalCircuitOutputs hCode (ComputableInPolyTime.bitsAppend hIndex hSeed))
    hJ false

private theorem computable_detectedAddresses {α : Type} {enc : α ↪ List Bool}
    {n j : α → ℕ} {code : α → CircuitCode} {index : α → List Bool} (d : ℕ)
    (hN : ComputableInPolyTime n enc encUnary) (hJ : ComputableInPolyTime j enc encUnary)
    (hCode : ComputableInPolyTime code enc Boolean.encCode)
    (hIndex : ComputableInPolyTime index enc encBits) :
    ComputableInPolyTime (fun x => detectedAddresses (n x) d (code x) (index x) (j x))
      enc (encList encUnary) := by
  unfold detectedAddresses
  apply filterWithInput (range.comp hN)
  let coordinate := id' (encIn := encProd enc encUnary)
  apply anyWithInput (computable_probeSupports d (hN.comp coordinate.fst'))
  let probe := id' (encIn := encProd (encProd enc encUnary) (encList encUnary))
  have input := probe.fst'.fst'
  have address := probe.fst'.snd'
  have support := probe.snd'
  have erased := filterWithInput (test := fun p b => !decide (b = p.1.2)) support
    (bool_not.comp (decide_eq' (snd _ _) (address.comp (fst _ _))))
  have full := computable_probeOutput (hCode.comp input) (hIndex.comp input)
    (computable_probeSeed (hN.comp input) support) (hJ.comp input)
  have minus := computable_probeOutput (hCode.comp input) (hIndex.comp input)
    (computable_probeSeed (hN.comp input) erased) (hJ.comp input)
  exact bool_and' (contains support address) (bool_xor.comp (full.prod minus))

private theorem computable_tableSeed {α : Type} {enc : α ↪ List Bool}
    {n entry : α → ℕ} {addresses : α → List ℕ} (d : ℕ)
    (hN : ComputableInPolyTime n enc encUnary)
    (hAddresses : ComputableInPolyTime addresses enc (encList encUnary))
    (hEntry : ComputableInPolyTime entry enc encUnary) :
    ComputableInPolyTime (fun x => tableSeed (n x) d (addresses x) (entry x)) enc encBits := by
  unfold tableSeed
  apply mapToBitsWithInput (range.comp hN)
  apply anyWithInput (range.comp (const d))
  let h := id' (encIn := encProd (encProd enc encUnary) encUnary)
  have found := ComputableInPolyTime.getElem? (encA := encUnary) (hAddresses.comp h.fst'.fst') h.snd'
  have digit := unary_sub' (const d) (unary_add' h.snd' (const 1))
  exact bool_and' (decide_eq' found ((optionSome encUnary).comp h.fst'.snd'))
    (binary_testBit (unary_to_binary.comp (hEntry.comp h.fst'.fst')) digit)

private theorem computable_probeBlock {α : Type} {enc : α ↪ List Bool}
    {n j : α → ℕ} {code : α → CircuitCode} {index : α → List Bool} (d : ℕ)
    (hN : ComputableInPolyTime n enc encUnary) (hJ : ComputableInPolyTime j enc encUnary)
    (hCode : ComputableInPolyTime code enc Boolean.encCode)
    (hIndex : ComputableInPolyTime index enc encBits) :
    ComputableInPolyTime (fun x => probeBlock (n x) d (code x) (index x) (j x)) enc encBits := by
  unfold probeBlock
  have addresses := computable_detectedAddresses d hN hJ hCode hIndex
  apply ComputableInPolyTime.bitsAppend
  · apply flatMapToBitsWithInput (range.comp (const d))
    let h := id' (encIn := encProd enc encUnary)
    have hWidth := (binary_clog_two.comp unary_to_binary).comp (hN.comp h.fst')
    have hAddress := listGetDWithInput (addresses.comp h.fst') h.snd' 0
    exact bitsReverse.comp (bitsLow hWidth (unary_to_binary.comp hAddress))
  · apply mapToBitsWithInput (range.comp (const (2 ^ d)))
    let h := id' (encIn := encProd enc encUnary)
    exact computable_probeOutput (hCode.comp h.fst') (hIndex.comp h.fst')
      (computable_tableSeed d (hN.comp h.fst') (addresses.comp h.fst') h.snd') (hJ.comp h.fst')

private theorem computable_probeWord (d : ℕ) :
    ComputableInPolyTime (probeWord d) probeInputEncoding encBits := by
  change ComputableInPolyTime
    (fun p : ProbeInput => (List.range p.2.1).flatMap
      (probeBlock p.1 d (Compiler.projectCodeDecoder.decode p.2.2.2.1) p.2.2.2.2))
    (encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits encBits)))) encBits
  apply flatMapToBitsWithInput (range.comp (snd _ _).fst')
  let h := id' (encIn := encProd probeInputEncoding encUnary)
  exact computable_probeBlock d h.fst'.fst' h.snd'
    (Compiler.computable_projectCodeDecoder.comp h.fst'.snd'.snd'.snd'.fst')
    h.fst'.snd'.snd'.snd'.snd'

private theorem ofFn_range {β : Type*} {n : ℕ} (f : ℕ → β) :
    List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

private theorem mem_sort_map_val {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    a.val ∈ S.sort.map Fin.val ↔ a ∈ S := by
  simp only [List.mem_map, Finset.mem_sort]
  exact ⟨fun ⟨b, hb, hba⟩ => Fin.ext hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

private theorem sortedFilter_eq {n : ℕ} (S : Finset (Fin n)) (test : ℕ → Bool)
    (hTest : ∀ a : Fin n, test a.val = true ↔ a ∈ S) :
    (List.range n).filter test = S.sort.map Fin.val := by
  have hLeft := (List.pairwise_lt_range (n := n)).filter test
  have hRight : (S.sort.map Fin.val).Pairwise (· < ·) :=
    S.sortedLT_sort.pairwise.map _ (fun _ _ h => h)
  refine hLeft.eq_of_mem_iff hRight fun a => ?_
  simp only [List.mem_filter, List.mem_range, List.mem_map, Finset.mem_sort]
  exact ⟨fun ⟨h, ht⟩ => ⟨⟨a, h⟩, (hTest ⟨a, h⟩).mp ht, rfl⟩,
    fun ⟨b, hb, hba⟩ => hba ▸ ⟨b.isLt, (hTest b).mpr hb⟩⟩

private theorem mem_probeSupports_iff {n d : ℕ} {P : List ℕ} :
    P ∈ probeSupports n d ↔ ∃ S ∈ prgProbeSets n d, P = S.sort.map Fin.val := by
  rw [probeSupports, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    let S := (Finset.univ : Finset (Fin n)).filter fun a => a.val ∈ Q
    have hCard : S.card ≤ d := calc
      S.card = (S.map Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ Q.toFinset.card := Finset.card_le_card fun a ha => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        simpa [S] using hb
      _ ≤ Q.length := List.toFinset_card_le _
      _ ≤ d := (List.mem_listsUpTo.mp hQ).1
    exact ⟨S, (mem_prgProbeSets_iff S).mpr hCard, sortedFilter_eq S _ (by simp [S])⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.sort.map Fin.val, List.mem_listsUpTo.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [List.length_map, Finset.length_sort] using (mem_prgProbeSets_iff S).mp hS
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr b.isLt
    · exact sortedFilter_eq S _ (fun a => by
        simpa only [List.contains_iff_mem] using mem_sort_map_val S a)

private theorem probeSeed_of_support {n : ℕ} (S : Finset (Fin n)) :
    probeSeed n (S.sort.map Fin.val) = List.ofFn (fun i : Fin n => decide (i ∈ S)) := by
  rw [probeSeed, ← ofFn_range]
  apply congrArg List.ofFn
  funext a
  exact Bool.eq_iff_iff.mpr (by
    simpa only [List.contains_iff_mem, decide_eq_true_eq] using mem_sort_map_val S a)

private theorem probeSeed_of_erased_support {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    probeSeed n ((S.sort.map Fin.val).filter fun b => !decide (b = a.val)) =
      List.ofFn (fun i : Fin n => decide (i ∈ S.erase a)) := by
  rw [probeSeed, ← ofFn_range]
  apply congrArg List.ofFn
  funext b
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filter, mem_sort_map_val, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_erase]
  exact and_comm.trans (and_congr_left fun _ => not_congr Fin.ext_iff.symm)

private theorem probeOutput_code {n out width : ℕ} (E : def_circuit (width + n) out)
    (I : def_bits width) (s : def_bits n) (j : Fin out) :
    probeOutput E.code (List.ofFn I) (List.ofFn s) j.val = localPRGEval E I s j := by
  rw [probeOutput, ← List.ofFn_fin_append, evalCircuitOutputs_code]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

private theorem detectedAddresses_code {n out width d : ℕ} (E : def_circuit (width + n) out)
    (I : def_bits width) (j : Fin out) :
    detectedAddresses n d E.code (List.ofFn I) j.val = (prgProbeAddresses E I d j).sort.map Fin.val := by
  apply sortedFilter_eq
  intro a
  have hTest (S : Finset (Fin n)) :
      ((S.sort.map Fin.val).contains a.val &&
        (probeOutput E.code (List.ofFn I) (probeSeed n (S.sort.map Fin.val)) j.val ^^
          probeOutput E.code (List.ofFn I)
            (probeSeed n ((S.sort.map Fin.val).filter fun b => !decide (b = a.val))) j.val)) = true ↔
      a ∈ S ∧ localPRGEval E I (fun b => decide (b ∈ S)) j ≠
        localPRGEval E I (fun b => decide (b ∈ S.erase a)) j := by
    rw [probeSeed_of_support, probeSeed_of_erased_support, probeOutput_code, probeOutput_code]
    have hXor (b c : Bool) : (b ^^ c) = true ↔ b ≠ c := by cases b <;> cases c <;> decide
    simp only [Bool.and_eq_true, List.contains_iff_mem, mem_sort_map_val, hXor]
  rw [List.any_eq_true]
  simp only [mem_probeSupports_iff, prgProbeAddresses, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨P, ⟨S, hS, rfl⟩, h⟩
    exact ⟨S, hS, (hTest S).mp h⟩
  · rintro ⟨S, hS, h⟩
    refine ⟨S.sort.map Fin.val, ⟨S, hS, rfl⟩, ?_⟩
    rw [hTest]
    exact h

private theorem tableSeed_eq {n d : ℕ} (addresses : List ℕ) (L : List (Fin n))
    (hTake : addresses.take d = L.map Fin.val) (entry : Fin (2 ^ d)) :
    tableSeed n d addresses entry.val = List.ofFn (prgTableSeed L entry) := by
  rw [tableSeed, ← ofFn_range]
  apply congrArg List.ofFn
  funext a
  have hAny (f : ℕ → Bool) :
      (List.range d).any f = (List.ofFn fun r : Fin d => f r.val).any id := by
    simp only [ofFn_range, List.any_map, Function.comp_def, id_eq]
  rw [prgTableSeed, hAny]
  congr 1
  apply congrArg List.ofFn
  funext r
  have hGet : addresses[r.val]? = Option.map Fin.val L[r.val]? := by
    rw [← List.getElem?_map, ← hTake, List.getElem?_take_of_lt r.isLt]
  rw [hGet, BitString.equivFin_symm_apply, Fin.val_rev]
  cases h : L[r.val]? with
  | none => simp
  | some b =>
    have hBit : decide (b.val = a.val) = (b == a) := Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
    simp only [Option.map_some, Option.some.injEq, Option.some_beq_some, hBit]

private theorem probeBlock_code {n out width d : ℕ} (hn : 0 < n)
    (E : def_circuit (width + n) out) (I : def_bits width) (j : Fin out) :
    probeBlock n d E.code (List.ofFn I) j.val =
      List.ofFn (bitsAppend (BitString.blocksEquiv.symm fun r : Fin d =>
        lfnEncodeAddress ((prgAddressList E d j I).getD r.val ⟨0, hn⟩))
        (fun entry : Fin (2 ^ d) => localPRGEval E I (prgTableSeed (prgAddressList E d j I) entry) j)) := by
  let L := prgAddressList E d j I
  let addresses := detectedAddresses n d E.code (List.ofFn I) j.val
  have hTake : addresses.take d = L.map Fin.val := by
    simp only [addresses, L, detectedAddresses_code, prgAddressList, List.map_take]
  have hGet (r : Fin d) : addresses.getD r.val 0 = (L.getD r.val ⟨0, hn⟩).val := by
    rw [← List.getD_map (l := L) (d := ⟨0, hn⟩) (n := r.val) Fin.val, ← hTake]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt r.isLt]
  unfold probeBlock
  rw [bitsAppend, List.ofFn_fin_append, BitString.ofFn_blocksEquiv_symm]
  refine congrArg₂ List.append ?_ ?_
  · rw [List.flatMap_def, ← ofFn_range]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext r
    change (BitString.lowBits (lfnAddressWidth n) (addresses.getD r.val 0)).reverse = _
    rw [hGet r, BitString.lowBits_eq_ofFn, Cslib.ForMathlib.List.reverse_ofFn]
    simp only [L, lfnEncodeAddress, BitString.equivFin_symm_apply]
  · rw [← ofFn_range]
    apply congrArg List.ofFn
    funext entry
    rw [tableSeed_eq addresses L hTake entry, probeOutput_code]

/-- The polynomial-time program computes exactly the probed description in the project codec. -/
theorem canonicalDescriptionUniform (d : ℕ) : CanonicalDescriptionUniform d := by
  refine ⟨probeWord d, computable_probeWord d, ?_⟩
  intro n out width hn E I
  have hCode : Compiler.projectCodeDecoder.decode (circuitWord E) = E.code :=
    Compiler.projectCodeDecoder.decode_enc E.code
  simp only [probeWord, hCode, prgProbedDescription, localDescEncode, List.flatMap_def, ← ofFn_range]
  change _ = List.ofFn (n := out * (d * lfnAddressWidth n + 2 ^ d)) (BitString.blocksEquiv.symm _)
  rw [BitString.ofFn_blocksEquiv_symm]
  exact congrArg List.flatten (congrArg List.ofFn (funext fun j => probeBlock_code (d := d) hn E I j))

/-- Read a row of the probed description in the structured-seed interface. -/
def probedRow {n out d : ℕ} (hn : 0 < n) (desc : LocalDesc n out d) (j : Fin out) : Row n :=
  ⟨d, localAddresses hn desc j, fun x => lfnTableEval (bitsRight (BitString.block desc j)) x⟩

private def probeTableOrder (d : ℕ) : List ℕ :=
  List.ofFn fun a : Fin (2 ^ d) => (lfnBinaryIndex ((BitString.equivFin d).symm a)).val

/-- Probe the requested row and print it with the structured-seed address and table codecs. -/
private def probeRowWord (n d : ℕ) (code : CircuitCode) (index : List Bool) (j : ℕ) : List Bool :=
  let addresses := detectedAddresses n d code index j
  encList encNat ((List.range d).map fun r => addresses.getD r 0) ++
    (probeTableOrder d).map fun entry => probeOutput code index (tableSeed n d addresses entry) j

private theorem computable_probeRowWord {α : Type} {enc : α ↪ List Bool}
    {n j : α → ℕ} {code : α → CircuitCode} {index : α → List Bool} (d : ℕ)
    (hN : ComputableInPolyTime n enc encUnary) (hJ : ComputableInPolyTime j enc encUnary)
    (hCode : ComputableInPolyTime code enc Boolean.encCode)
    (hIndex : ComputableInPolyTime index enc encBits) :
    ComputableInPolyTime (fun x => probeRowWord (n x) d (code x) (index x) (j x)) enc encBits := by
  unfold probeRowWord
  have addresses := computable_detectedAddresses d hN hJ hCode hIndex
  apply ComputableInPolyTime.bitsAppend
  · have h := id' (encIn := encProd enc encUnary)
    have hLookup : ComputableInPolyTime
        (fun p : α × ℕ => (detectedAddresses (n p.1) d (code p.1) (index p.1) (j p.1)).getD p.2 0)
        (encProd enc encUnary) encNat :=
      unary_to_binary.comp (listGetDWithInput (addresses.comp h.fst') h.snd' 0)
    have hList := mapWithInput
      (f := fun x r => (detectedAddresses (n x) d (code x) (index x) (j x)).getD r 0)
      (range.comp (const (encIn := enc) d)) hLookup
    exact hList.of_enc_eq (fun _ => rfl)
  · apply mapToBitsWithInput (const (encOut := encList encUnary) (probeTableOrder d))
    let h := id' (encIn := encProd enc encUnary)
    exact computable_probeOutput (hCode.comp h.fst') (hIndex.comp h.fst')
      (computable_tableSeed d (hN.comp h.fst') (addresses.comp h.fst') h.snd') (hJ.comp h.fst')

private theorem probeRowWord_code {n out width : ℕ} (d : ℕ) (hn : 0 < n)
    (E : def_circuit (width + n) out) (I : def_bits width) (j : Fin out) :
    probeRowWord n d E.code (List.ofFn I) j.val =
      (probedRow hn (prgProbedDescription (d := d) hn E I) j).machineWord := by
  let L := prgAddressList E d j I
  let addresses := detectedAddresses n d E.code (List.ofFn I) j.val
  have hTake : addresses.take d = L.map Fin.val := by
    simp only [addresses, L, detectedAddresses_code, prgAddressList, List.map_take]
  have hGet (r : Fin d) : addresses.getD r.val 0 = (L.getD r.val ⟨0, hn⟩).val := by
    rw [← List.getD_map (l := L) (d := ⟨0, hn⟩) (n := r.val) Fin.val, ← hTake]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt r.isLt]
  let fields : def_bits (d * lfnAddressWidth n) :=
    BitString.blocksEquiv.symm fun r => lfnEncodeAddress (L.getD r.val ⟨0, hn⟩)
  let table : def_bits (2 ^ d) := fun entry => localPRGEval E I (prgTableSeed L entry) j
  have hBlock : BitString.block (prgProbedDescription (d := d) hn E I) j =
      bitsAppend fields table :=
    congrFun (BitString.block_blocksEquiv_symm _) j
  have hFields : bitsLeft (bitsAppend fields table) = fields :=
    funext fun r => Fin.append_left fields table r
  have hTable : bitsRight (bitsAppend fields table) = table :=
    funext fun r => Fin.append_right fields table r
  unfold probeRowWord Row.machineWord probedRow
  refine congrArg₂ List.append (congrArg (encList encNat) ?_) ?_
  · rw [← ofFn_range]
    refine congrArg List.ofFn (funext fun r => (hGet r).trans ?_)
    change (L.getD r.val ⟨0, hn⟩).val =
      (lfnDecodeAddress hn
        (BitString.block (bitsLeft (BitString.block (prgProbedDescription (d := d) hn E I) j)) r)).val
    erw [hBlock, hFields]
    simp only [fields, BitString.block_blocksEquiv_symm, lfnDecodeAddress_encode]
  · rw [probeTableOrder, List.map_ofFn]
    apply congrArg List.ofFn
    funext (a : Fin (2 ^ d))
    let entry := lfnBinaryIndex ((BitString.equivFin d).symm a)
    change probeOutput E.code (List.ofFn I) (tableSeed n d addresses entry.val) j.val =
      bitsRight (BitString.block (prgProbedDescription (d := d) hn E I) j) entry
    rw [tableSeed_eq addresses L hTake entry, probeOutput_code]
    erw [hBlock, hTable]

/-- The canonical probing program can print a single row in the Wire interface. -/
theorem probedRowUniform (d : ℕ) :
    ∃ run : ℕ × CircuitCode × List Bool × ℕ → List Bool,
      ComputableInPolyTime run
        (encProd encUnary (encProd Boolean.encCode (encProd encBits encUnary))) encBits ∧
      ∀ {n out width : ℕ} (hn : 0 < n) (E : def_circuit (width + n) out) (I : def_bits width) (j : Fin out),
        run (n, E.code, List.ofFn I, j.val) =
          (probedRow hn (prgProbedDescription (d := d) hn E I) j).machineWord := by
  let h := id' (encIn := encProd encUnary (encProd Boolean.encCode (encProd encBits encUnary)))
  exact ⟨fun p => probeRowWord p.1 d p.2.1 p.2.2.1 p.2.2.2,
    computable_probeRowWord d h.fst' h.snd'.snd'.snd' h.snd'.fst' h.snd'.snd'.fst',
    fun hn E I j => probeRowWord_code d hn E I j⟩

end Obfuscation.SPRG

end
