module

public import Obfuscation.Lib.FE1.PaddedDecryptCells
public import Obfuscation.Lib.Routing.NetworkTimeEdges
import Obfuscation.Lib.Routing.LayoutWrites
import Obfuscation.Lib.Routing.Shape
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `zipIdx`, `mapWithInput`, `allWithInput`,
`optionMapWithInput`, the Boolean composition laws and `List.flatMap_range_mul`.
Checks the exact shape-bounded layout reader used by padded decryption,
including the requested arity, routed dummy arity, and rejected layouts.
-/

public noncomputable section

namespace Obfuscation.FE1

open Routing Routing.NetworkTime Turing.MultiTapeTM ComputableInPolyTime

abbrev RawDecryptLayout := List LayoutCellData × List ℕ
abbrev RawDecryptLayoutEncoding := encProd (encList encLayoutCellData) (encList encNat)

abbrev LayoutDecryptShape := Dimensions × ℕ × ℕ
abbrev LayoutDecryptShapeEncoding := encProd encDimensions (encProd encUnary encUnary)

abbrev LayoutDecryptInput := LayoutDecryptShape × List Bool
abbrev LayoutDecryptInputEncoding := encProd LayoutDecryptShapeEncoding encBits

/-- The runtime form uses the original cell and output orders. -/
@[expose] def rawDecryptLayout {q N o : ℕ} (layout : Layout q N o) : RawDecryptLayout :=
  ((positions q).map fun v => (layout.cell v).asLayoutData,
    List.ofFn fun i => (layout.output i).number.val)

/-- The parser's explicit unary dimensions describe the same list as the typed layout. -/
theorem paddedDecrypt_positionNumbers (q : ℕ) :
    (positions q).map (fun v => v.number.val) = List.range (D q * siteCount q) := by
  have finValues (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
    (List.ofFn_eq_map).symm.trans (ofFn_val_eq_range n)
  have trackNumbers : (tracks q).map (fun t => t.number.val) = List.range (D q) := by
    have frame : List.range 4 = [0, 1, 2, 3] := rfl
    have tail : (List.finRange (bM q)).flatMap (fun r => [1 + 4 * r.val, 1 + 4 * r.val + 1,
          3 + 4 * r.val, 3 + 4 * r.val + 1]) = ((List.range (bM q * 4)).map (1 + ·)) := by
      rw [← List.flatMap_range_mul, ← finValues (bM q)]
      simp only [List.flatMap_map, List.map_flatMap, frame, List.map_cons, List.map_nil]
      congr 1
      funext r
      rw [show r.val * 4 = 4 * r.val from Nat.mul_comm ..]
      have a : 1 + 4 * r.val + 1 = 1 + (4 * r.val + 1) := by omega
      have b : 3 + 4 * r.val = 1 + (4 * r.val + 2) := by omega
      simp [a, b]
      omega
    unfold tracks
    rw [List.map_cons, List.map_flatMap]
    change 0 :: (List.finRange (bM q)).flatMap (fun r => [1 + 4 * r.val, 1 + 4 * r.val + 1,
      3 + 4 * r.val, 3 + 4 * r.val + 1]) = _
    rw [tail, show D q = 1 + bM q * 4 by simp [D, Nat.mul_comm], List.range_add]
    rfl
  unfold positions
  simp only [List.map_flatMap, List.map_map, Function.comp_def, Position.number]
  have ranges (t : Track q) : (List.finRange (siteCount q)).map (fun x => t.number.val * siteCount q + x.val) =
      (List.range (siteCount q)).map (fun x => t.number.val * siteCount q + x) := by
    rw [← finValues (siteCount q), List.map_map]
    rfl
  simp_rw [ranges]
  rw [← List.flatMap_range_mul, ← trackNumbers, List.flatMap_map]

private theorem collectCells_eq (cells : List (Option LayoutCellData)) :
    (if cells.all Option.isSome then some (cells.map (fun c => c.getD zeroCellData)) else none) =
      cells.mapM id := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => rfl
    | some c =>
      cases test : tail.all Option.isSome <;>
        simp only [List.all_cons, List.map_cons, Option.isSome_some, Bool.true_and, test,
          Bool.false_eq_true, ite_false, ite_true, Option.getD_some, List.mapM_cons, id_eq, bind,
          Option.bind_some, Option.pure_def] at ih ⊢
      · simp only [← ih, Option.bind_none]
      · simp only [← ih, Option.bind_some]

private def rawDecryptCellAt (p : (Dimensions × ℕ) × (List Bool × ℕ)) : Option LayoutCellData :=
  readRawDecryptCell p.1.2 (numberedPredecessors (p.1.1, p.2.2)).length p.2.1

private abbrev RawDecryptCellsInput := (Dimensions × ℕ) × List (List Bool)
private abbrev RawDecryptCellsInputEncoding := encProd (encProd encDimensions encUnary) (encList encBits)

private theorem rawDecryptCellAt_polyTime :
    ComputableInPolyTime rawDecryptCellAt
      (encProd (encProd encDimensions encUnary) (encProd encBits encUnary)) (encSilentOption encLayoutCellData) := by
  let h := id' (encIn := encProd (encProd encDimensions encUnary) (encProd encBits encUnary))
  let degree := (length_list encIncident).comp (numberedPredecessors_polyTime.comp (h.fst'.fst'.prod h.snd'.snd'))
  exact computable_readRawDecryptCell.comp ((h.fst'.snd'.prod degree).prod h.snd'.fst')

private def rawDecryptCells (p : RawDecryptCellsInput) : Option (List LayoutCellData) :=
  let cells := p.2.zipIdx.map (fun record => rawDecryptCellAt (p.1, record))
  if cells.all Option.isSome then some (cells.map (fun c => c.getD zeroCellData)) else none

private theorem rawDecryptCells_mapM (p : RawDecryptCellsInput) :
    rawDecryptCells p = p.2.zipIdx.mapM (fun record => rawDecryptCellAt (p.1, record)) := by
  unfold rawDecryptCells
  rw [collectCells_eq, List.mapM_map]
  rfl

private theorem rawDecryptCells_polyTime :
    ComputableInPolyTime rawDecryptCells RawDecryptCellsInputEncoding (encSilentOption (encList encLayoutCellData)) := by
  let h := id' (encIn := RawDecryptCellsInputEncoding)
  let indices := (zipIdx encBits).comp h.snd'
  let option := encSilentOption encLayoutCellData
  let readAt := rawDecryptCellAt_polyTime.comp
    ((fst RawDecryptCellsInputEncoding (encProd encBits encUnary)).fst'.prod
      (snd RawDecryptCellsInputEncoding (encProd encBits encUnary)))
  have read := mapWithInput (encB := option)
    (f := fun (p : RawDecryptCellsInput) record => rawDecryptCellAt (p.1, record)) indices readAt
  have all := allWithInput (test := fun _ x => x.isSome) read (optionIsSome (snd RawDecryptCellsInputEncoding option))
  have result := (optionSome _).comp
    ((map (f := fun c : Option LayoutCellData => c.getD zeroCellData)
        (optionGetDWithInput (value := id) (id' (encIn := option)) (const zeroCellData))).comp read)
  exact all.ite' result (const none)

private def rawLayoutSize (dims : Dimensions) : ℕ := (1 + 4 * dims.1) * dims.2

def rawReadLayoutParts (shape : LayoutDecryptShape) (cellWords : List (List Bool)) (out : List ℕ) :
    Option RawDecryptLayout :=
  if cellWords.length = rawLayoutSize shape.1 ∧ out.length = routedArity shape.2.2 ∧
      (out.all fun n => decide (n < rawLayoutSize shape.1)) = true then
    (rawDecryptCells ((shape.1, shape.2.1), cellWords)).map (fun cells => (cells, out))
  else none

private theorem rawLayoutSize_polyTime :
    ComputableInPolyTime rawLayoutSize encDimensions encUnary :=
  unary_mul' (unary_add' (const 1) (unary_mul' (const 4) (fst encUnary encUnary))) (snd encUnary encUnary)

private theorem routedArity_polyTime : ComputableInPolyTime routedArity encUnary encUnary := by
  exact ((decide_eq' id' (const 0)).ite' (const 1) id').of_enc_eq fun a => by cases a <;> rfl

private abbrev RawLayoutPartsInput := LayoutDecryptShape × List (List Bool) × List ℕ
private abbrev RawLayoutPartsInputEncoding := encProd LayoutDecryptShapeEncoding (encProd (encList encBits) (encList encNat))

private theorem rawReadLayoutParts_polyTime :
    ComputableInPolyTime (fun p : RawLayoutPartsInput => rawReadLayoutParts p.1 p.2.1 p.2.2)
      RawLayoutPartsInputEncoding (encSilentOption RawDecryptLayoutEncoding) := by
  let h := id' (encIn := RawLayoutPartsInputEncoding)
  let size := rawLayoutSize_polyTime.comp h.fst'.fst'
  let cells := h.snd'.fst'
  let outputs := h.snd'.snd'
  have count := decide_eq' ((length_list encBits).comp cells) size
  have qty := decide_eq' ((length_list encNat).comp outputs) (routedArity_polyTime.comp h.fst'.snd'.snd')
  have lt := binary_lt' (snd encUnary encNat) (unary_to_binary.comp (fst encUnary encNat))
  have bounds := allWith lt size outputs
  have parsed := rawDecryptCells_polyTime.comp ((h.fst'.fst'.prod h.fst'.snd'.fst').prod cells)
  let post := (snd RawLayoutPartsInputEncoding (encList encLayoutCellData)).prod
    (fst RawLayoutPartsInputEncoding (encList encLayoutCellData)).snd'.snd'
  have result := optionMapWithInput (f := fun (p : RawLayoutPartsInput) cells => (cells, p.2.2)) parsed post
  refine ((bool_and.comp ((bool_and.comp (count.prod qty)).prod bounds)).ite' result (const none)).of_enc_eq fun p => ?_
  simp only [rawReadLayoutParts, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The layout fields and their arity header are checked before decryption. -/
def readRawKeyLayout (p : LayoutDecryptInput) : Option RawDecryptLayout := do
  let (requested, word) ← WordParser.readNat p.2
  guard (requested = p.1.2.2)
  let (cells, outputs) ← WordParser.readFrame word
  let cells ← WordParser.readFramedList some cells
  let outputs ← WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) outputs
  rawReadLayoutParts p.1 cells outputs

theorem computable_readRawKeyLayout :
    ComputableInPolyTime readRawKeyLayout LayoutDecryptInputEncoding (encSilentOption RawDecryptLayoutEncoding) := by
  let e := LayoutDecryptInputEncoding
  let header := encProd encNat encBits
  let fields := encProd encBits encBits
  let First := LayoutDecryptInput × (ℕ × List Bool)
  let Second := First × (List Bool × List Bool)
  let first := encProd e header
  let second := encProd first fields
  let third := encProd second (encList encBits)
  let fourth := encProd third (encList encNat)
  let a := id' (encIn := first)
  let b := id' (encIn := second)
  let c := id' (encIn := third)
  let d := id' (encIn := fourth)
  have out := rawReadLayoutParts_polyTime.comp
    (d.fst'.fst'.fst'.fst'.fst'.prod (d.fst'.snd'.prod d.snd'))
  have readOut := WordParser.computable_bindOption
    (g := fun (p : ((LayoutDecryptInput × (ℕ × List Bool)) × (List Bool × List Bool)) × List (List Bool)) out =>
      rawReadLayoutParts p.1.1.1.1 p.2 out)
    ((WordParser.computable_readFramedListCanonical Decoder.nat).comp c.fst'.snd'.snd') out
  have readCells := WordParser.computable_bindOption
    (g := fun (p : Second) cellWords =>
      (WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) p.2.2).bind fun out =>
        rawReadLayoutParts p.1.1.1 cellWords out)
    (WordParser.computable_readFramedListBits.comp b.snd'.fst') readOut
  have readParts := WordParser.computable_bindOption
    (g := fun (p : First) (fields : List Bool × List Bool) =>
      (WordParser.readFramedList some fields.1).bind fun cellWords =>
        (WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) fields.2).bind fun out =>
          rawReadLayoutParts p.1.1 cellWords out)
    (WordParser.computable_readFrame.comp a.snd'.snd') readCells
  have headerOk := decide_eq' a.snd'.fst' (unary_to_binary.comp a.fst'.fst'.snd'.snd')
  have machine := WordParser.computable_bindOption
    (g := fun (p : LayoutDecryptInput) (header : ℕ × List Bool) =>
      if header.1 = p.1.2.2 then
        (WordParser.readFrame header.2).bind fun fields =>
          (WordParser.readFramedList some fields.1).bind fun cellWords =>
            (WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) fields.2).bind fun out =>
              rawReadLayoutParts p.1 cellWords out
      else none)
    (WordParser.computable_readNat.comp (snd LayoutDecryptShapeEncoding encBits))
    (ite_decide headerOk readParts (const none))
  refine machine.of_enc_eq fun p => congrArg _ ?_
  simp only [readRawKeyLayout, Function.comp_apply]
  cases headerRead : WordParser.readNat p.2 with
  | none => rfl
  | some value =>
    rcases value with ⟨requested, rest⟩
    simp only [bind, Option.bind_some]
    by_cases h : requested = p.1.2.2 <;> simp only [h, guard, ite_true, ite_false, Option.pure_def,
      Option.bind_some]
    rfl

private def nativeReadLayoutCells {q N : ℕ} (pairs : List (Position q × List Bool))
    (start : CellArray q N) : Option (CellArray q N) :=
  pairs.foldlM (fun cells (v, word) => do
    let cell ← readCellWord (N := N) v word
    pure (storeCell cells v cell)) start

private theorem nativeReadLayoutCells_preserves {q N : ℕ} (pairs : List (Position q × List Bool))
    (start result : CellArray q N) (v : Position q) (outside : v ∉ pairs.map Prod.fst)
    (success : nativeReadLayoutCells pairs start = some result) : readCell result v = readCell start v := by
  induction pairs generalizing start with
  | nil => cases success; rfl
  | cons head tail ih =>
    rcases head with ⟨u, word⟩
    simp only [List.map_cons, List.mem_cons, not_or] at outside
    simp only [nativeReadLayoutCells, List.foldlM_cons] at success
    cases decoded : readCellWord (N := N) u word with
    | none => simp [decoded, bind] at success
    | some c =>
      simp only [decoded, bind, Option.bind_some, Option.pure_def] at success
      exact (ih (storeCell start u c) outside.2 success).trans (read_storeCell_other _ _ (fun h => outside.1 h.symm))

private theorem nativeReadLayoutCells_raw {q N : ℕ} (pairs : List (Position q × List Bool))
    (start : CellArray q N) (size : start.size = D q * siteCount q)
    (nodup : (pairs.map Prod.fst).Nodup) :
    (nativeReadLayoutCells pairs start).map (fun cells => pairs.map fun p => (readCell cells p.1).asLayoutData) =
      pairs.mapM (fun p => (readCellWord (N := N) p.1 p.2).map Cell.asLayoutData) := by
  induction pairs generalizing start with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨v, word⟩
    simp only [List.map_cons, List.nodup_cons] at nodup
    cases decoded : readCellWord (N := N) v word with
    | none => simp [nativeReadLayoutCells, decoded, bind]
    | some c =>
      show (nativeReadLayoutCells ((v, word) :: tail) start).map _ = _
      have step : nativeReadLayoutCells ((v, word) :: tail) start =
          nativeReadLayoutCells tail (storeCell start v c) := by
        simp only [nativeReadLayoutCells, List.foldlM_cons, decoded, bind, Option.bind_some, Option.pure_def]
      rw [step]
      have hTail := ih (storeCell start v c) ((storeCell_size ..).trans size) nodup.2
      simp only [List.mapM_cons, decoded, Option.map_some, bind, Option.bind_some]
      rw [← hTail]
      cases run : nativeReadLayoutCells tail (storeCell start v c) with
      | none => rfl
      | some result =>
        have head : readCell result v = c :=
          (nativeReadLayoutCells_preserves tail _ _ v nodup.1 run).trans (read_storeCell size v c)
        simp only [Option.map_some, List.map_cons, head, Option.bind_some, Option.pure_def]

private theorem zippedLayoutWords {q : ℕ} (words : List (List Bool))
    (length : words.length = D q * siteCount q) :
    (((positions q).zip words).map fun p => (p.2, p.1.number.val)) = words.zipIdx := by
  have positionsLen : (positions q).length = words.length := (positions_length q).trans length.symm
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zip, List.length_zipIdx, positionsLen, min_self]
  · intro i hi hWords
    have iLt : i < (positions q).length := by simpa only [positionsLen, List.length_zipIdx] using hWords
    have value := congrArg (fun ns : List ℕ => ns[i]?) (paddedDecrypt_positionNumbers q)
    have hRange : i < (List.range (D q * siteCount q)).length := by
      simpa only [List.length_range, ← positions_length q] using iLt
    have hMap : i < ((positions q).map (fun v => v.number.val)).length := by simpa only [List.length_map] using iLt
    simp only [List.getElem?_eq_getElem hMap, List.getElem?_eq_getElem hRange, List.getElem_map,
      List.getElem_range, Option.some.injEq] at value
    simp only [List.getElem_map, List.getElem_zip, List.getElem_zipIdx, Nat.zero_add, value]

private theorem rawDecryptCells_eq {q N : ℕ} (words : List (List Bool))
    (length : words.length = D q * siteCount q) :
    rawDecryptCells (((bM q, siteCount q), N), words) =
      (nativeReadLayoutCells ((positions q).zip words) (Array.replicate words.length none)).map
        (fun cells => (positions q).map fun v => (readCell (N := N) cells v).asLayoutData) := by
  let pairs := (positions q).zip words
  have hPositions : pairs.map Prod.fst = positions q := by
    exact List.map_fst_zip ((positions_length q).trans length.symm).le
  have nodup : (pairs.map Prod.fst).Nodup := hPositions.symm ▸ positions_nodup q
  have readback := nativeReadLayoutCells_raw pairs (Array.replicate words.length (none : Option (AssignedCell q N)))
    (by simpa only [Array.size_replicate] using length) nodup
  have cells : ∀ arr : CellArray q N,
      pairs.map (fun p => (readCell arr p.1).asLayoutData) = (positions q).map (fun p => (readCell arr p).asLayoutData) := by
    intro arr
    rw [← hPositions, List.map_map]
    rfl
  simp only [cells] at readback
  rw [rawDecryptCells_mapM, ← zippedLayoutWords words length, List.mapM_map, readback]
  have readAt (p : Position q × List Bool) : rawDecryptCellAt (((bM q, siteCount q), N), p.2, p.1.number.val) =
      (readCellWord (N := N) p.1 p.2).map Cell.asLayoutData := by
    unfold rawDecryptCellAt
    dsimp only
    rw [numberedPredecessors_eq, List.length_map]
    exact readRawDecryptCell_eq _ _
  simp only [Function.comp_def, readAt, pairs]

private theorem readLayoutPosition_fit {q n : ℕ} (h : n < D q * siteCount q) :
    ∃ v : Position q, readLayoutPosition q n = some v ∧ v.number.val = n := by
  let a : Fin (D q * siteCount q) := ⟨n, h⟩
  let v : Position q := ⟨Track.ofNumber a.divNat, a.modNat⟩
  refine ⟨v, by simp only [readLayoutPosition, dite_eq_left h, v, a], ?_⟩
  simp only [v, Position.number, Track.number_ofNumber, a]
  change n / siteCount q * siteCount q + n % siteCount q = n
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem readLayoutPositions_out (q : ℕ) (numbers : List ℕ) :
    (numbers.mapM (readLayoutPosition q)).map (fun ps => ps.map (fun v => v.number.val)) =
      if numbers.all (fun n => decide (n < D q * siteCount q)) then some numbers else none := by
  induction numbers with
  | nil => rfl
  | cons n tail ih =>
    by_cases h : n < D q * siteCount q
    · obtain ⟨v, hd, hv⟩ := readLayoutPosition_fit h
      simp only [List.mapM_cons, hd, bind, Option.bind_some, List.all_cons, h, decide_true, Bool.true_and]
      cases run : tail.mapM (readLayoutPosition q) with
      | none =>
        simp only [run, Option.map_none] at ih
        by_cases htail : (tail.all fun n => decide (n < D q * siteCount q)) = true <;> simp_all
      | some result =>
        simp only [run, Option.map_some] at ih
        by_cases htail : (tail.all fun n => decide (n < D q * siteCount q)) = true
        · simp only [htail, ite_true] at ih ⊢
          simp only [Option.some.injEq] at ih
          simp only [Option.bind_some, Option.pure_def, Option.map_some, List.map_cons, hv, ih]
        · simp only [htail] at ih
          cases ih
    · have first : readLayoutPosition q n = none := by simp only [readLayoutPosition, dite_eq_right h]
      simp only [List.mapM_cons, first, bind, Option.bind_none, Option.map_none, List.all_cons, h,
        decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

private theorem rawReadLayoutParts_eq {q N o : ℕ} (cells : List (List Bool)) (numbers : List ℕ) :
    rawReadLayoutParts ((bM q, siteCount q), N, o) cells numbers =
      ((do
        guard (cells.length = D q * siteCount q)
        let outputs ← numbers.mapM (readLayoutPosition q)
        if h : outputs.length = routedArity o then
          let cells ← nativeReadLayoutCells ((positions q).zip cells) (Array.replicate cells.length none)
          pure (⟨readCell (N := N) cells, fun j => outputs.get (Fin.cast h.symm j)⟩ : Layout q N (routedArity o))
        else none) : Option (Layout q N (routedArity o))).map rawDecryptLayout := by
  unfold rawReadLayoutParts
  simp only [show rawLayoutSize (bM q, siteCount q) = D q * siteCount q from rfl]
  by_cases hCells : cells.length = D q * siteCount q
  · simp only [hCells, true_and, guard, ite_true, Option.pure_def, bind, Option.bind_some]
    have hOut := readLayoutPositions_out q numbers
    cases readOut : numbers.mapM (readLayoutPosition q) with
    | none =>
      have bad : (numbers.all fun n => decide (n < D q * siteCount q)) = false := by
        simp only [readOut, Option.map_none] at hOut
        by_contra! good
        simp only [good, ite_true] at hOut
        cases hOut
      simp only [bad, Bool.false_eq_true, and_false, ite_false, Option.bind_none, Option.map_none]
    | some outputs =>
      have good : (numbers.all fun n => decide (n < D q * siteCount q)) = true := by
        simp only [readOut, Option.map_some] at hOut
        by_contra! bad
        simp only [bad, Bool.false_eq_true, ite_false] at hOut
        cases hOut
      simp only [readOut, Option.map_some, good, ite_true, Option.some.injEq] at hOut
      have lengths : outputs.length = numbers.length := by
        have l := congrArg List.length hOut
        simpa only [List.length_map] using l
      simp only [good, and_true, Option.bind_some, lengths]
      by_cases hNumber : numbers.length = routedArity o
      · rw [ite_eq_left hNumber, dite_eq_left hNumber, rawDecryptCells_eq cells hCells]
        rw [hCells]
        cases run : nativeReadLayoutCells ((positions q).zip cells)
          (Array.replicate (D q * siteCount q) (none : Option (AssignedCell q N))) with
        | none => rfl
        | some a =>
          simp only [Option.map_some, Option.bind_some, rawDecryptLayout, Option.some.injEq, Prod.mk.injEq,
            true_and]
          refine hOut.symm.trans ?_
          apply List.ext_getElem
          · simp only [List.length_ofFn, List.length_map, lengths, hNumber]
          · intro i hFn hMap
            simp only [List.getElem_ofFn, List.getElem_map]
            rfl
      · simp only [ite_eq_right hNumber, dite_eq_right hNumber, Option.map_none]
  · simp [hCells, guard, bind]

/-- The runtime layout parser agrees on all words with the frozen native reader. -/
theorem readRawKeyLayout_eq (q N o : ℕ) (word : List Bool) :
    readRawKeyLayout (((bM q, siteCount q), N, o), word) =
      (readKeyLayoutWord q N o word).map rawDecryptLayout := by
  unfold readRawKeyLayout readKeyLayoutWord readLayoutWord
  cases header : WordParser.readNat word with
  | none => rfl
  | some pair =>
    rcases pair with ⟨arity, word⟩
    by_cases same : arity = o
    · simp only [bind, Option.bind_some, same, guard, ite_true, Option.pure_def]
      cases frames : WordParser.readFrame word with
      | none => rfl
      | some pair =>
        rcases pair with ⟨cellField, outputField⟩
        simp only [Option.bind_some]
        cases cellRead : WordParser.readFramedList some cellField with
        | none => rfl
        | some cells =>
          simp only [Option.bind_some]
          cases outRead : WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) outputField with
          | none => rfl
          | some numbers =>
            simp only [Option.bind_some]
            exact rawReadLayoutParts_eq cells numbers
    · simp only [bind, Option.bind_some, same, guard, ite_false]
      rfl

end Obfuscation.FE1

end
