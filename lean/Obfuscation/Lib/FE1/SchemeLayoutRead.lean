module

public import Obfuscation.Defs.FE1.LayoutCodec
import Obfuscation.Lib.Routing.LayoutWrites
import Obfuscation.Lib.Routing.Shape
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Outside Lean: cslib's `encProd_apply`, `encList_cons`, `length_le_length_encList`,
`undelimit_delimit_append`, and `dropDelimited_delimit_append`; cslib-frontier's
`Decoder.decode_enc` and `Cslib.BitString.testBit_equivFin`; Lean and Mathlib's list lookup,
option traversal and finite index laws.
Checks that the native layout parser recovers gate records, routing cells and outputs in the written order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Routing Cslib.Encoding Turing.MultiTapeTM

private theorem readFrame_delimit (word rest : List Bool) :
    WordParser.readFrame (delimit word ++ rest) = some (word, rest) := by
  have delimiter : ∀ w : List Bool, (delimit w ++ rest)[2 * w.length]? = some false := by
    intro w
    induction w with
    | nil => rfl
    | cons bit w ih =>
      rw [delimit_cons, List.cons_append, List.cons_append, List.length_cons, Nat.mul_succ]
      exact ih
  simp only [WordParser.readFrame, undelimit_delimit_append, delimiter, ite_true,
    dropDelimited_delimit_append]

private theorem decodeCanonical_encode {α : Type} {enc : α ↪ List Bool}
    (decoder : Decoder enc) (value : α) :
    WordParser.decodeCanonical decoder (enc value) = some value := by
  simp [WordParser.decodeCanonical, Decoder.decode_enc, guard]

private theorem readFramedList_encList {α : Type} (enc : α ↪ List Bool)
    (parse : List Bool → Option α) (correct : ∀ a, parse (enc a) = some a) (items : List α) :
    WordParser.readFramedList parse (encList enc items) = some items := by
  have readItems (todo done : List α) (fuel : ℕ) (fits : todo.length ≤ fuel) :
      WordParser.readFramedList.readItems parse fuel (encList enc todo) done = some (done.reverse ++ todo) := by
    induction todo generalizing done fuel with
    | nil => cases fuel <;> simp [WordParser.readFramedList.readItems]
    | cons item todo ih =>
      cases fuel with
      | zero => simp at fits
      | succ fuel =>
        have step : todo.length ≤ fuel := Nat.le_of_succ_le_succ fits
        rw [encList_cons]
        cases hWord : delimit (enc item) ++ encList enc todo with
        | nil =>
          obtain absurd := congrArg List.length hWord
          simp [length_delimit] at absurd
        | cons bit rest =>
          have hRead := readFrame_delimit (enc item) (encList enc todo)
          rw [hWord] at hRead
          simp only [WordParser.readFramedList.readItems, hRead, bind, Option.bind_some, correct,
            ih _ _ step, List.reverse_cons, List.append_assoc, List.singleton_append]
  unfold WordParser.readFramedList
  simpa only [List.reverse_nil, List.nil_append] using readItems items [] _
    (length_le_length_encList enc items)

private theorem gate_eq_of_fields {q : ℕ} {v : Position q} {g g' : Gate v}
    (hArity : g.arity = g'.arity)
    (hInputs : ∀ i : Fin g.arity, g.inputs i = g'.inputs (Fin.cast hArity i))
    (hTable : ∀ a : def_bits g.arity, g.table a = g'.table fun i => a (Fin.cast hArity.symm i)) :
    g = g' := by
  cases g with
  | mk arity hArity₁ inputs inOrder table =>
    cases g' with
    | mk arity' hArity₂ inputs' inOrder' table' =>
      dsimp only at hArity
      subst arity'
      have hInputsEq : inputs = inputs' := funext hInputs
      have hTableEq : table = table' := funext hTable
      subst inputs'
      subst table'
      rfl

private theorem equivFin_val_cast {m n : ℕ} (h : m = n) (a : def_bits m) :
    (Cslib.BitString.equivFin m a).val =
      (Cslib.BitString.equivFin n (fun i => a (Fin.cast h.symm i))).val := by
  subst n
  rfl

private theorem readGateWord_encoded {q : ℕ} {v : Position q} (g : Gate v) :
    let args := List.ofFn fun i => (g.inputs i).val
    let rows := (List.range (2 ^ g.arity)).map fun r => g.table (fun i => r.testBit i.val)
    readGateWord v (encGateData (args, rows)) = some g := by
  let args := List.ofFn fun i => (g.inputs i).val
  let rows := (List.range (2 ^ g.arity)).map fun r => g.table (fun i => r.testBit i.val)
  change readGateWord v (encGateData (args, rows)) = some g
  have hLen : args.length = g.arity := List.length_ofFn
  have hFits : args.length ≤ 6 ∧ rows.length = 2 ^ args.length := by
    rw [hLen]
    exact ⟨g.arity_le, by simp [rows]⟩
  have hArgs : args.all (fun i => decide (i < (predecessors v).length)) = true ∧
      args.Pairwise (· < ·) := by
    constructor
    · rw [List.all_eq_true]
      intro j hj
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      exact decide_eq_true (g.inputs i).isLt
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa only [args, List.getElem_ofFn] using Fin.lt_def.mp (g.inOrder
        (⟨i, hLen ▸ hi⟩ : Fin g.arity) (⟨j, hLen ▸ hj⟩ : Fin g.arity) hij)
  have hRow (a : def_bits g.arity) : rows.getD (Cslib.BitString.equivFin _ a).val false = g.table a := by
    simp only [rows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      (Cslib.BitString.equivFin _ a).isLt, Option.map_some, Option.getD_some]
    exact congrArg g.table (funext fun i => Cslib.BitString.testBit_equivFin a i)
  unfold readGateWord
  rw [show encGateData (args, rows) = delimit (encList encNat args) ++ rows from rfl, readFrame_delimit]
  simp only [bind, Option.bind_some, readFramedList_encList encNat _ (decodeCanonical_encode Decoder.nat),
    dite_eq_left hFits, dite_eq_left hArgs, Option.pure_def]
  congr 1
  apply gate_eq_of_fields hLen
  · intro i
    apply Fin.ext
    simp only [args, List.get_eq_getElem, List.getElem_ofFn]
    rfl
  · intro a
    change rows.getD (Cslib.BitString.equivFin args.length a).val false = _
    rw [equivFin_val_cast hLen a]
    exact hRow _


private theorem readCellWord_word {q N : ℕ} {v : Position q} (cell : Cell N v) :
    readCellWord v cell.word = some cell := by
  cases cell with
  | zero => rfl
  | const bit => rfl
  | input i =>
    simp only [Cell.word, List.cons_append, List.nil_append, readCellWord,
      decodeCanonical_encode Decoder.nat, bind, Option.bind_some, dite_eq_left i.isLt, Option.pure_def]
  | gate g =>
    simp only [Cell.word, List.cons_append, List.nil_append, readCellWord, readGateWord_encoded]
    rfl

private theorem readLayoutPosition_number {q : ℕ} (v : Position q) :
    readLayoutPosition q v.number.val = some v := by
  simp only [readLayoutPosition, dite_eq_left v.number.isLt]
  have hp : finProdFinEquiv (v.track.number, v.site) = v.number := by
    apply Fin.ext
    simp only [Position.number, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  change some ⟨Track.ofNumber (finProdFinEquiv.symm v.number).1, (finProdFinEquiv.symm v.number).2⟩ = some v
  rw [← hp, Equiv.symm_apply_apply, Track.ofNumber_number]

private theorem mapM_readLayoutPosition {q : ℕ} (vs : List (Position q)) :
    (vs.map fun v => v.number.val).mapM (readLayoutPosition q) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.mapM_cons, readLayoutPosition_number, ih]

private theorem readLayoutCells {q N : ℕ} (cell : (v : Position q) → Cell N v)
    (vertices : List (Position q)) (input : CellArray q N) (size : input.size = D q * siteCount q) :
    ∃ result, ((vertices.zip (vertices.map fun v => (cell v).word)).foldlM (init := input)
        (fun cells item => do
          let data ← readCellWord (N := N) item.1 item.2
          pure (storeCell cells item.1 data))) = some result ∧
      ∀ v, readCell result v = if v ∈ vertices then cell v else readCell input v := by
  induction vertices generalizing input with
  | nil => exact ⟨input, rfl, fun _ => (ite_eq_right (by simp)).symm⟩
  | cons v rest ih =>
    obtain ⟨result, run, law⟩ := ih (storeCell input v (cell v)) ((storeCell_size ..).trans size)
    refine ⟨result, ?_, ?_⟩
    · simpa only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, readCellWord_word,
        bind, Option.bind_some, Option.pure_def] using run
    · intro w
      rw [law w]
      by_cases hRest : w ∈ rest
      · simp [hRest]
      · by_cases hHead : v = w
        · subst w
          simp only [hRest, ite_false, List.mem_cons, true_or, ite_true]
          exact read_storeCell size v (cell v)
        · simp only [hRest, ite_false, List.mem_cons, Ne.symm hHead, or_false]
          exact read_storeCell_other _ _ hHead

/-- Parsing any written routing layout restores every cell and ordered output. -/
theorem readLayoutWord_layoutWord {q N o : ℕ} (layout : Layout q N o) :
    readLayoutWord q N o (layoutWord layout) = some layout := by
  let vertices := positions q
  let cellWords := vertices.map fun v => (layout.cell v).word
  let outputs := List.ofFn layout.output
  let outputNumbers := List.ofFn fun i => (layout.output i).number.val
  have cellLen : cellWords.length = D q * siteCount q := by simp [cellWords, vertices, positions_length]
  have outputsLen : outputs.length = o := List.length_ofFn
  have outputRead : outputNumbers.mapM (readLayoutPosition q) = some outputs := by
    simpa only [outputNumbers, outputs, List.map_ofFn, Function.comp_def] using mapM_readLayoutPosition outputs
  obtain ⟨result, readCells, hCells⟩ := readLayoutCells layout.cell vertices
    (Array.replicate cellWords.length none) (by simpa only [Array.size_replicate] using cellLen)
  have outputGet (i : Fin o) : outputs.get (Fin.cast outputsLen.symm i) = layout.output i := by
    simp [outputs]
  unfold readLayoutWord
  rw [show layoutWord layout = delimit (encList Turing.MultiTapeTM.encBits cellWords) ++ encList encNat outputNumbers from rfl,
    readFrame_delimit]
  simp only [bind, Option.bind_some, readFramedList_encList Turing.MultiTapeTM.encBits some (fun _ => rfl),
    readFramedList_encList encNat _ (decodeCanonical_encode Decoder.nat), guard, cellLen, ite_true,
    Option.pure_def, outputRead, dite_eq_left outputsLen]
  simp only [cellLen, bind, Option.pure_def] at readCells
  rw [readCells]
  simp only [Option.bind_some, Option.some.injEq]
  cases layout with
  | mk cell output =>
    congr 1
    · funext v
      exact (hCells v).trans (ite_eq_left (show v ∈ vertices from mem_positions v))
    · funext i
      exact outputGet i

end Obfuscation.FE1

end
