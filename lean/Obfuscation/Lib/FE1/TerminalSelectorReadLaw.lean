module

public import Obfuscation.Lib.FE1.TerminalSelectorWords
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import Obfuscation.Lib.FE1.PublicWorkQuadFields
import Mathlib.Tactic.Ring

/-!
Checks that a raw suffix-selector job reads the actual omitted ciphertext
triple and the exact three tape regions used by the frozen selector law.
Outside Lean: cslib-frontier's `BitString.binaryValue_reverse_ofFn`,
`List.getD_ofFn`, and Mathlib's finite-index and natural arithmetic laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib PublicWorkNetwork

variable {F : def_pairing} {κ ell u v W : ℕ}

private theorem terminalTapeWord_slice {m w start offset : ℕ} (tape : List Bool) (fit : offset + w ≤ m) :
    tapeWord w offset (List.ofFn (tapeWord m start tape)) = tapeWord w (start + offset) tape := by
  funext i
  let k : Fin m := ⟨offset + i.val, by omega⟩
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  change ((List.ofFn (tapeWord m start tape))[k.val]?).getD false = _
  rw [← List.getD_eq_getElem?_getD, List.getD_ofFn]
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop, k, Nat.add_assoc]

private theorem terminalTapeWord_pad {m w offset : ℕ} (native : def_bits m) (fits : m ≤ W)
    (field : offset + w ≤ m) :
    tapeWord w offset (List.ofFn (terminalPadWord (m := W) native)) =
      tapeWord w offset (List.ofFn native) := by
  funext i
  let k : Fin m := ⟨offset + i.val, by omega⟩
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  change ((List.ofFn (terminalPadWord (m := W) native))[(Fin.castLE fits k).val]?).getD false =
    ((List.ofFn native)[k.val]?).getD false
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, List.getD_ofFn, List.getD_ofFn]
  simp only [terminalPadWord, Fin.val_castLE, dite_eq_left k.isLt]

private theorem terminalOmitted_read_two (ct : def_bits (quadCiphertextLength F κ u v)) (j : Fin v) :
    let one := F.elementLength .one κ
    let two := F.elementLength .two κ
    tapeWord two ((3 + u) * one + (2 * v + 2 * u) * one + j.val * two) (List.ofFn ct) =
      (quadEncodedOmittedAt ct j).1 := by
  intro one two
  funext i
  let k := Fin.natAdd (3 * one) (Fin.natAdd (u * one)
    (Fin.natAdd ((2 * v + 2 * u) * one) (finProdFinEquiv (j, i))))
  have addr : k.val = ((3 + u) * one + (2 * v + 2 * u) * one + j.val * two) + i.val := by
    simp only [k, Fin.val_natAdd, finProdFinEquiv_apply_val]
    ring
  change (tapeWord _ _ (List.ofFn ct)) i = ct k
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [← addr, ← List.getD_eq_getElem?_getD, List.getD_ofFn]

private theorem terminalOmitted_read_one (ct : def_bits (quadCiphertextLength F κ u v)) (j : Fin v) (s : Fin 2) :
    let one := F.elementLength .one κ
    tapeWord one ((3 + u) * one + (s.val * v + j.val) * one) (List.ofFn ct) =
      (quadEncodedOmittedAt ct j).2 s := by
  intro one
  funext i
  let k := Fin.natAdd (3 * one) (Fin.natAdd (u * one) (Fin.castAdd (v * F.elementLength .two κ)
    (finProdFinEquiv (quadStackIndexEquiv u v (.inl (s, j)), i))))
  have addr : k.val = ((3 + u) * one + (s.val * v + j.val) * one) + i.val := by
    simp only [k, Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val, quadStackIndexEquiv_left_val]
    ring
  change (tapeWord _ _ (List.ofFn ct)) i = ct k
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [← addr, ← List.getD_eq_getElem?_getD, List.getD_ofFn]

private theorem selectorRange_ofFn (n : ℕ) (f : ℕ → Bool) :
    (List.range n).map f = List.ofFn (fun (i : Fin n) => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro n hl hr
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

private theorem selectorSingleton_ofFn (b : Bool) : List.ofFn (fun _ : Fin 1 => b) = [b] := rfl

private theorem selectorZeroColumn_word (ct : def_bits (quadCiphertextLength F κ u v))
    (fair : List Bool) (old : F.Desc κ) :
    terminalReadSelectorWords (((u, v), (F.elementLength .one κ, F.elementLength .two κ), ell,
      SelectorPayloadLength F κ), [], List.ofFn (terminalPadWord (m := W) ct), fair,
      List.ofFn (F.encode .one κ old 0), List.ofFn (F.encode .two κ old 0)) =
      List.ofFn (terminalSelectorColumnWord (emptyTerminalSelectorColumn F κ ell)) := by
  simp only [terminalReadSelectorWords, List.length_nil, decide_true, ite_true, terminalSelectorColumnWord,
    emptyTerminalSelectorColumn, bitsAppend, List.ofFn_fin_append, List.ofFn_const, List.replicate_add,
    List.append_assoc, selectorFlagBit]
  rw [show List.replicate 2 false = List.replicate 1 false ++ List.replicate 1 false from rfl, List.append_assoc,
    selectorRange_ofFn]
  rfl

private theorem selectorOrdinal_lt (node : SelectionInstructions) (pair : node.Omission) :
    node.omissionOrdinal pair < node.triples := by
  have hi := (finProdFinEquiv pair).isLt
  simp only [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm, SelectionInstructions.omissionOrdinal] at hi ⊢
  exact hi

set_option maxHeartbeats 1200000 in
/-- The raw job reader agrees, field by field, with one native suffix column. -/
theorem terminalSelectorJob_read (side start : ℕ) (node : SelectionInstructions)
    (hCap : node.matchingCap ≤ side) (hCount : node.omissions.size = node.triples) (active : 0 < node.triples)
    (old : F.Desc κ) (ct : def_bits (quadCiphertextLength F κ u v))
    (ctFits : quadCiphertextLength F κ u v ≤ W) (fair : List Bool)
    (slot : SelectorPlacedSlot F κ node) :
    let j := (terminalPlacedOrdinal F κ node slot).val
    let params := (side, v, SelectorPayloadLength F κ, ell)
    let codec := terminalSelectorCodec F κ ell node
    let tape := codec.read (tapeWord codec.width start fair)
    terminalReadSelectorWords
      (((u, v), (F.elementLength .one κ, F.elementLength .two κ), ell, SelectorPayloadLength F κ),
        terminalSelectorJob (params, node.raw, start, j), List.ofFn (terminalPadWord (m := W) ct), fair,
        List.ofFn (F.encode .one κ old 0), List.ofFn (F.encode .two κ old 0)) =
      List.ofFn (terminalSelectorColumnWord (terminalSelectorNodeColumn (u := u) node old ct tape slot)) := by
  obtain ⟨pair, guess, bit, entry⟩ := slot
  intro j params codec tape
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let rawCt := List.ofFn (terminalPadWord (m := W) ct)
  let q := node.omissionOrdinal pair
  let pos := node.position pair.1 pair.2
  let g₀ := node.digitWidth * (q * 2)
  let g₁ := node.digitWidth * (q * 2 + 1)
  let maskOff (i : Fin 3) := terminalSelectorGuessWidth node + ((q * 3 + i.val) * ell)
  let freshOff := terminalSelectorGuessWidth node + (terminalSelectorMaskWidth node ell + j * ell)
  let tapeSlice := tapeWord codec.width start fair
  have hQ : q < node.triples := selectorOrdinal_lt node pair
  have hG₀ : g₀ + node.digitWidth ≤ codec.width := by
    change _ ≤ (terminalSelectorCodec F κ ell node).width
    rw [terminalSelectorCodec_width]
    calc
      _ = node.digitWidth * (q * 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ node.digitWidth * (node.triples * 2) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = terminalSelectorGuessWidth node := Nat.mul_comm _ _
      _ ≤ _ := Nat.le_add_right _ _
  have hG₁ : g₁ + node.digitWidth ≤ codec.width := by
    change _ ≤ (terminalSelectorCodec F κ ell node).width
    rw [terminalSelectorCodec_width]
    calc
      _ = node.digitWidth * (q * 2 + 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ node.digitWidth * (node.triples * 2) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = terminalSelectorGuessWidth node := Nat.mul_comm _ _
      _ ≤ _ := Nat.le_add_right _ _
  have hM (i : Fin 3) : maskOff i + ell ≤ codec.width := by
    have h := Nat.mul_le_mul_right ell (show q * 3 + i.val + 1 ≤ node.triples * 3 by have := i.isLt; omega)
    change _ ≤ (terminalSelectorCodec F κ ell node).width
    rw [terminalSelectorCodec_width]
    unfold maskOff terminalSelectorMaskWidth
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (h.trans (Nat.le_add_right _ _)) _
  have hFresh : freshOff + ell ≤ codec.width := by
    have h : j < node.outputCount F κ := by
      have hn := (terminalPlacedOrdinal F κ node (pair, guess, bit, entry)).isLt
      unfold SelectionInstructions.outputCount selectorKeyColumnCount
      convert hn using 1
      ring
    change _ ≤ (terminalSelectorCodec F κ ell node).width
    rw [terminalSelectorCodec_width]
    unfold freshOff
    rw [Nat.add_assoc, Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right ell (Nat.succ_le_of_lt h)) _) _
  have gHigh : (tape.guesses pair).1.val =
      BitString.binaryValue (terminalReadWord node.digitWidth (start + g₀) fair).reverse := by
    change ((codec.read tapeSlice).guesses pair).1.val = _
    rw [terminalSelectorCodec_guesses, terminalTapeWord_slice fair hG₀]
    exact (BitString.binaryValue_reverse_ofFn _).symm
  have gLow : (tape.guesses pair).2.val =
      BitString.binaryValue (terminalReadWord node.digitWidth (start + g₀ + node.digitWidth) fair).reverse := by
    change ((codec.read tapeSlice).guesses pair).2.val = _
    rw [terminalSelectorCodec_guesses, terminalTapeWord_slice fair hG₁]
    have offset : start + g₁ = start + g₀ + node.digitWidth := by
      simp only [g₁, g₀, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [offset]
    exact (BitString.binaryValue_reverse_ofFn _).symm
  have masks : tape.masks pair =
      (tapeWord ell (start + maskOff 0) fair, fun i => tapeWord ell (start + maskOff i.succ) fair) := by
    change (codec.read tapeSlice).masks pair = _
    rw [terminalSelectorCodec_masks]
    apply Prod.ext
    · exact terminalTapeWord_slice fair (hM 0)
    · funext i
      exact terminalTapeWord_slice fair (hM i.succ)
  have fresh : tape.fresh (pair, guess, bit, entry) = tapeWord ell (start + freshOff) fair := by
    change (codec.read tapeSlice).fresh (pair, guess, bit, entry) = _
    rw [terminalSelectorCodec_fresh]
    exact terminalTapeWord_slice fair hFresh
  have readTwo : (if min v pos < v then terminalReadWord two
      ((3 + u) * one + (2 * v + 2 * u) * one + min v pos * two) rawCt else
      List.ofFn (F.encode .two κ old 0)) = List.ofFn (node.encodedOmissions (u := u) old ct pair).1 := by
    by_cases h : pos < v
    · rw [Nat.min_eq_right h.le, ite_eq_left h]
      unfold terminalReadWord
      have fit : (3 + u) * one + (2 * v + 2 * u) * one + pos * two + two ≤ quadCiphertextLength F κ u v := by
        have hp := Nat.mul_le_mul_right two (Nat.succ_le_of_lt h)
        simp only [Nat.succ_mul] at hp
        unfold quadCiphertextLength one two at *
        rw [Nat.add_mul]
        omega
      rw [terminalTapeWord_pad ct ctFits fit, terminalOmitted_read_two ct ⟨pos, h⟩]
      exact congrArg List.ofFn (congrArg Prod.fst
        (dite_eq_left h : node.encodedOmissions (u := u) old ct pair = _)).symm
    · rw [Nat.min_eq_left (Nat.le_of_not_gt h), ite_eq_right (Nat.lt_irrefl v)]
      have h' : ¬ node.position pair.1 pair.2 < v := h
      simp only [SelectionInstructions.encodedOmissions, dite_eq_right h', selectorEncodeOmitted]
  have readOne (i : Fin 2) : (if min v pos < v then terminalReadWord one
      ((3 + u) * one + (i.val * v + min v pos) * one) rawCt else
      List.ofFn (F.encode .one κ old 0)) = List.ofFn ((node.encodedOmissions (u := u) old ct pair).2 i) := by
    by_cases h : pos < v
    · rw [Nat.min_eq_right h.le, ite_eq_left h]
      unfold terminalReadWord
      have fit : (3 + u) * one + (i.val * v + pos) * one + one ≤ quadCiphertextLength F κ u v := by
        have hm : i.val * v + pos + 1 ≤ 2 * v := by
          have hh := (Nat.mul_le_mul_right v (Nat.succ_le_of_lt i.isLt))
          rw [Nat.succ_mul] at hh
          omega
        have hMul := Nat.mul_le_mul_right one hm
        have hFields : (2 * v) * one ≤ (2 * v + 2 * u) * one :=
          Nat.mul_le_mul_right one (Nat.le_add_right _ _)
        simp only [Nat.add_mul, Nat.one_mul] at hMul
        unfold quadCiphertextLength one at *
        rw [Nat.add_mul (3 : ℕ) u, Nat.add_mul (i.val * v) pos]
        omega
      rw [terminalTapeWord_pad ct ctFits fit, terminalOmitted_read_one ct ⟨pos, h⟩ i]
      exact congrArg List.ofFn (congrArg (fun z : SelectorEncodedTriple F κ => z.2 i)
        (dite_eq_left h : node.encodedOmissions (u := u) old ct pair = _)).symm
    · rw [Nat.min_eq_left (Nat.le_of_not_gt h), ite_eq_right (Nat.lt_irrefl v)]
      have h' : ¬ node.position pair.1 pair.2 < v := h
      simp only [SelectionInstructions.encodedOmissions, dite_eq_right h', selectorEncodeOmitted, Function.comp_apply]
  rw [terminalSelectorJob_at side v start node hCap hCount active (pair, guess, bit, entry)]
  simp only [terminalReadSelectorWords, List.length_cons, List.length_nil, Nat.succ_ne_zero, decide_false,
    Bool.false_eq_true, ite_false, terminalReadSelectorNonemptyWords, List.getD_cons_zero, List.getD_cons_succ,
    decide_eq_true_eq, terminalSelectorColumnWord, terminalSelectorNodeColumn, bitsAppend, List.ofFn_fin_append]
  have readZero := readOne 0
  have readOne' := readOne 1
  simp only [Fin.val_zero, Fin.val_one] at readZero readOne'
  rw [readTwo, readZero, readOne']
  dsimp only [g₀, q] at gHigh gLow
  rw [← gHigh, ← gLow, masks, fresh]
  have eq : (decide ((tape.guesses pair).1.val = guess.1.val) &&
      decide ((tape.guesses pair).2.val = guess.2.val)) = decide (guess = tape.guesses pair) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff, Fin.ext_iff]
    exact and_congr eq_comm eq_comm
  have hEntry : decide (entry.val = 0) = decide (entry = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [eq, hEntry]
  simp only [decide_not]
  simp only [terminalReadWord, maskOff, Fin.val_zero, Fin.val_one, Fin.val_succ, selectorSingleton_ofFn]
  have shifts₀ : start + (terminalSelectorGuessWidth node + q * 3 * ell) =
      start + (terminalSelectorGuessWidth node + (q * 3 + 0) * ell) := by rw [Nat.add_zero]
  have shifts₁ : start + (terminalSelectorGuessWidth node + q * 3 * ell) + ell =
      start + (terminalSelectorGuessWidth node + (q * 3 + (0 + 1)) * ell) := by ring
  have shifts₂ : start + (terminalSelectorGuessWidth node + q * 3 * ell) + 2 * ell =
      start + (terminalSelectorGuessWidth node + (q * 3 + (1 + 1)) * ell) := by ring
  rw [← shifts₀, ← shifts₁, ← shifts₂, selectorRange_ofFn]
  simp only [Fin.ext_iff]
  rfl

/-- Read one selector column from the public raw nodes, with a suffix tape at the given offset. -/
def terminalReadSelectorLevelWords (side start j : ℕ) (nodes : List RawSelector)
    (u v one two ell payload : ℕ) (ct fair zero₁ zero₂ : List Bool) : List Bool :=
  let jobs := terminalSelectorLevelJobs (side, v, payload, ell) nodes start
  terminalReadSelectorWords (((u, v), (one, two), ell, payload), jobs.getD j [], ct, fair, zero₁, zero₂)

private theorem tapeWord_left {a b : ℕ} (start : ℕ) (fair : List Bool) :
    (fun i : Fin a => tapeWord (a + b) start fair (Fin.castAdd b i)) = tapeWord a start fair := rfl

private theorem tapeWord_right {a b : ℕ} (start : ℕ) (fair : List Bool) :
    (fun i : Fin b => tapeWord (a + b) start fair (Fin.natAdd a i)) = tapeWord b (start + a) fair := by
  funext i
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop, Fin.val_natAdd, Nat.add_assoc]

/-- The left node consumes its own prefix and the remainder starts immediately after it. -/
theorem terminalSelectorsCodec_read_cons (node : SelectionInstructions) (nodes : List SelectionInstructions)
    (start : ℕ) (fair : List Bool) :
    let codec := terminalSelectorsCodec F κ ell (node :: nodes)
    let head := terminalSelectorCodec F κ ell node
    let tail := terminalSelectorsCodec F κ ell nodes
    codec.read (tapeWord codec.width start fair) =
      (head.read (tapeWord head.width start fair), tail.read (tapeWord tail.width (start + head.width) fair)) := by
  intro codec head tail
  change (head.read (fun i => tapeWord (head.width + tail.width) start fair (Fin.castAdd tail.width i)),
    tail.read (fun i => tapeWord (head.width + tail.width) start fair (Fin.natAdd head.width i))) = _
  rw [tapeWord_left, tapeWord_right]

private theorem selectorOrder_at_eq (node : SelectionInstructions) (j : ℕ)
    (hj : j < (node.outputOrder F κ).length) :
    ∃ slot : SelectorPlacedSlot F κ node, (terminalPlacedOrdinal F κ node slot).val = j ∧
      (node.outputOrder F κ)[j] = slot := by
  have hNat : j < node.triples * (node.digitBase * node.digitBase * (SelectorPayloadLength F κ * 2)) := by
    rw [(node.order_lengths F κ).2.2] at hj
    convert hj using 1
    unfold SelectionInstructions.outputCount selectorKeyColumnCount
    ring
  let index : Fin _ := ⟨j, hNat⟩
  let slot := (terminalPlacedOrdinal F κ node).symm index
  have hRank : (terminalPlacedOrdinal F κ node slot).val = j := by
    simp only [slot, Equiv.apply_symm_apply, index]
  refine ⟨slot, hRank, Option.some.inj ?_⟩
  rw [← List.getElem?_eq_getElem hj, ← hRank, terminalPlacedOrdinal_val]
  exact node.outputOrder_at slot.1 slot.2.1 slot.2.2.1 slot.2.2.2

set_option maxHeartbeats 950000 in
/-- The level's raw word reader selects the native column in public serialization order. -/
theorem terminalReadSelectorLevelWords_eq (side : ℕ) (nodes : List SelectionInstructions)
    (good : ∀ node ∈ nodes, node.matchingCap ≤ side ∧ node.omissions.size = node.triples ∧ 0 < node.triples)
    (old : F.Desc κ) (ct : def_bits (quadCiphertextLength F κ u v))
    (ctFits : quadCiphertextLength F κ u v ≤ W) (fair : List Bool) (start j : ℕ) :
    let codec := terminalSelectorsCodec F κ ell nodes
    terminalReadSelectorLevelWords side start j (nodes.map SelectionInstructions.raw)
      u v (F.elementLength .one κ) (F.elementLength .two κ) ell (SelectorPayloadLength F κ)
      (List.ofFn (terminalPadWord (m := W) ct)) fair (List.ofFn (F.encode .one κ old 0))
      (List.ofFn (F.encode .two κ old 0)) =
      List.ofFn (terminalSelectorColumnWord
        (terminalSelectorColumnRead old ct nodes (codec.read (tapeWord codec.width start fair)) j)) := by
  induction nodes generalizing start j with
  | nil =>
      simpa only [terminalReadSelectorLevelWords, terminalSelectorLevelJobs, List.map_nil, List.length_nil,
        List.range_zero, List.flatMap_nil, List.getD_nil, terminalSelectorColumnRead] using
        (selectorZeroColumn_word (ell := ell) (W := W) ct fair old)
  | cons node nodes ih =>
      let p := (side, v, SelectorPayloadLength F κ, ell)
      obtain ⟨cap, count, active⟩ := good node List.mem_cons_self
      have hN := terminalSelectorRawOutputCount_eq (F := F) (κ := κ) (ell := ell) side v node cap count active
      have hW := terminalSelectorPackedWidth_eq (F := F) (κ := κ) (ell := ell) side v node cap count active
      have hRead := terminalSelectorsCodec_read_cons (F := F) (κ := κ) (ell := ell) node nodes start fair
      dsimp only at hRead ⊢
      simp only [terminalReadSelectorLevelWords, List.map_cons, terminalSelectorLevelJobs_cons, hN, hW,
        List.getD_eq_getElem?_getD, List.getElem?_append, List.length_map, List.length_range, hRead,
        terminalSelectorColumnRead]
      by_cases hj : j < (node.outputOrder F κ).length
      · obtain ⟨slot, hRank, hSlot⟩ := selectorOrder_at_eq (F := F) (κ := κ) node j hj
        simp only [hj, ite_true, dite_eq_left, List.getElem?_map, List.getElem?_range, Option.map_some,
          Option.getD_some, hSlot]
        rw [← hRank]
        exact terminalSelectorJob_read side start node cap count active old ct ctFits fair slot
      · simp only [hj, ite_false]
        exact ih (fun node hn => good node (List.mem_cons_of_mem _ hn)) _ _

end Obfuscation.FE1

end
