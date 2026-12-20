module

public import Obfuscation.Lib.FE1.TerminalTapeCodec
public import Obfuscation.Lib.FE1.TerminalSelectorColumns
public import Obfuscation.Lib.FE1.DecryptColumnOrder
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Tactic.Ring

/-!
Checks the numeric placement, mask and fresh draw addresses in the
serialized selector tape, in the native order of the output columns.
Outside Lean: cslib-frontier's `BitString.blocksEquiv` and
`List.getD_ofFn`, and Mathlib's `finProdFinEquiv_apply_val` and `ring`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib

variable {F : def_pairing} {κ ell : ℕ} (node : SelectionInstructions)

abbrev terminalSelectorGuessWidth := node.triples * 2 * node.digitWidth
abbrev terminalSelectorMaskWidth (ell : ℕ) := node.triples * 3 * ell

private theorem terminalProductOrdinal_apply_val {A B : Type} {a b : ℕ}
    (e : A ≃ Fin a) (f : B ≃ Fin b) (p : A × B) :
    (terminalProductOrdinal e f p).val = (e p.1).val * b + (f p.2).val := by
  change (finProdFinEquiv (e p.1, f p.2)).val = _
  rw [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]

/-- The flat native output ordinal is also the fresh draw ordinal in the terminal tape. -/
theorem terminalPlacedOrdinal_val (slot : SelectorPlacedSlot F κ node) :
    (terminalPlacedOrdinal F κ node slot).val =
      node.outputColumn slot.1 slot.2.1 slot.2.2.1 slot.2.2.2 - node.columnStart := by
  obtain ⟨pair, guess, bit, entry⟩ := slot
  let e₁ : node.Omission ≃ Fin node.triples := finProdFinEquiv
  let e₂ : SelectorGuess node.matchingCap ≃ Fin (node.digitBase * node.digitBase) := finProdFinEquiv
  let e₃ : SelectorPayloadBit F κ × Fin 2 ≃ Fin (SelectorPayloadLength F κ * 2) := finProdFinEquiv
  change (terminalProductOrdinal e₁ (terminalProductOrdinal e₂ e₃) (pair, (guess, bit, entry))).val = _
  rw [terminalProductOrdinal_apply_val, terminalProductOrdinal_apply_val]
  change (finProdFinEquiv pair).val * _ + ((finProdFinEquiv guess).val * _ + (finProdFinEquiv (bit, entry)).val) = _
  simp only [finProdFinEquiv_apply_val, SelectionInstructions.outputColumn]
  rw [show node.columnStart + _ + entry.val = node.columnStart + (_ + entry.val) from
    Nat.add_assoc _ _ _]
  rw [Nat.add_sub_cancel_left]
  ring

theorem terminalSelectorCodec_width :
    (terminalSelectorCodec F κ ell node).width =
      terminalSelectorGuessWidth node + (terminalSelectorMaskWidth node ell + node.outputCount F κ * ell) := by
  change terminalSelectorGuessWidth node + (terminalSelectorMaskWidth node ell +
    node.triples * (node.digitBase * node.digitBase * (SelectorPayloadLength F κ * 2)) * ell) = _
  unfold SelectionInstructions.outputCount selectorKeyColumnCount
  ring

private theorem tapeWord_ofFn_val {m} (bits : def_bits m) {l start : ℕ} (j : Fin l)
    (k : Fin m) (h : k.val = start + j.val) :
    tapeWord l start (List.ofFn bits) j = bits k := by
  simp only [tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [← h, ← List.getD_eq_getElem?_getD, List.getD_ofFn]

set_option maxHeartbeats 700000 in
/-- Read the two little-endian guessed digits at the placement offsets of this omission. -/
theorem terminalSelectorCodec_guesses (bits : def_bits (terminalSelectorCodec F κ ell node).width)
    (pair : node.Omission) :
    ((terminalSelectorCodec F κ ell node).read bits).guesses pair =
      (BitString.equivFin _ (tapeWord node.digitWidth (node.digitWidth * (node.omissionOrdinal pair * 2)) (List.ofFn bits)),
       BitString.equivFin _ (tapeWord node.digitWidth (node.digitWidth * (node.omissionOrdinal pair * 2 + 1)) (List.ofFn bits))) := by
  let tail := terminalSelectorMaskWidth node ell +
    node.triples * (node.digitBase * node.digitBase * (SelectorPayloadLength F κ * 2)) * ell
  let leading (j : Fin (terminalSelectorGuessWidth node)) := bits (Fin.castAdd tail j)
  change terminalGuessEquiv node leading pair = _
  have read (side : Fin 2) (j : Fin node.digitWidth) :
      leading (finProdFinEquiv ((terminalProductOrdinal finProdFinEquiv
        (Equiv.refl (Fin 2))) (pair, side), j)) =
      tapeWord node.digitWidth (node.digitWidth * (node.omissionOrdinal pair * 2 + side.val)) (List.ofFn bits) j := by
    symm
    apply tapeWord_ofFn_val
    change (finProdFinEquiv ((terminalProductOrdinal finProdFinEquiv
      (Equiv.refl (Fin 2))) (pair, side), j)).val = _
    simp only [terminalProductOrdinal, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, Equiv.refl_apply, finProdFinEquiv_apply_val, SelectionInstructions.omissionOrdinal]
    ring
  apply Prod.ext
  · apply congrArg (BitString.equivFin _)
    funext j
    change leading (finProdFinEquiv ((terminalProductOrdinal finProdFinEquiv (Equiv.refl (Fin 2))) (pair, 0), j)) = _
    simpa only [Fin.val_zero, Nat.add_zero] using read 0 j
  · apply congrArg (BitString.equivFin _)
    funext j
    change leading (finProdFinEquiv ((terminalProductOrdinal finProdFinEquiv (Equiv.refl (Fin 2))) (pair, 1), j)) = _
    exact read 1 j

set_option maxHeartbeats 700000 in
theorem terminalSelectorCodec_fresh (bits : def_bits (terminalSelectorCodec F κ ell node).width)
    (slot : SelectorPlacedSlot F κ node) :
    ((terminalSelectorCodec F κ ell node).read bits).fresh slot =
      tapeWord ell (terminalSelectorGuessWidth node +
        (terminalSelectorMaskWidth node ell + (terminalPlacedOrdinal F κ node slot).val * ell)) (List.ofFn bits) := by
  funext j
  symm
  let k := Fin.natAdd (terminalSelectorGuessWidth node)
    (Fin.natAdd (terminalSelectorMaskWidth node ell) (finProdFinEquiv (terminalPlacedOrdinal F κ node slot, j)))
  have eq : ((terminalSelectorCodec F κ ell node).read bits).fresh slot j = bits k := by
    rfl
  rw [eq]
  apply tapeWord_ofFn_val
  simp only [k, Fin.val_natAdd, finProdFinEquiv_apply_val]
  ring

/-- Raw mask slot order within a node is one block of three words per omission. -/
theorem terminalSelectorCodec_masks (bits : def_bits (terminalSelectorCodec F κ ell node).width)
    (pair : node.Omission) :
    let start := fun i : Fin 3 => terminalSelectorGuessWidth node + ((node.omissionOrdinal pair * 3 + i.val) * ell)
    ((terminalSelectorCodec F κ ell node).read bits).masks pair =
      (tapeWord ell (start 0) (List.ofFn bits), fun i => tapeWord ell (start i.succ) (List.ofFn bits)) := by
  intro start
  let slot (i : Fin 3) := (terminalProductOrdinal finProdFinEquiv (Equiv.refl (Fin 3))) (pair, i)
  let tail := node.triples * (node.digitBase * node.digitBase * (SelectorPayloadLength F κ * 2)) * ell
  have read (i : Fin 3) (j : Fin ell) :
      bits (Fin.natAdd (terminalSelectorGuessWidth node) (Fin.castAdd tail (finProdFinEquiv (slot i, j)))) =
        tapeWord ell (start i) (List.ofFn bits) j := by
    symm
    apply tapeWord_ofFn_val
    change terminalSelectorGuessWidth node + (finProdFinEquiv (slot i, j)).val = _
    simp only [slot, start, terminalProductOrdinal, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd, Equiv.refl_apply, finProdFinEquiv_apply_val, SelectionInstructions.omissionOrdinal]
    ring
  apply Prod.ext
  · funext j
    exact read 0 j
  · funext i j
    exact read i.succ j

end Obfuscation.FE1

end
