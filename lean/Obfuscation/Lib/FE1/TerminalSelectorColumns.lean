module

public import Obfuscation.Lib.FE1.SelectorSuffixLevel
public import Obfuscation.Lib.FE1.TerminalShapeCircuits
import Obfuscation.Lib.FE1.OrderReshareLaw

/-!
Checks a suffix selector column with live ciphertext, fair mask words and
placement metadata. The bound is independent of the shape of its node.
Outside Lean: Lean's list lookup equations and `Fin.append`, and Mathlib's
finite cardinalities, `zero_smul` and `one_smul`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ ell u v : ℕ}

/-- The three ciphertext fields, tape blocks and branch controls of one output column. -/
structure TerminalSelectorColumnInput (F : def_pairing) (κ ell : ℕ) where
  omitted : SelectorEncodedTriple F κ
  masks : ReshareDrawWords ell
  fresh : def_bits ell
  takeFresh : Bool
  writePayload : Bool
  bit : SelectorPayloadBit F κ

def emptyTerminalSelectorColumn (F : def_pairing) (κ ell : ℕ) : TerminalSelectorColumnInput F κ ell :=
  ⟨(fun _ => false, fun _ _ => false), (fun _ => false, fun _ _ => false),
    fun _ => false, false, false, selectorFlagBit F κ⟩

/-- The exact data needed by an individual column of a fixed-tape selector. -/
def terminalSelectorNodeColumn (node : SelectionInstructions) (old : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) (tape : SelectorSuffixTape F κ ell node)
    (slot : SelectorPlacedSlot F κ node) : TerminalSelectorColumnInput F κ ell :=
  let (pair, guess, bit, entry) := slot
  ⟨node.encodedOmissions (u := u) old ct pair, tape.masks pair, tape.fresh slot,
    decide (guess ≠ tape.guesses pair), decide (entry = 0), bit⟩

/-- Read one column of the concatenated selector blocks, using their native serialization order. -/
def terminalSelectorColumnRead (old : F.Desc κ) (ct : def_bits (quadCiphertextLength F κ u v)) :
    (nodes : List SelectionInstructions) → SelectorSuffixTapes F κ ell nodes → ℕ → TerminalSelectorColumnInput F κ ell
  | [], _, _ => emptyTerminalSelectorColumn F κ ell
  | node :: nodes, tape, j =>
      if h : j < (node.outputOrder F κ).length then
        terminalSelectorNodeColumn (u := u) node old ct tape.1 ((node.outputOrder F κ)[j])
      else terminalSelectorColumnRead old ct nodes tape.2 (j - (node.outputOrder F κ).length)

/-- The chosen scalar is a bounded fresh draw, a written payload bit, or zero. -/
def terminalSelectorColumnValue (old next : F.Desc κ) (data : TerminalSelectorColumnInput F κ ell) :
    F.Carrier .two κ next :=
  if data.takeFresh then bracketElement F .two κ next (modPDraw data.fresh)
  else if data.writePayload then
    let masks : SelectorMasks F κ old := (modPDraw data.masks.1, fun i => modPDraw (data.masks.2 i))
    let payload := selectorWrittenUniformPayload data.omitted masks
    bracketElement F .two κ next (selectorBitValue (payload data.bit))
  else 0

private theorem terminalSelectorNodeColumn_eval (node : SelectionInstructions) (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) (tape : SelectorSuffixTape F κ ell node)
    (slot : SelectorPlacedSlot F κ node) :
    terminalSelectorColumnValue old next (terminalSelectorNodeColumn (u := u) node old ct tape slot) =
      selectorSuffixPowerOnTape (u := u) node old next ct tape slot := by
  obtain ⟨pair, guess, bit, entry⟩ := slot
  by_cases guessed : guess = tape.guesses pair <;> by_cases first : entry = 0 <;>
    simp [terminalSelectorColumnValue, terminalSelectorNodeColumn, selectorSuffixPowerOnTape,
      guessed, first, bracketElement]

/-- The metadata readout and bounded group evaluation give the exact suffix column. -/
theorem terminalSelectorColumnRead_eval (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) (nodes : List SelectionInstructions)
    (tapes : SelectorSuffixTapes F κ ell nodes) (j : ℕ) :
    terminalSelectorColumnValue old next (terminalSelectorColumnRead (u := u) old ct nodes tapes j) =
      (selectorSuffixLevelOnTapes (u := u) old next ct nodes tapes)[j]?.getD 0 := by
  induction nodes generalizing j with
  | nil => rfl
  | cons node nodes ih =>
    by_cases hj : j < (node.outputOrder F κ).length
    · simp only [terminalSelectorColumnRead, selectorSuffixLevelOnTapes,
        List.getElem?_append, selectorSuffixColumnsOnTape, List.length_map, hj, ite_true,
        List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      exact terminalSelectorNodeColumn_eval node old next ct tapes.1 _
    · simp only [terminalSelectorColumnRead, selectorSuffixLevelOnTapes, List.getElem?_append,
        selectorSuffixColumnsOnTape, List.length_map, hj, ite_false]
      exact ih tapes.2 (j - (node.outputOrder F κ).length)

section Circuit

variable {α : Type} {n : ℕ} {src : α → def_bits n}

/-- One field draw from a supplied tape block, including the modulus lookup. -/
def terminalSelectorDrawCost (F : def_pairing) (κ ell raw : ℕ) : ℕ :=
  raw + F.gateBound κ + (F.scalarLength κ + ell * (22 * (F.scalarLength κ + 1) + 3))

private theorem writeTerminalShare_computes {share : α → SelectorEncodedTriple F κ} {ct c₀ c₁ : ℕ}
    (ht : QuadComputes src (fun x => (share x).1) ct)
    (h₀ : QuadComputes src (fun x => (share x).2 0) c₀)
    (h₁ : QuadComputes src (fun x => (share x).2 1) c₁) :
    QuadComputes src (fun x => selectorWriteEncodedShare F κ (share x))
      (ct + c₀ + c₁ + selectorWriteShareCost F κ) := by
  have h := (selectorWriteEncodedElement_computes F .two ht).append
    ((selectorWriteEncodedElement_computes F .one h₀).append
      (selectorWriteEncodedElement_computes F .one h₁))
  have dims : SelectorPayWidth F κ = F.elementLength .two κ + 1 +
      (F.elementLength .one κ + 1 + (F.elementLength .one κ + 1)) := by
    simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
    omega
  refine ((h.select (Fin.cast dims)).eq_output (fun _ => rfl)).budget ?_
  dsimp only [selectorWriteShareCost]
  omega

private theorem joinTerminalPayload_computes {high low : α → SelectorWrittenTriple F κ} {a b : ℕ}
    (hHigh : QuadComputes src high a) (hLow : QuadComputes src low b) :
    QuadComputes src (fun x => selectorJoinPayload (high x) (low x)) (a + b) := by
  have hz : QuadComputes src (fun _ _ : _ => false : α → def_bits 1) 0 := QuadComputes.zero
  have h := hz.append (hHigh.append hLow)
  refine ((h.select (Fin.cast (by
    simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
      selectorPayWidth, Bilinear.payloadLength]
    omega))).eq_output (fun _ => rfl)).budget (Nat.zero_add _).le

def terminalSelectorPayloadCost (F : def_pairing) (κ ell base raw : ℕ) : ℕ :=
  3 * base + 6 * terminalSelectorDrawCost F κ ell raw + 18 * quadProcessorUnit F κ +
    2 * selectorWriteShareCost F κ

set_option maxHeartbeats 900000 in
private theorem liveTerminalPayload_computes (K : QuadProcessor F κ src)
    (data : α → TerminalSelectorColumnInput F κ ell) {base raw : ℕ}
    (ht : QuadComputes src (fun x => (data x).omitted.1) base)
    (hOne : ∀ i, QuadComputes src (fun x => (data x).omitted.2 i) base)
    (hMaskTop : QuadComputes src (fun x => (data x).masks.1) raw)
    (hMaskBottom : ∀ i, QuadComputes src (fun x => (data x).masks.2 i) raw) :
    QuadComputes src (fun x => selectorWrittenUniformPayload (data x).omitted
      (reshareMasks K (data x).masks x)) (terminalSelectorPayloadCost F κ ell base raw) := by
  let U := quadProcessorUnit F κ
  let draw := terminalSelectorDrawCost F κ ell raw
  let hi := fun x => bracketOmitted (reshareMasks K (data x).masks x)
  let lo := fun x => selectorMultiplyShares F κ (F.encodeDesc κ (K.desc x))
    (data x).omitted (selectorEncodeOmitted (hi x).neg)
  have hDraw2 : K.ScalarComputes (fun x => (reshareMasks K (data x).masks x).1) draw :=
    K.scalarWord hMaskTop
  have hDraw1 (i : Fin 2) : K.ScalarComputes (fun x => (reshareMasks K (data x).masks x).2 i) draw :=
    K.scalarWord (hMaskBottom i)
  have hHi2 : K.GroupComputes .two (fun x => (hi x).two) (draw + 2 * U) := K.bracket .two hDraw2
  have hHi1 (i : Fin 2) : K.GroupComputes .one (fun x => (hi x).one i) (draw + 2 * U) := K.bracket .one (hDraw1 i)
  have hLo2 : QuadComputes src (fun x => (lo x).1) (base + (draw + 2 * U + U) + U) := by
    simpa only [Nat.zero_add, U, quadProcessorUnit] using (K.readDesc.append (ht.append (K.groupNeg hHi2))).via_bounded
      (g := fun x => (lo x).1) (F.operations κ .two).add ((gateCount_le_circuitSize _).trans
        ((F.operations κ .two).addSize.trans (Nat.le_add_right _ _))) (fun _ => rfl)
  have hLo1 (i : Fin 2) : QuadComputes src (fun x => (lo x).2 i) (base + (draw + 2 * U + U) + U) := by
    simpa only [Nat.zero_add, U, quadProcessorUnit] using
      (K.readDesc.append ((hOne i).append (K.groupNeg (hHi1 i)))).via_bounded
        (g := fun x => (lo x).2 i) (F.operations κ .one).add ((gateCount_le_circuitSize _).trans
          ((F.operations κ .one).addSize.trans (Nat.le_add_right _ _))) (fun _ => rfl)
  have hHi := writeTerminalShare_computes (share := fun x => selectorEncodeOmitted (hi x)) hHi2 (hHi1 0) (hHi1 1)
  have hLo := writeTerminalShare_computes (share := lo) hLo2 (hLo1 0) (hLo1 1)
  have eq : ∀ x, selectorWriteEncodedShare F κ (selectorEncodeOmitted (hi x)) = selectorWriteShare (hi x) :=
    fun x => selectorWriteEncodedShare_encode (hi x)
  refine ((joinTerminalPayload_computes (hHi.eq_output eq) hLo).eq_output (fun _ => rfl)).budget ?_
  unfold terminalSelectorPayloadCost
  change _ ≤ 3 * base + 6 * draw + 18 * U + 2 * selectorWriteShareCost F κ
  omega

/-- All wires of a live suffix column, with a cost for each metadata guard and data block. -/
structure TerminalSelectorColumnComputes (src : α → def_bits n)
    (data : α → TerminalSelectorColumnInput F κ ell) (base raw guard : ℕ) : Prop where
  omittedTwo : QuadComputes src (fun x => (data x).omitted.1) base
  omittedOne : ∀ i, QuadComputes src (fun x => (data x).omitted.2 i) base
  maskTop : QuadComputes src (fun x => (data x).masks.1) raw
  maskBottom : ∀ i, QuadComputes src (fun x => (data x).masks.2 i) raw
  fresh : QuadComputes src (fun x => (data x).fresh) raw
  takeFresh : QuadComputes src (fun x (_ : Fin 1) => (data x).takeFresh) guard
  writePayload : QuadComputes src (fun x (_ : Fin 1) => (data x).writePayload) guard
  bit : ∀ b, QuadComputes src (fun x (_ : Fin 1) => decide ((data x).bit = b)) guard

def terminalSelectorColumnCost (F : def_pairing) (κ ell base raw guard : ℕ) : ℕ :=
  SelectorPayloadLength F κ * (guard + terminalSelectorPayloadCost F κ ell base raw + 4) +
    terminalSelectorDrawCost F κ ell raw + 2 * guard + 6 * quadProcessorUnit F κ +
    12 * F.elementLength .two κ

set_option maxHeartbeats 900000 in
/-- Simulate the column with live controls and words at a uniform Boolean gate cost. -/
theorem terminalSelectorColumn_computes (K L : QuadProcessor F κ src)
    (data : α → TerminalSelectorColumnInput F κ ell) {base raw guard : ℕ}
    (read : TerminalSelectorColumnComputes src data base raw guard) :
    L.GroupComputes .two (fun x => terminalSelectorColumnValue (K.desc x) (L.desc x) (data x))
      (terminalSelectorColumnCost F κ ell base raw guard) := by
  let p := fun x => selectorWrittenUniformPayload (data x).omitted (reshareMasks K (data x).masks x)
  have hp : QuadComputes src p (terminalSelectorPayloadCost F κ ell base raw) :=
    liveTerminalPayload_computes K data read.omittedTwo read.omittedOne read.maskTop read.maskBottom
  have hbit : QuadComputes src (fun x (_ : Fin 1) => p x (data x).bit)
      (SelectorPayloadLength F κ * (guard + terminalSelectorPayloadCost F κ ell base raw + 4)) := by
    simpa only [Fintype.card_fin, Nat.mul_one] using
      terminalShape_computes (fun x => (data x).bit) (fun b x (_ : Fin 1) => p x b) read.bit
        (fun b => hp.select (fun _ : Fin 1 => b))
  have hDraw : L.ScalarComputes (fun x => modPDraw (p := F.order κ (L.desc x)) (data x).fresh)
      (terminalSelectorDrawCost F κ ell raw) :=
    L.scalarWord read.fresh
  have hWrote := hbit.mux (L.groupGenerator .two) (L.groupZero .two)
  have hPlaced := read.writePayload.mux hWrote (L.groupZero .two)
  have h := read.takeFresh.mux (L.bracket .two hDraw) hPlaced
  refine (h.eq_output fun x => ?_).budget ?_
  · cases hFresh : (data x).takeFresh <;> cases hWrite : (data x).writePayload <;>
      cases hBit : p x (data x).bit <;> simp only [p, reshareMasks] at hBit <;>
      simp [terminalSelectorColumnValue, hFresh, hWrite, hBit, selectorBitValue, bracketElement]
  · unfold terminalSelectorColumnCost
    omega

end Circuit

end Obfuscation.FE1

end
