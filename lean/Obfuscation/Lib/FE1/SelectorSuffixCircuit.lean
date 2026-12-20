module

public import Obfuscation.Lib.FE1.SelectorReshareCircuit

/-!
Checks the selector-from-omissions circuit at a suffix level. For every
fixed tape, it emits the source-two power at each public column, using live
preceding ciphertext words and live public descriptions.
Outside Lean: Mathlib's `zero_smul` and `one_smul`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {α : Type} {n κ u v : ℕ} {F : def_pairing} {src : α → def_bits n}

/-- The exact placement sampler's output coordinates. -/
abbrev SelectorPlacedSlot (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :=
  node.Omission × SelectorGuess node.matchingCap × SelectorPayloadBit F κ × Fin 2

/-- Independent placements and bounded old- and new-field draw words. -/
structure SelectorSuffixTape (F : def_pairing) (κ ellP : ℕ) (node : SelectionInstructions) where
  masks : node.Omission → ReshareDrawWords ellP
  guesses : node.Omission → SelectorGuess node.matchingCap
  fresh : SelectorPlacedSlot F κ node → def_bits ellP

/-- The deterministic array at the final selector endpoint, with its random tape fixed. -/
def selectorSuffixPowerOnTape (node : SelectionInstructions) {ellP : ℕ}
    (old next : F.Desc κ) (ct : def_bits (quadCiphertextLength F κ u v))
    (tape : SelectorSuffixTape F κ ellP node) (slot : SelectorPlacedSlot F κ node) : F.Carrier .two κ next :=
  let (pair, guess, bit, entry) := slot
  let m : SelectorMasks F κ old := (modPDraw (tape.masks pair).1, fun i => modPDraw ((tape.masks pair).2 i))
  let payload := selectorWrittenUniformPayload (node.encodedOmissions (u := u) old ct pair) m
  bracketElement F .two κ next
    (if guess = tape.guesses pair then if entry = 0 then selectorBitValue (payload bit) else 0
     else modPDraw (tape.fresh slot))

/-- The fixed-tape power columns in the exact serialization order. -/
def selectorSuffixColumnsOnTape (node : SelectionInstructions) {ellP : ℕ}
    (old next : F.Desc κ) (ct : def_bits (quadCiphertextLength F κ u v))
    (tape : SelectorSuffixTape F κ ellP node) : List (F.Carrier .two κ next) :=
  (node.outputOrder F κ).map (selectorSuffixPowerOnTape (u := u) node old next ct tape)

/-- A common cost covers the written-payload and the random-column branches. -/
def selectorSuffixPowerCost (F : def_pairing) (κ ellP ctCost : ℕ) : ℕ :=
  selectorReshareGateCost F κ ellP (ctCost + quadProcessorUnit F κ) +
    reshareDrawCost F κ ellP + 4 * quadProcessorUnit F κ + 4 * F.elementLength .two κ

set_option maxHeartbeats 800000 in
/-- Serialize one column of the suffix selector, after fixing its fair coin tape. -/
theorem selectorSuffixPower_computes (K L : QuadProcessor F κ src)
    (node : SelectionInstructions) {ellP cost : ℕ} (tape : SelectorSuffixTape F κ ellP node)
    {ct : α → def_bits (quadCiphertextLength F κ u v)} (hct : QuadComputes src ct cost)
    (slot : SelectorPlacedSlot F κ node) :
    L.GroupComputes .two (fun x => selectorSuffixPowerOnTape (u := u) node (K.desc x) (L.desc x) (ct x) tape slot)
      (selectorSuffixPowerCost F κ ellP cost) := by
  classical
  obtain ⟨pair, guess, bit, entry⟩ := slot
  have h₂ := encodedOmissions_two_computes K node pair hct
  have h₁ := fun i => encodedOmissions_one_computes K node pair i hct
  let payload := fun x => selectorWrittenUniformPayload (node.encodedOmissions (u := u) (K.desc x) (ct x) pair)
    (reshareMasks K (tape.masks pair) x)
  have hp : QuadComputes src payload
      (selectorReshareGateCost F κ ellP (cost + quadProcessorUnit F κ)) :=
    selectorWrittenUniformPayload_computes K (tape.masks pair) _ h₂ h₁
  unfold selectorSuffixPowerCost
  by_cases hguess : guess = tape.guesses pair
  · by_cases hentry : entry = 0
    · have h := (hp.select (fun _ : Fin 1 => bit)).mux (L.groupGenerator .two) (L.groupZero .two)
      refine (h.eq_output fun x => ?_).budget (by omega)
      simp only [selectorSuffixPowerOnTape, hguess, hentry, ite_true, selectorBitValue]
      change (if payload x bit then F.encode .two κ (L.desc x) (F.generator .two κ (L.desc x))
        else F.encode .two κ (L.desc x) 0) = _
      cases hb : payload x bit <;> simp [payload, reshareMasks] at hb ⊢ <;>
        simp [hb, bracketElement]
    · refine ((L.groupZero .two).eq_output fun x => ?_).budget (by omega)
      simp [selectorSuffixPowerOnTape, hguess, hentry, bracketElement]
  · have hdraw : L.ScalarComputes (fun x => modPDraw (p := F.order κ (L.desc x))
        (tape.fresh (pair, guess, bit, entry))) (reshareDrawCost F κ ellP) :=
      L.scalarWord (QuadComputes.const (tape.fresh (pair, guess, bit, entry)))
    refine ((L.bracket .two hdraw).eq_output fun x => ?_).budget (by omega)
    simp [selectorSuffixPowerOnTape, hguess]

end Obfuscation.FE1

end
