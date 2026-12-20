module

public import Obfuscation.Lib.FE1.SelectorWrittenCircuit
public import Obfuscation.Lib.FE1.SelectiveScalarWord
public import Obfuscation.Defs.FE1.SelectorOrderHybrid
import Obfuscation.Lib.FE1.OrderReshareLaw

/-!
Checks bounded-tape production of a newly shared selector payload from an
encoded omission, with the preceding group's description on the input wires.
Outside Lean: none.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {α : Type} {n κ u v : ℕ} {F : def_pairing} {src : α → def_bits n}

/-- The gate cost of writing all three fields of an encoded share. -/
def selectorWriteShareCost (F : def_pairing) (κ : ℕ) : ℕ :=
  let a := F.elementLength .one κ + 1
  let b := F.elementLength .two κ + 1
  b * (3 * b + 1) + 2 * (a * (3 * a + 1))

private theorem selectorWriteEncodedShare_computes {s : α → SelectorEncodedTriple F κ} {ct c₀ c₁ : ℕ}
    (ht : QuadComputes src (fun x => (s x).1) ct)
    (h₀ : QuadComputes src (fun x => (s x).2 0) c₀)
    (h₁ : QuadComputes src (fun x => (s x).2 1) c₁) :
    QuadComputes src (fun x => selectorWriteEncodedShare F κ (s x))
      (ct + c₀ + c₁ + selectorWriteShareCost F κ) := by
  have h := (selectorWriteEncodedElement_computes F .two ht).append
    ((selectorWriteEncodedElement_computes F .one h₀).append
      (selectorWriteEncodedElement_computes F .one h₁))
  have dims : SelectorPayWidth F κ = F.elementLength .two κ + 1 +
      (F.elementLength .one κ + 1 + (F.elementLength .one κ + 1)) := by
    simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
    omega
  refine ((h.select (Fin.cast dims)).eq_output (fun x => rfl)).budget ?_
  dsimp only [selectorWriteShareCost]
  omega

private theorem selectorJoinPayload_computes {hi lo : α → SelectorWrittenTriple F κ} {a b : ℕ}
    (hhi : QuadComputes src hi a) (hlo : QuadComputes src lo b) :
    QuadComputes src (fun x => selectorJoinPayload (hi x) (lo x)) (a + b) := by
  have hz : QuadComputes src (fun _ _ : _ => false : α → def_bits 1) 0 := QuadComputes.zero
  have h := hz.append (hhi.append hlo)
  refine ((h.select (Fin.cast (by
    simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
      selectorPayWidth, Bilinear.payloadLength]
    omega))).eq_output (fun x => rfl)).budget (Nat.zero_add _).le

/-- Raw words used for the three independent old-group field masks. -/
abbrev ReshareDrawWords (ellP : ℕ) := def_bits ellP × (Fin 2 → def_bits ellP)

def reshareMasks (K : QuadProcessor F κ src) {ellP : ℕ} (coins : ReshareDrawWords ellP) (x : α) :
    SelectorMasks F κ (K.desc x) := (modPDraw coins.1, fun i => modPDraw (coins.2 i))

/-- The cost for one fixed bounded draw, with its modulus supplied by the group circuit. -/
def reshareDrawCost (F : def_pairing) (κ ellP : ℕ) : ℕ :=
  ellP + F.gateBound κ + (F.scalarLength κ + ellP * (22 * (F.scalarLength κ + 1) + 3))

/-- Gate cost for producing the full payload, including both sets of three group words. -/
def selectorReshareGateCost (F : def_pairing) (κ ellP base : ℕ) : ℕ :=
  3 * base + 6 * reshareDrawCost F κ ellP + 18 * quadProcessorUnit F κ + 2 * selectorWriteShareCost F κ

set_option maxHeartbeats 750000 in
/-- Write the fresh high triple and subtract it from the input triple using the encoded group operations. -/
theorem selectorWrittenUniformPayload_computes (K : QuadProcessor F κ src) {ellP base : ℕ}
    (coins : ReshareDrawWords ellP) (E : α → SelectorEncodedTriple F κ)
    (ht : QuadComputes src (fun x => (E x).1) base)
    (h₁ : ∀ i, QuadComputes src (fun x => (E x).2 i) base) :
    QuadComputes src (fun x => selectorWrittenUniformPayload (E x) (reshareMasks K coins x))
      (selectorReshareGateCost F κ ellP base) := by
  let U := quadProcessorUnit F κ
  let draw := reshareDrawCost F κ ellP
  let hi := fun x => bracketOmitted (reshareMasks K coins x)
  let lo := fun x => selectorMultiplyShares F κ (F.encodeDesc κ (K.desc x))
    (E x) (selectorEncodeOmitted (hi x).neg)
  have hDraw2 : K.ScalarComputes (fun x => (reshareMasks K coins x).1) draw :=
    K.scalarWord (QuadComputes.const coins.1)
  have hDraw1 (i : Fin 2) : K.ScalarComputes (fun x => (reshareMasks K coins x).2 i) draw :=
    K.scalarWord (QuadComputes.const (coins.2 i))
  have hHi2 : K.GroupComputes .two (fun x => (hi x).two) (draw + 2 * U) := K.bracket .two hDraw2
  have hHi1 (i : Fin 2) : K.GroupComputes .one (fun x => (hi x).one i) (draw + 2 * U) := K.bracket .one (hDraw1 i)
  have hLo2 : QuadComputes src (fun x => (lo x).1) (base + (draw + 2 * U + U) + U) := by
    simpa only [Nat.zero_add, U, quadProcessorUnit] using (K.readDesc.append (ht.append (K.groupNeg hHi2))).via_bounded (g := fun x => (lo x).1)
      (F.operations κ .two).add ((gateCount_le_circuitSize _).trans
        ((F.operations κ .two).addSize.trans (Nat.le_add_right _ _))) (fun _ => rfl)
  have hLo1 (i : Fin 2) : QuadComputes src (fun x => (lo x).2 i) (base + (draw + 2 * U + U) + U) := by
    simpa only [Nat.zero_add, U, quadProcessorUnit] using (K.readDesc.append ((h₁ i).append (K.groupNeg (hHi1 i)))).via_bounded (g := fun x => (lo x).2 i)
      (F.operations κ .one).add ((gateCount_le_circuitSize _).trans
        ((F.operations κ .one).addSize.trans (Nat.le_add_right _ _))) (fun _ => rfl)
  have hHi := selectorWriteEncodedShare_computes (s := fun x => selectorEncodeOmitted (hi x))
    hHi2 (hHi1 0) (hHi1 1)
  have hLo := selectorWriteEncodedShare_computes (s := lo) hLo2 (hLo1 0) (hLo1 1)
  have he : ∀ x, selectorWriteEncodedShare F κ (selectorEncodeOmitted (hi x)) = selectorWriteShare (hi x) := by
    intro x
    exact selectorWriteEncodedShare_encode (hi x)
  refine ((selectorJoinPayload_computes (hHi.eq_output he) hLo).eq_output (fun x => rfl)).budget ?_
  unfold selectorReshareGateCost
  change _ ≤ 3 * base + 6 * draw + 18 * U + 2 * selectorWriteShareCost F κ
  omega

/-- Read the group-two omitted word from a complete encoded ciphertext. -/
theorem encodedOmissions_two_computes (K : QuadProcessor F κ src) (node : SelectionInstructions)
    (pair : node.Omission) {ct : α → def_bits (quadCiphertextLength F κ u v)} {cost : ℕ}
    (hct : QuadComputes src ct cost) :
    QuadComputes src (fun x => (node.encodedOmissions (K.desc x) (ct x) pair).1)
      (cost + quadProcessorUnit F κ) := by
  by_cases h : node.position pair.1 pair.2 < v
  · have hp := h
    have h := hct.select (fun i => Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _
      (finProdFinEquiv (⟨_, h⟩, i)))))
    refine (h.eq_output fun x => ?_).budget (Nat.le_add_right _ _)
    simp only [SelectionInstructions.encodedOmissions, dite_eq_left hp]
    rfl
  · exact ((K.groupZero .two).eq_output fun x => by
      simp only [SelectionInstructions.encodedOmissions, dite_eq_right h, selectorEncodeOmitted]).budget
        (Nat.le_add_left _ _)

/-- Read one of the two source-one omitted words from the same ciphertext. -/
theorem encodedOmissions_one_computes (K : QuadProcessor F κ src) (node : SelectionInstructions)
    (pair : node.Omission) (entry : Fin 2) {ct : α → def_bits (quadCiphertextLength F κ u v)} {cost : ℕ}
    (hct : QuadComputes src ct cost) :
    QuadComputes src (fun x => (node.encodedOmissions (K.desc x) (ct x) pair).2 entry)
      (cost + quadProcessorUnit F κ) := by
  by_cases h : node.position pair.1 pair.2 < v
  · have hp := h
    have h := hct.select (fun i => Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _
      (finProdFinEquiv (quadStackIndexEquiv u v (.inl (entry, ⟨_, h⟩)), i)))))
    refine (h.eq_output fun x => ?_).budget (Nat.le_add_right _ _)
    simp only [SelectionInstructions.encodedOmissions, dite_eq_left hp]
    rfl
  · exact ((K.groupZero .one).eq_output fun x => by
      simp only [SelectionInstructions.encodedOmissions, dite_eq_right h, selectorEncodeOmitted,
        Function.comp_def]).budget (Nat.le_add_left _ _)

end Obfuscation.FE1

end
