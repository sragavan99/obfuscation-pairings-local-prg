module

public import Obfuscation.Statements.lem_template_counts

/-!
Outside Lean: `Mathlib.Data.Fintype.Card` (`Fintype.card_congr`, `Fintype.card_fin`),
`Mathlib.Data.Fintype.Prod` (`Fintype.card_prod`), `Mathlib.Data.Fintype.Sum`
(`Fintype.card_sum`), `Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`, `finSumFinEquiv`),
`Mathlib.Logic.Equiv.Prod` (`Equiv.prodCongr`), `Mathlib.Logic.Equiv.Sum` (`Equiv.sumCongr`),
and `Mathlib.Order.Fin.Basic` (`Fin.natAdd_injective`).
-/

@[expose] public section

namespace Obfuscation

open ExpGarbling LocalVariables OpenPower Routing

theorem lem_template_counts : Statements.lem_template_counts := by
  intro q ellP W h S₀ positive
  dsimp only
  let n := formulaPaddingIndex S₀
  let l := 2 * S₀
  let a := AM q ellP * openedWidth ellP W (h + 1)
  let j := JLoc q ellP W
  let jl := (l - 1) * l
  let jPrime := jl * (1 + j)
  let dh := (h + 1) ^ 3 - ((h + 1) - 1) ^ 3
  let m := Sharing.connectorLeafCount n h j
  let emissions := a * jl * jPrime * ((h + 1) ^ 3 + (h + 1) * dh)
  let raw := AM q ellP * maskWidth ellP W * (h + 1)
  have length_eq : n + 2 = l := by
    unfold n l formulaPaddingIndex
    omega
  have positions_eq : Sharing.scalarCount n = jl := by
    unfold Sharing.scalarCount jl
    rw [← length_eq]
    congr 1
  have inner_eq : Sharing.innerCount n j = jPrime := by
    unfold Sharing.innerCount jPrime
    rw [positions_eq, Nat.add_comm j 1]
  have mentions_eq : Sharing.mentioningCount h = dh := by simp [Sharing.mentioningCount, dh]
  have leaves_eq : m = jPrime * dh := by
    unfold m Sharing.connectorLeafCount
    rw [inner_eq, mentions_eq]
  have edges_eq : Sharing.treeEdgeCount m = 2 * jPrime * dh - 1 := by
    rw [Nat.mul_assoc 2 jPrime dh, ← leaves_eq]
    unfold Sharing.treeEdgeCount
    omega
  have pad_eq : sharingMaskBlock n = l ^ 2 := by
    unfold sharingMaskBlock
    rw [length_eq]
  have position_card : Fintype.card (SharingPosition n) = jl := by
    simpa [SharingPosition, Sharing.scalarCount] using positions_eq
  have term_card : Fintype.card (Sharing.TermVertex n h j) = jPrime * (h + 1) ^ 3 := by
    simpa only [Fintype.card_fin, inner_eq] using Fintype.card_congr (Sharing.termIndex n h j)
  have vertex_card : Fintype.card (Sharing.ScalarVertex n h j) =
      jPrime * ((h + 1) ^ 3 + (h + 1) * dh) := by
    simp only [Sharing.ScalarVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      term_card, Nat.mul_add]
    change jPrime * (h + 1) ^ 3 + (h + 1) * m = _
    rw [leaves_eq]
    ac_rfl
  have emission_card : Fintype.card (Sharing.EmissionTemplate a n h j) = emissions := by
    simp only [Sharing.EmissionTemplate, Fintype.card_prod, Fintype.card_fin, position_card, vertex_card, emissions]
    ac_rfl
  have raw_card : Fintype.card (Sharing.RawTemplate q ellP W h) = raw := by
    simp only [Sharing.RawTemplate, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_comm _ _
  refine ⟨?_, ?_, emission_card, raw_card, ?_, ?_, ?_⟩
  · change Sharing.outputTypeCount q ellP W h S₀ =
      D q * (4 * ellP + 1) + AM q ellP * maskWidth ellP W +
        a * (l ^ 2 + jl * (2 * jPrime * dh - 1))
    unfold Sharing.outputTypeCount Sharing.formulaSlotCount
    change wireCoinCount q ellP + maskTypeCount q ellP W +
      a * (sharingMaskBlock n + Sharing.scalarCount n * Sharing.treeEdgeCount m) = _
    rw [pad_eq, positions_eq, edges_eq]
  · change Fintype.card (Sharing.TreeEdge m) = 2 * jPrime * dh - 1
    simpa only [Fintype.card_fin, edges_eq] using Fintype.card_congr (Sharing.treeEdgeIndex m)
  · change Fintype.card (Sharing.EmissionTemplate a n h j ⊕ Sharing.RawTemplate q ellP W h) = emissions + raw
    rw [Fintype.card_sum, emission_card, raw_card]
  · intro left right equal
    unfold Sharing.formulaSlot at equal
    have indexed := finProdFinEquiv.injective (Fin.natAdd_injective _ _ equal)
    have first : left.1 = right.1 :=
      congrArg (fun entry : Fin a × Fin (Sharing.formulaSlotCount n h j) => entry.1) indexed
    have second : left.2 = right.2 :=
      (Sharing.formulaSlotIndex n h j).injective
        (congrArg (fun entry : Fin a × Fin (Sharing.formulaSlotCount n h j) => entry.2) indexed)
    exact Prod.ext first second
  · let equiv : Sharing.OutputSlot q ellP W h S₀ ≃ Fin (Sharing.outputTypeCount q ellP W h S₀) :=
      (Equiv.sumCongr finSumFinEquiv ((Equiv.prodCongr (Equiv.refl _)
        (Sharing.formulaSlotIndex n h j)).trans finProdFinEquiv)).trans finSumFinEquiv
    have same : Sharing.outputSlot q ellP W h S₀ = equiv := by
      funext slot
      rcases slot with (wire | mask) | ⟨f, formula⟩ <;> rfl
    rw [same]
    exact equiv.bijective

end Obfuscation

end
