module

public import Obfuscation.Lib.FE1.OrderBoundedWords
public import Obfuscation.Lib.FE1.OrderSetupTapeLaw
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `PMF.pi_uniformOfFintype`, Lean's PMF bind and map
identities, and Mathlib's `PMF.uniformOfFintype_prod`, `List.ofFn_getElem_eq_map`,
and `Finset.sum_const`.
Checks the independent fair-bit blocks forming the bounded setup and encryption tapes.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o : ℕ}

abbrev packFairBlock {count width : ℕ} (words : Fin count → def_bits width) : List Bool :=
  List.ofFn (Cslib.BitString.blocksEquiv.symm words)

theorem packFairBlock_length {count width : ℕ} (words : Fin count → def_bits width) :
    (packFairBlock words).length = count * width := by simp

theorem tapeWord_packFairBlock {count width : ℕ} (words : Fin count → def_bits width) (i : Fin count) :
    tapeWord width (i.val * width) (packFairBlock words) = words i := by
  have index (b : Fin width) : i.val * width + b.val = (finProdFinEquiv (i, b)).val := by
    simp only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  funext b
  simp only [packFairBlock, tapeWord, Cslib.BitString.ofList, List.getD_eq_getElem?_getD,
    List.getElem?_drop, index, List.getElem?_ofFn, (finProdFinEquiv (i, b)).isLt,
    ↓reduceDIte, Option.getD_some]
  exact congrFun (congrFun (Cslib.BitString.block_blocksEquiv_symm words) i) b

theorem PMF_uniform_packFairBlock (count width : ℕ) :
    (PMF.uniformOfFintype (Fin count → def_bits width)).map packFairBlock =
      (uniformBits (count * width)).map List.ofFn := by
  change (PMF.uniformOfFintype (Fin count → def_bits width)).map
    (List.ofFn ∘ Cslib.BitString.blocksEquiv.symm) = _
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  rfl

abbrev FairSetupDraws (S : SetupPlan C I o) :=
  (t : Fin C.levels) → Fin (S.quadScalarCount t) → def_bits (C.scalarTapeWidth I)

abbrev packFairSetup (S : SetupPlan C I o) (words : FairSetupDraws S) : List Bool :=
  (List.ofFn fun t => packFairBlock (words t)).flatten

abbrev FairSelectorDraws (F : def_pairing) (κ width : ℕ) (node : SelectionInstructions) :=
  def_bits node.shiftWidth × (Fin (3 * node.triples) → def_bits width) ×
    (Fin (node.weightCount F κ) → def_bits width)

abbrev packFairSelector {F : def_pairing} {κ width : ℕ} {node : SelectionInstructions}
    (words : FairSelectorDraws F κ width node) : List Bool :=
  List.ofFn words.1 ++ packFairBlock words.2.1 ++ packFairBlock words.2.2

abbrev FairLevelDraws (S : SetupPlan C I o) (t : Fin C.levels) :=
  (Fin 6 → def_bits (C.scalarTapeWidth I)) ×
    ((i : Fin (S.plan.instructions.levels t).selectors.length) →
      FairSelectorDraws C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
        ((S.plan.instructions.levels t).selectors.get i))

abbrev packFairLevel (S : SetupPlan C I o) (t : Fin C.levels) (words : FairLevelDraws S t) : List Bool :=
  packFairBlock words.1 ++ (List.ofFn fun i => packFairSelector (words.2 i)).flatten

abbrev FairEncryptionDraws (S : SetupPlan C I o) :=
  def_bits S.plan.instructions.prefixWidth × ((t : Fin C.levels) → FairLevelDraws S t)

abbrev packFairEncryption (S : SetupPlan C I o) (words : FairEncryptionDraws S) : List Bool :=
  List.ofFn words.1 ++ (List.ofFn fun t => packFairLevel S t (words.2 t)).flatten

/-- Sample two independent finite laws as a pair. -/
abbrev tapePair {α β : Type} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map (a, ·)

theorem tapePair_map {α β γ δ : Type} (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (tapePair p q).map (Prod.map f g) = tapePair (p.map f) (q.map g) := by
  simp only [tapePair, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.map]

theorem tapePair_dist_le {α β : Type} [Fintype α] [Fintype β]
    (p p' : PMF α) (q q' : PMF β) :
    dist (tapePair p q) (tapePair p' q') ≤ dist p p' + dist q q' := by
  refine (dist_triangle _ (tapePair p' q) _).trans (add_le_add ?_ ?_)
  · exact PMF.dist_bind_le _ _ _
  · apply bind_dist_le_const
    intro a _
    exact PMF.dist_map_le _ _ (a, ·)

private theorem uniformWords_compose {k : ℕ} {α : Fin k → Type} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] (length : Fin k → ℕ) (pack : ∀ i, α i → List Bool)
    (law : ∀ i, (PMF.uniformOfFintype (α i)).map (pack i) = (uniformBits (length i)).map List.ofFn) :
    (PMF.uniformOfFintype ((i : Fin k) → α i)).map
      (fun data => (List.ofFn fun i => pack i (data i)).flatten) =
      (uniformBits (∑ i, length i)).map List.ofFn := by
  calc
    _ = ((List.finRange k).mapM (m := PMF) (fun i => (PMF.uniformOfFintype (α i)).map (pack i))).map
        List.flatten := by
      rw [mapM_finRange_independent, PMF.pi_uniformOfFintype, PMF.map_comp]
      rfl
    _ = _ := by
      simp_rw [law]
      rw [mapM_finRange_independent]
      change ((PMF.pi fun i => PMF.uniformOfFintype (def_bits (length i))).map
        (fun data => List.ofFn fun i => List.ofFn (data i))).map List.flatten = _
      rw [PMF.pi_uniformOfFintype, PMF.map_comp]
      exact uniformWords_ofFn length

private theorem uniformWords_pair {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {a b : ℕ} (f : α → List Bool) (g : β → List Bool)
    (hf : (PMF.uniformOfFintype α).map f = (uniformBits a).map List.ofFn)
    (hg : (PMF.uniformOfFintype β).map g = (uniformBits b).map List.ofFn) :
    (PMF.uniformOfFintype (α × β)).map (fun pair => f pair.1 ++ g pair.2) =
      (uniformBits (a + b)).map List.ofFn := by
  rw [← PMF.uniformOfFintype_prod]
  change (tapePair _ _).map ((fun pair : List Bool × List Bool => pair.1 ++ pair.2) ∘ Prod.map f g) = _
  rw [← PMF.map_comp, tapePair_map, hf, hg]
  simp only [tapePair, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  exact uniformWord_append a b

theorem uniform_packFairSetup (S : SetupPlan C I o) :
    (PMF.uniformOfFintype (FairSetupDraws S)).map (packFairSetup S) =
      (uniformBits S.tailWidth).map List.ofFn :=
  uniformWords_compose _ _ (fun t => PMF_uniform_packFairBlock (S.quadScalarCount t) (C.scalarTapeWidth I))

private theorem fairSelectorWidth (F : def_pairing) (κ width : ℕ) (node : SelectionInstructions) :
    node.shiftWidth + (3 * node.triples * width + node.weightCount F κ * width) = node.drawWidth F κ width := by
  unfold SelectionInstructions.drawWidth LengthChoice.selectionTapeBits
  change node.shiftWidth + (3 * node.triples * width + node.weightCount F κ * width) =
    node.shiftWidth + width * node.weightCount F κ + 3 * width * node.triples
  ring

theorem packFairSelector_length {F : def_pairing} {κ width : ℕ} {node : SelectionInstructions}
    (words : FairSelectorDraws F κ width node) : (packFairSelector words).length = node.drawWidth F κ width := by
  simp only [packFairSelector, List.length_append, List.length_ofFn, Nat.add_assoc]
  exact fairSelectorWidth F κ width node

private theorem uniform_packFairSelector (F : def_pairing) (κ width : ℕ) (node : SelectionInstructions) :
    (PMF.uniformOfFintype (FairSelectorDraws F κ width node)).map packFairSelector =
      (uniformBits (node.drawWidth F κ width)).map List.ofFn := by
  change (PMF.uniformOfFintype (FairSelectorDraws F κ width node)).map
    (fun pair => List.ofFn pair.1 ++ packFairBlock pair.2.1 ++ packFairBlock pair.2.2) = _
  simp_rw [List.append_assoc]
  rw [← fairSelectorWidth F κ width node]
  exact uniformWords_pair _ _ rfl
    (uniformWords_pair _ _ (PMF_uniform_packFairBlock _ _) (PMF_uniform_packFairBlock _ _))

private theorem selectorWidth_sum (F : def_pairing) (κ width : ℕ) (nodes : List SelectionInstructions) :
    (∑ i : Fin nodes.length, (nodes.get i).drawWidth F κ width) =
      (nodes.map fun node => node.drawWidth F κ width).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map nodes (fun node => node.drawWidth F κ width))

theorem packFairLevel_length (S : SetupPlan C I o) (t : Fin C.levels) (words : FairLevelDraws S t) :
    (packFairLevel S t words).length = 6 * C.scalarTapeWidth I +
      ((S.plan.instructions.levels t).selectors.map fun node =>
        node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum := by
  let nodes := (S.plan.instructions.levels t).selectors
  let chunks (i : Fin nodes.length) := packFairSelector (words.2 i)
  change (packFairBlock words.1 ++ (List.ofFn chunks).flatten).length = _
  rw [List.length_append, packFairBlock_length, List.length_flatten, List.map_ofFn]
  rw [show (List.length ∘ chunks) = fun i => (nodes.get i).drawWidth C.pairing (C.groupIndex I)
      (C.scalarTapeWidth I) from funext fun i => packFairSelector_length (words.2 i)]
  exact congrArg (fun widths : List ℕ => 6 * C.scalarTapeWidth I + widths.sum)
    (List.ofFn_getElem_eq_map nodes (fun node => node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)))

set_option maxHeartbeats 1000000 in
private theorem uniform_packFairLevel (S : SetupPlan C I o) (t : Fin C.levels) :
    (PMF.uniformOfFintype (FairLevelDraws S t)).map (packFairLevel S t) =
      (uniformBits (6 * C.scalarTapeWidth I + ((S.plan.instructions.levels t).selectors.map fun node =>
        node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum)).map List.ofFn := by
  let nodes := (S.plan.instructions.levels t).selectors
  let width := C.scalarTapeWidth I
  let drawWidth := fun i : Fin nodes.length => (nodes.get i).drawWidth C.pairing (C.groupIndex I) width
  let pack := fun (i : Fin nodes.length) (coin : FairSelectorDraws C.pairing (C.groupIndex I) width (nodes.get i)) =>
    packFairSelector coin
  have law := uniformWords_compose drawWidth pack
    (fun i => uniform_packFairSelector C.pairing (C.groupIndex I) width (nodes.get i))
  let suffix : ((i : Fin nodes.length) → FairSelectorDraws C.pairing (C.groupIndex I) width (nodes.get i)) → List Bool :=
    fun draws => (List.ofFn fun i => pack i (draws i)).flatten
  have paired := uniformWords_pair (packFairBlock (count := 6) (width := width)) suffix
    (PMF_uniform_packFairBlock 6 width) law
  refine paired.trans (uniformWord_cast ?_)
  exact congrArg (6 * width + ·) (selectorWidth_sum C.pairing (C.groupIndex I) width nodes)

set_option maxHeartbeats 1000000 in
theorem uniform_packFairEncryption (S : SetupPlan C I o) :
    (PMF.uniformOfFintype (FairEncryptionDraws S)).map (packFairEncryption S) =
      (uniformBits (S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I))).map List.ofFn :=
  by
    let width : Fin C.levels → ℕ := fun t => 6 * C.scalarTapeWidth I +
      ((S.plan.instructions.levels t).selectors.map fun node =>
        node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum
    let suffix : ((t : Fin C.levels) → FairLevelDraws S t) → List Bool :=
      fun draws => (List.ofFn fun t => packFairLevel S t (draws t)).flatten
    have law : (PMF.uniformOfFintype _).map suffix = (uniformBits (∑ t, width t)).map List.ofFn :=
      uniformWords_compose width (packFairLevel S) (uniform_packFairLevel S)
    exact uniformWords_pair (a := S.plan.instructions.prefixWidth) List.ofFn suffix rfl law

end Obfuscation.FE1

end
