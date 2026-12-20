module

public import Obfuscation.Lib.FE1.OrderTapePacking
public import Obfuscation.Defs.FE1.OrderHonest
public import Obfuscation.Lib.FE1.OrderQuadCodec
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `PMF.pi_uniformOfFintype` and
`PMF.uniformOfFintype_prod`, Lean's `List.mapM_map`, and Mathlib's
`List.ofFn_get` and PMF bind and map equations.

Checks that the exact encryption tape packs independent draws for the
leading bits, each level's rows, and each selector's shifts, masks,
and weights, in the order used by lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {F : def_pairing} {κ : ℕ} {C : Configuration} {I : Instance} {o : ℕ}

abbrev SelectionInstructions.shiftWidth (node : SelectionInstructions) : ℕ :=
  2 * node.digitWidth * node.triples

abbrev SelectionInstructions.weightCount (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) : ℕ :=
  selectorWeightDrawCount (SelectorPayloadLength F κ) node.digitBase node.grids node.matchings

abbrev SelectorTapeDraws (F : def_pairing) (κ : ℕ) (old next : F.Desc κ) (node : SelectionInstructions) :=
  def_bits node.shiftWidth × (Fin (3 * node.triples) → F.Scalar κ old) ×
    (Fin (node.weightCount F κ) → F.Scalar κ next)

abbrev packSelectorTape (width : ℕ) {old next : F.Desc κ} {node : SelectionInstructions}
    (coins : SelectorTapeDraws F κ old next node) : List Bool :=
  List.ofFn coins.1 ++ packedScalarWords width coins.2.1 ++ packedScalarWords width coins.2.2

theorem exactSelectorWords_fromDraws (F : def_pairing) (κ width : ℕ) (old next : F.Desc κ)
    (node : SelectionInstructions) :
    exactSelectorWords F κ width old next node =
      (PMF.uniformOfFintype (SelectorTapeDraws F κ old next node)).map (packSelectorTape width) := by
  simp only [exactSelectorWords, exactScalarWords_packed, PMF.bind_map, PMF.map_comp, Function.comp_def]
  unfold SelectorTapeDraws
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  simp only [Function.comp_def, uniformBits]
  congr 1
  funext shifts
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

abbrev SetupPlan.nextDescription (S : SetupPlan C I o) (t : Fin C.levels) : C.pairing.Desc (C.groupIndex I) :=
  if h : t.val + 1 < C.levels then S.groups ⟨t.val + 1, h⟩ else S.groups t

abbrev LevelTapeDraws (S : SetupPlan C I o) (t : Fin C.levels) :=
  (Fin 6 → C.pairing.Scalar (C.groupIndex I) (S.groups t)) ×
    ((i : Fin (S.plan.instructions.levels t).selectors.length) →
      SelectorTapeDraws C.pairing (C.groupIndex I) (S.groups t) (S.nextDescription t)
        ((S.plan.instructions.levels t).selectors.get i))

abbrev packLevelTape (S : SetupPlan C I o) (t : Fin C.levels) (coins : LevelTapeDraws S t) : List Bool :=
  packedScalarWords (C.scalarTapeWidth I) coins.1 ++
    (List.ofFn fun i => packSelectorTape (C.scalarTapeWidth I) (coins.2 i)).flatten

abbrev EncryptionTapeDraws (S : SetupPlan C I o) :=
  def_bits S.plan.instructions.prefixWidth × ((t : Fin C.levels) → LevelTapeDraws S t)

abbrev packEncryptionTape (S : SetupPlan C I o) (coins : EncryptionTapeDraws S) : List Bool :=
  List.ofFn coins.1 ++ (List.ofFn fun t => packLevelTape S t (coins.2 t)).flatten

private theorem selectorList_draws (F : def_pairing) (κ width : ℕ) (old next : F.Desc κ)
    (nodes : List SelectionInstructions) :
    (nodes.mapM (m := PMF) (exactSelectorWords F κ width old next)).map List.flatten =
      (PMF.uniformOfFintype ((i : Fin nodes.length) → SelectorTapeDraws F κ old next (nodes.get i))).map
        (fun draws => (List.ofFn fun i => packSelectorTape width (draws i)).flatten) := by
  have ordered : (List.finRange nodes.length).map nodes.get = nodes := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_lhs => rw [← ordered, List.mapM_map]
  simp only [Function.comp_def, exactSelectorWords_fromDraws, mapM_finRange_independent,
    PMF.map_comp, PMF.pi_uniformOfFintype]

private theorem levelTape_draws (S : SetupPlan C I o) (t : Fin C.levels) :
    (exactScalarWords C.pairing (C.groupIndex I) (S.groups t) (C.scalarTapeWidth I) 6).bind
      (fun rows => ((S.plan.instructions.levels t).selectors.mapM (m := PMF)
        (exactSelectorWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
          (S.groups t) (S.nextDescription t))).map fun nodes => rows ++ nodes.flatten) =
    (PMF.uniformOfFintype (LevelTapeDraws S t)).map (packLevelTape S t) := by
  simp only [exactScalarWords_packed, PMF.bind_map]
  simp_rw [show ∀ head : List Bool, (fun nodes : List (List Bool) => head ++ nodes.flatten) =
    (fun tail : List Bool => head ++ tail) ∘ List.flatten from fun _ => rfl, ← PMF.map_comp,
    selectorList_draws]
  unfold LevelTapeDraws
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

theorem exactEncryptionTape_fromDraws (S : SetupPlan C I o) :
    S.exactEncryptionTape = (PMF.uniformOfFintype (EncryptionTapeDraws S)).map (packEncryptionTape S) := by
  unfold SetupPlan.exactEncryptionTape
  simp only [levelTape_draws, mapM_finRange_independent, PMF.pi_uniformOfFintype,
    PMF.map_comp, Function.comp_def]
  unfold EncryptionTapeDraws
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, uniformBits]
  rfl

theorem packEncryptionTape_readLeading (S : SetupPlan C I o) (coins : EncryptionTapeDraws S)
    (width start : ℕ) (fits : start + width ≤ S.plan.instructions.prefixWidth) :
    tapeWord width start (packEncryptionTape S coins) = tapeWord width start (List.ofFn coins.1) := by
  apply tapeWord_before_suffix
  simpa using fits

theorem packSelectorTape_length (width : ℕ) {old next : F.Desc κ} {node : SelectionInstructions}
    (coins : SelectorTapeDraws F κ old next node) :
    (packSelectorTape width coins).length = node.drawWidth F κ width := by
  simp only [packSelectorTape, List.length_append, List.length_ofFn,
    SelectionInstructions.drawWidth, LengthChoice.selectionTapeBits, SelectionInstructions.lengthCounts,
    SelectionInstructions.counts, LengthChoice.selectionOmissions]
  change node.shiftWidth + 3 * node.triples * width + node.weightCount F κ * width =
    node.shiftWidth + width * node.weightCount F κ + 3 * width * node.triples
  ring

theorem packLevelTape_length (S : SetupPlan C I o) (t : Fin C.levels) (coins : LevelTapeDraws S t) :
    (packLevelTape S t coins).length = 6 * C.scalarTapeWidth I +
      (((S.plan.instructions.levels t).selectors).map
        (fun node => node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I))).sum := by
  let selectors := (S.plan.instructions.levels t).selectors
  let chunks (i : Fin selectors.length) := packSelectorTape (C.scalarTapeWidth I) (coins.2 i)
  change (packedScalarWords (C.scalarTapeWidth I) coins.1 ++ (List.ofFn chunks).flatten).length = _
  simp only [List.length_append, packedScalarWords_length, List.length_flatten, List.map_ofFn,
    Function.comp_def]
  have each : (fun i => (chunks i).length) =
      fun i => (selectors.get i).drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) :=
    funext fun i => packSelectorTape_length (C.scalarTapeWidth I) (coins.2 i)
  rw [each]
  exact congrArg (fun xs : List ℕ => 6 * C.scalarTapeWidth I + xs.sum)
    (List.ofFn_getElem_eq_map selectors (fun node => node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)))

theorem packEncryptionTape_readLevel (S : SetupPlan C I o) (coins : EncryptionTapeDraws S)
    (t : Fin C.levels) (width start : ℕ) (fits : start + width ≤ (packLevelTape S t (coins.2 t)).length)
    (atLevel : (S.plan.instructions.levels t).rowStart =
      S.plan.instructions.prefixWidth + ∑ prior : Fin C.levels, if prior < t then
        6 * C.scalarTapeWidth I + ((S.plan.instructions.levels prior).selectors.map fun node =>
          node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum else 0) :
    tapeWord width ((S.plan.instructions.levels t).rowStart + start) (packEncryptionTape S coins) =
      tapeWord width start (packLevelTape S t (coins.2 t)) := by
  rw [atLevel]
  simp_rw [← packLevelTape_length S _ (coins.2 _)]
  rw [Nat.add_assoc]
  let priorWidth := ∑ j : Fin C.levels, if j < t then (packLevelTape S j (coins.2 j)).length else 0
  calc
    _ = tapeWord width ((List.ofFn coins.1).length + (priorWidth + start)) (packEncryptionTape S coins) :=
      congrArg (fun n => tapeWord width (n + (priorWidth + start)) (packEncryptionTape S coins))
        (List.length_ofFn (f := coins.1)).symm
    _ = _ := by
      unfold packEncryptionTape
      rw [tapeWord_after_prefix]
      exact tapeWord_flatten_at (fun prior => packLevelTape S prior (coins.2 prior)) t fits

theorem packEncryptionTape_readRow (S : SetupPlan C I o) (coins : EncryptionTapeDraws S)
    (t : Fin C.levels) (i : Fin 6)
    (atLevel : (S.plan.instructions.levels t).rowStart =
      S.plan.instructions.prefixWidth + ∑ prior : Fin C.levels, if prior < t then
        6 * C.scalarTapeWidth I + ((S.plan.instructions.levels prior).selectors.map fun node =>
          node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum else 0) :
    tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels t).rowStart + i.val * C.scalarTapeWidth I)
      (packEncryptionTape S coins) = pairingNatWord (C.scalarTapeWidth I) ((coins.2 t).1 i).val := by
  have rowFits : i.val * C.scalarTapeWidth I + C.scalarTapeWidth I ≤ 6 * C.scalarTapeWidth I := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  rw [packEncryptionTape_readLevel S coins _ _ _
      (rowFits.trans (by rw [packLevelTape_length]; omega)) atLevel]
  unfold packLevelTape
  rw [tapeWord_before_suffix _ _ (by rw [packedScalarWords_length]; exact rowFits),
    tapeWord_packedScalarWords]

set_option maxHeartbeats 800000 in
theorem packEncryptionTape_readSelector (S : SetupPlan C I o) (coins : EncryptionTapeDraws S)
    (t : Fin C.levels) (i : Fin (S.plan.instructions.levels t).selectors.length) (width start : ℕ)
    (fits : start + width ≤ (packSelectorTape (C.scalarTapeWidth I) ((coins.2 t).2 i)).length)
    (atLevel : (S.plan.instructions.levels t).rowStart =
      S.plan.instructions.prefixWidth + ∑ prior : Fin C.levels, if prior < t then
        6 * C.scalarTapeWidth I + ((S.plan.instructions.levels prior).selectors.map fun node =>
          node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum else 0)
    (atNode : ((S.plan.instructions.levels t).selectors.get i).tapeStart =
      (S.plan.instructions.levels t).rowStart + 6 * C.scalarTapeWidth I +
      (((S.plan.instructions.levels t).selectors.take i.val).map fun node =>
        node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum) :
    tapeWord width (((S.plan.instructions.levels t).selectors.get i).tapeStart + start)
      (packEncryptionTape S coins) = tapeWord width start (packSelectorTape (C.scalarTapeWidth I) ((coins.2 t).2 i)) := by
  let selectors := (S.plan.instructions.levels t).selectors
  let nodeWidth := fun node : SelectionInstructions => node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
  let chunks := fun i : Fin selectors.length => packSelectorTape (C.scalarTapeWidth I) ((coins.2 t).2 i)
  let before := ((selectors.take i.val).map nodeWidth).sum
  let leading := packedScalarWords (C.scalarTapeWidth I) (coins.2 t).1
  let rowWidth := 6 * C.scalarTapeWidth I
  have leadingWidth : leading.length = rowWidth := packedScalarWords_length _ _
  have bound : before + (chunks i).length ≤ (selectors.map nodeWidth).sum := by
    have count := congrArg (fun xs : List SelectionInstructions => (xs.map nodeWidth).sum)
      (List.take_append_drop (i.val + 1) selectors)
    rw [List.take_succ_eq_append_getElem i.isLt] at count
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      Nat.add_zero] at count
    have len : (chunks i).length = nodeWidth (selectors.get i) := packSelectorTape_length _ _
    show before + (chunks i).length ≤ _
    change before + nodeWidth (selectors.get i) + _ = _ at count
    omega
  have prefix_sum : before = ∑ j : Fin selectors.length, if j < i then (chunks j).length else 0 := by
    have lengths : (fun j => (chunks j).length) = fun j => nodeWidth (selectors.get j) :=
      funext fun j => packSelectorTape_length _ _
    have transform : selectors.map nodeWidth = List.ofFn fun j => nodeWidth (selectors.get j) :=
      (List.ofFn_getElem_eq_map selectors nodeWidth).symm
    unfold before
    rw [List.map_take, transform, List.sum_take_ofFn, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val
    · simpa only [Fin.lt_def, hj, ↓reduceIte] using (congrFun lengths j).symm
    · simp only [Fin.lt_def, hj, ↓reduceIte]
  have localFits : rowWidth + (before + start) + width ≤ (packLevelTape S t (coins.2 t)).length := by
    rw [packLevelTape_length]
    change rowWidth + (before + start) + width ≤ rowWidth + (selectors.map nodeWidth).sum
    change start + width ≤ (chunks i).length at fits
    omega
  have offset : ((S.plan.instructions.levels t).selectors.get i).tapeStart + start =
      (S.plan.instructions.levels t).rowStart + (rowWidth + (before + start)) := by
    rw [atNode]
    change _ + rowWidth + before + start = _ + (rowWidth + (before + start))
    ac_rfl
  refine (congrArg (fun address => tapeWord width address (packEncryptionTape S coins)) offset).trans ?_
  refine (packEncryptionTape_readLevel S coins t width (rowWidth + (before + start)) localFits atLevel).trans ?_
  have insideOffset : rowWidth + (before + start) =
      leading.length + ((∑ j, if j < i then (chunks j).length else 0) + start) :=
    congrArg₂ Nat.add leadingWidth.symm (congrArg (· + start) prefix_sum)
  refine (congrArg (fun address => tapeWord width address (packLevelTape S t (coins.2 t)))
    insideOffset).trans ?_
  exact (tapeWord_after_prefix leading (List.ofFn chunks).flatten).trans
    (tapeWord_flatten_at chunks i fits)

namespace OrderHonestState

variable {S : SetupPlan C I o}

theorem encodedGroup_eq (H : OrderHonestState S) (t : Fin C.levels) :
    (H.encryption.pk.quad t).group = EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t) := by
  have out := congrArg (fun pk : PublicKey C I => (pk.quad t).group) H.publicKey_eq
  refine out.trans ?_
  change (quadSplitPublicKey (quadEncodePublicKey (S.quadMaster t H.setupTail).publicKey)).group = _
  rw [quadSplitPublicKey_encode]
  rfl

private theorem encodedDraw_value (G : EncodedGroup F κ) (d : F.Desc κ)
    (hG : G = EncodedGroup.ofDescription F κ d) {width : ℕ} (bits : def_bits width) :
    ((G.draw bits).val : F.Scalar κ d) = modPDraw bits := by
  subst G
  exact (EncodedGroup.scalarEquiv_valCast _).trans (EncodedGroup.ofDescription_draw bits)

theorem fieldRows_fromPacked (H : OrderHonestState S) (coins : EncryptionTapeDraws S)
    (hTape : H.encryption.tape = packEncryptionTape S coins) (t : Fin C.levels)
    (atLevel : (S.plan.instructions.levels t).rowStart =
      S.plan.instructions.prefixWidth + ∑ prior : Fin C.levels, if prior < t then
        6 * C.scalarTapeWidth I + ((S.plan.instructions.levels prior).selectors.map fun node =>
          node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum else 0)
    (fit : C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    H.fieldRows t = ⟨fun i => (coins.2 t).1 (finProdFinEquiv ((0 : Fin 3), i)),
      fun i => (coins.2 t).1 (finProdFinEquiv ((1 : Fin 3), i)),
      fun i => (coins.2 t).1 (finProdFinEquiv ((2 : Fin 3), i))⟩ := by
  let width := C.scalarTapeWidth I
  have hstart : (H.encryption.pk.instructions.levels t).rowStart = (S.plan.instructions.levels t).rowStart :=
    congrArg (fun pk : PublicKey C I => (pk.instructions.levels t).rowStart) H.publicKey_eq
  have read (r : Fin 3) (i : Fin 2) :
      (((H.encryption.pk.quad t).group.draw
        (tapeWord width ((H.encryption.pk.instructions.levels t).rowStart + (2 * r.val + i.val) * width)
          H.encryption.tape)).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
        (coins.2 t).1 (finProdFinEquiv (r, i)) := by
    rw [encodedDraw_value _ _ (H.encodedGroup_eq t), hstart, hTape]
    have index : 2 * r.val + i.val = (finProdFinEquiv (r, i)).val := by
      rw [finProdFinEquiv_apply_val, Nat.add_comm]
    rw [index]
    exact (congrArg (fun b : def_bits width => (modPDraw b :
      C.pairing.Scalar (C.groupIndex I) (S.groups t)))
      (packEncryptionTape_readRow S coins t (finProdFinEquiv (r, i)) atLevel)).trans
      (modPDraw_pairingNatWord fit _)
  dsimp only [fieldRows, EncryptionState.rows, quadDrawRows]
  exact (QuadEncTape.mk.injEq ..).mpr
    ⟨funext (read 0), funext (read 1), funext (read 2)⟩

end OrderHonestState

end Obfuscation.FE1

end
