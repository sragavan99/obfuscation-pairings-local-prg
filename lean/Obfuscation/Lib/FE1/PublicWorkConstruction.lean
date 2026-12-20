module

public import Obfuscation.Defs.FE1.Setup
public import Obfuscation.Defs.Bilinear.ConstructionLists
import Obfuscation.Lib.Bilinear.DirectLength
import Obfuscation.Lib.Bilinear.LevelListTotal
import Obfuscation.Lib.Bilinear.ForestStateLaw
import Obfuscation.Proofs.lem_dims
import Obfuscation.Proofs.lem_group_params
import Obfuscation.Proofs.lem_list_length
import Obfuscation.Lib.FE1.DescentLayoutLaw
public import Obfuscation.Lib.FE1.PublicWorkSizes
import Obfuscation.Lib.FE1.InstructionReadout
import Obfuscation.Lib.FE1.InstructionOffsets
import Obfuscation.Lib.FE1.SelectorOrderLaw
import Obfuscation.Lib.FE1.Dimensions

/-!
Outside Lean: Mathlib's `PMF.support_nonempty`, `Nat.card_le_card_of_injective`,
`Fintype.card_fun`, `Real.rpow_logb`, and the finite-sum and cast laws.
Uses cslib-frontier's `PrimeOrderGroupFamily.card_carrier`.

Checks that the concrete public FE descent plan uses the bilinear constructor
and inherits the aggregate bound on the padded base lists.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling Sharing OpenPower
open scoped BigOperators

variable {C : Configuration} {I : Instance}

private theorem templateCount_positive (q ellP W h S₀ : ℕ) :
    0 < templateCount q ellP W h S₀ := by
  let scalar : Scalar q ellP := ⟨0, by unfold AM wireScalars Routing.D ellM; positivity⟩
  let bit : Fin (maskWidth ellP W) := ⟨0, by unfold maskWidth; positivity⟩
  let slot := maskType scalar bit
  exact Nat.zero_lt_of_lt (templateOrdinal q ellP W h S₀ (.inr (0, slot))).isLt

private theorem sourceOne_order_le (F : def_pairing) (κ : ℕ) (d : F.Desc κ) :
    F.order κ d ≤ 2 ^ F.elementLength .one κ := by
  let code := (F.format κ).encode .one d
  have bound := Nat.card_le_card_of_injective code ((F.format κ).encode_injective .one d)
  rw [show Nat.card (F.Carrier .one κ d) = F.order κ d from F.family.G₀.card_carrier (F.publicDesc κ d)] at bound
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using bound

private theorem groupOrder_envelope (valid : C.Valid) (shape : C.ValidInstance I)
    (d : C.pairing.Desc (C.groupIndex I)) (support : d ∈ (C.pairing.setup (C.groupIndex I)).support) :
    let κ := C.groupIndex I
    let M := C.matrixSide I
    let p := C.pairing.order κ d
    4 * M < p ∧ p < 2 ^ C.orderBits I ∧
      2 ^ (Nat.clog 2 (2 * M + 2) + 1) ≤ p ∧ p < 2 ^ (C.pairing.elementLength .one κ + 1) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let p := F.order κ d
  let M := C.matrixSide I
  let W := C.groupW I
  let e := Nat.clog 2 (2 * M + 2) + 1
  have hm : M = I.matrixWidth C.generator C.compression C.constants := I.routingWidth_eq .. 
  have hp : (0 : ℝ) < p := by
    exact_mod_cast Nat.zero_lt_two.trans_le ((F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d))
  have groupFacts := lem_group_params C.implementation C.generator C.compression C.constants I C.groupExponent
    valid.2.1 shape valid.2.2.1
  obtain ⟨scale, _, margin, upper⟩ := groupFacts.2.2 d support
  have bound : e ≤ W := by
    dsimp only [e, W, Configuration.groupW, Instance.groupW]
    rw [hm]
    have positive := I.innerY_pos C.generator C.compression C.constants
    omega
  have scaleLarge : (W : ℝ) ≤ 2 * (W : ℝ) ^ (4 * C.groupExponent) := by
    have one : (1 : ℝ) ≤ W := by exact_mod_cast ((by decide : 1 ≤ 32).trans groupFacts.2.1)
    have exp : 1 ≤ 4 * C.groupExponent := by
      have := valid.2.2.1
      omega
    calc
      _ ≤ (W : ℝ) ^ (4 * C.groupExponent) := by
        simpa only [pow_one] using pow_le_pow_right₀ one exp
      _ ≤ _ := by
        have nonnegative : 0 ≤ (W : ℝ) ^ (4 * C.groupExponent) := by positivity
        linarith only [nonnegative]
  have lowerLog : (e : ℝ) ≤ Real.logb 2 p :=
    (Nat.cast_le.mpr bound).trans (scaleLarge.trans scale)
  have lower : 2 ^ e ≤ p := by
    have exactOrder : (2 : ℝ) ^ Real.logb 2 p = (p : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hp
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) lowerLog
    rw [exactOrder, Real.rpow_natCast] at h
    exact_mod_cast h
  refine ⟨by simpa only [← hm] using margin, upper, lower, ?_⟩
  exact (sourceOne_order_le F κ d).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

private theorem publicWork_construction_setup (valid : C.Valid) (shape : C.ValidInstance I) :
    Setup C.levels (C.matrixSide I) (C.nativeLength I) (alpha C.generator) := by
  have density : (C.nativeLength I : ℝ) ≤ (C.matrixSide I : ℝ) ^ (1 - alpha C.generator) := by
    rw [show C.matrixSide I = I.matrixWidth C.generator C.compression C.constants from I.routingWidth_eq ..]
    exact (lem_dims C.generator C.compression C.constants I shape).2.2.2.1.le
  exact ⟨C.levels_pos valid, Nat.two_pow_pos _, C.nativeLength_pos I, C.alpha_pos, C.alpha_lt_one, density⟩

/-- The construction used to charge the FE public plan. Its groups supply the digit bounds. -/
@[no_expose] def publicWork_construction (valid : C.Valid) (shape : C.ValidInstance I) (rows : C.Rows I) :
    ConstructionInputs C.levels (C.matrixSide I) (C.nativeLength I) (alpha C.generator) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let template := templateCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I)
  let d := Classical.choose (F.setup κ).support_nonempty
  have supp : d ∈ (F.setup κ).support := Classical.choose_spec (F.setup κ).support_nonempty
  have groupFacts := groupOrder_envelope valid shape d supp
  exact
    { setup := publicWork_construction_setup valid shape
      powerOfTwo := by
        change (2 ^ C.gridLog I).isPowerOfTwo
        generalize C.gridLog I = q
        induction q with
        | zero => exact Nat.isPowerOfTwo_one
        | succ q ih =>
          rw [pow_succ]
          exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo ih
      templateCount := template
      templateCount_pos := templateCount_positive _ _ _ _ _
      encodingLength₁ := F.elementLength .one κ
      encodingLength₂ := F.elementLength .two κ
      pBits := C.orderBits I
      groupOrder := fun _ => F.order κ d
      groupOrder_prime := fun _ => F.family.G₀.prime_order (F.publicDesc κ d)
      groupOrder_bounds := fun _ => ⟨groupFacts.1, groupFacts.2.1⟩
      groupOrder_payload_bounds := fun _ => groupFacts.2.2
      addresses := fun i => patternAddress
        ((templateOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
          (C.sharingIndex I) (C.formulaBound I)).symm i) rows (C.nativeLength_pos I) }

theorem publicWork_construction_rootCount (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) :
    (publicWork_construction valid shape rows).rootCount =
      rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I) C.generator.arity := by
  unfold ConstructionInputs.rootCount rootCount
  rfl

theorem publicWork_construction_addresses (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) (i : Fin (publicWork_construction valid shape rows).rootCount) :
    (publicWork_construction valid shape rows).rootAddresses i =
      rootAddress (q := C.gridLog I) (ellP := C.scalarTapeWidth I) (W := C.groupW I)
        (h := C.sharingIndex I) (S₀ := C.formulaBound I) (arity := C.generator.arity)
        rows (C.nativeLength_pos I) (Fin.cast (publicWork_construction_rootCount valid shape rows) i) := by
  rfl

private theorem publicWork_descent_eq (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) (hk : 0 < C.levels) :
    let c := publicWork_construction valid shape rows
    C.descentPlan I rows hk =
      (⟨c.schedule, hk, c.setup.rows_pos, constructionAdmissible hk C.alpha_pos C.alpha_lt_one,
        c.rootAddresses, c.invocationRule, by classical exact decide c.direct⟩ : C.Plan I) := by
  classical
  dsimp only
  unfold Configuration.descentPlan DescentPlan.forSchedule
  congr 1

private theorem publicWork_baseCounts_direct (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) (hk : 0 < C.levels) (hd : (publicWork_construction valid shape rows).direct) :
    let c := publicWork_construction valid shape rows
    let D := C.descentPlan I rows hk
    (∑ t : Fin C.levels, (D.rawFirstCount t.val + D.rawSecondCount t.val)) ≤
      c.directListTotal (fun _ _ _ _ => 0) := by
  classical
  dsimp only
  rw [publicWork_descent_eq valid shape rows hk]
  apply Finset.sum_le_sum
  intro t _
  simp only [DescentPlan.rawFirstCount, DescentPlan.rawSecondCount, ConstructionInputs.directLists,
    decide_eq_true hd, ite_true]
  split
  · simp [padListToThree, List.length_flatMap, List.finRange, List.sum_ofFn, pow_two,
      Nat.mul_comm, Nat.mul_assoc]
    rw [publicWork_construction_rootCount valid shape rows]
    omega
  · simp [padListToThree]

private theorem publicWork_baseCounts_recursive (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) (hk : 0 < C.levels) (hd : ¬ (publicWork_construction valid shape rows).direct) :
    let c := publicWork_construction valid shape rows
    let D := C.descentPlan I rows hk
    (∑ t : Fin C.levels, (D.rawFirstCount t.val + D.rawSecondCount t.val)) ≤ c.listLengthBound := by
  classical
  let c := publicWork_construction valid shape rows
  obtain ⟨admissible, hbound⟩ := (lem_list_length c).2.2 hd
  let X : c.RootArrays := fun _ _ _ _ => 0
  let weights : c.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
  have hX : c.BitRoots X := fun _ _ _ _ => Or.inl rfl
  let D := C.descentPlan I rows hk
  have hDirect : D.direct = false := by
    dsimp only [D]
    rw [publicWork_descent_eq valid shape rows hk]
    exact decide_eq_false hd
  have hForest : D.forestShapes = c.forestShape admissible := by
    unfold DescentPlan.forestShapes
    rw [hDirect]
    rfl
  refine (hbound X weights hX).trans' ?_
  apply Nat.cast_le.mpr
  refine le_trans ?_ (c.levelLists_le_recursiveListTotal admissible X weights hX)
  let counts (t : ℕ) := D.rawFirstCount t + D.rawSecondCount t
  change (∑ t : Fin C.levels, counts t.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro t _
  simp only [counts, DescentPlan.rawFirstCount, DescentPlan.rawSecondCount, hDirect, Bool.false_eq_true, ite_false,
    DescentPlan.levelLayout, DescentPlan.levelAddresses, hForest]
  exact congrArg (fun nodes =>
    (descentLevelLayout D.schedule (c.forestShape admissible) t).firstCount (C.nativeLength I) +
      (descentLevelLayout D.schedule nodes t).secondCount D.schedule
        (descentLevelAddresses D.schedule D.addresses nodes t)) hForest

theorem publicWork_baseCounts (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) (hk : 0 < C.levels) :
    let c := publicWork_construction valid shape rows
    let D := C.descentPlan I rows hk
    (↑(∑ t : Fin C.levels, (D.rawFirstCount t.val + D.rawSecondCount t.val)) : ℝ) ≤
      c.listLengthBound := by
  classical
  dsimp only
  by_cases hd : (publicWork_construction valid shape rows).direct
  · exact (Nat.cast_le.mpr (publicWork_baseCounts_direct valid shape rows hk hd)).trans
      ((publicWork_construction valid shape rows).directListTotal_le_bound _ hd)
  · exact publicWork_baseCounts_recursive valid shape rows hk hd

private theorem sum_filterMap_le {α β : Type} (l : List α) (f : α → Option β)
    (a : α → ℕ) (b : β → ℕ) (h : ∀ x y, f x = some y → b y ≤ a x) :
    ((l.filterMap f).map b).sum ≤ (l.map a).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    split
    · exact ih.trans (Nat.le_add_left _ _)
    · rename_i y hy
      exact Nat.add_le_add (h x y hy) ih

private def shapeMass {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (shape : ForestNodeShape k M roots pBits) : ℕ :=
  if h : shape.round.val < k - 1 then
    let ν : Step k := ⟨shape.round.val, h⟩
    let a := D.addresses shape.address.root
    digitBase (D.schedule.r M ν) * (gridCount D.schedule ν a shape.shape * matchingCount D.schedule ν M)
  else 0

private theorem selectorMass_eq_shapeMass {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (t : ℕ) {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t)
    (offsets : DescentPlan.Offsets) :
    (D.nodeInstructions t node offsets).publicWorkMass = shapeMass D (D.nodeAt node) := by
  have round := (D.selectionNode_data hn).2.1
  have h : (D.nodeAt node).round.val < k - 1 := by rw [round]; exact node.2.isLt
  have step : (⟨(D.nodeAt node).round.val, h⟩ : Step k) = node.2 :=
    Fin.ext (congrArg (fun i : Fin k => i.val) round)
  simp only [shapeMass, dite_eq_left h, step, SelectionInstructions.publicWorkMass,
    SelectionInstructions.triples, DescentPlan.nodeInstructions, DescentPlan.grids, DescentPlan.matchings,
    selectorNodeGridOrder_length, selectorNodeMatchingOrder_length, DescentPlan.nodeAddresses]

private theorem selectorMass_sum {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ellP t start : ℕ) :
    (((D.selectorInstructions F κ ellP t start).1).map SelectionInstructions.publicWorkMass).sum ≤
      (D.forestShapes.map (shapeMass D)).sum := by
  classical
  rw [(D.selectorInstructions_emit F κ ellP t start).1]
  let b (node : D.SelectionNode) := (D.nodeInstructions t node (0, 0, 0, 0)).publicWorkMass
  have emit (nodes : List D.SelectionNode) (offsets : DescentPlan.Offsets) :
      ((D.emitSelectors F κ ellP t nodes offsets).map SelectionInstructions.publicWorkMass).sum =
        (nodes.map b).sum := by
    induction nodes generalizing offsets with
    | nil => rfl
    | cons node nodes ih =>
      rw [DescentPlan.emitSelectors, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      rfl
  rw [emit]
  let f (i : Fin D.forestShapes.length) : Option D.SelectionNode :=
    let node := D.forestShapes.get i
    if round : node.round.val < k - 1 then
      let ν : Step k := ⟨node.round.val, round⟩
      if node.address.level == t &&
          privateSumCount D.schedule ν (D.addresses node.address.root) node.shape != 0 then
        some (i, ν) else none
    else none
  let cost (i : Fin D.forestShapes.length) := shapeMass D (D.forestShapes.get i)
  have h := sum_filterMap_le (List.finRange D.forestShapes.length) f cost b (fun i node hi => by
    have hn : node ∈ D.selectionNodes t := List.mem_filterMap.mpr ⟨i, List.mem_finRange i, hi⟩
    have hIndex : node.1 = i := by
      dsimp only [f] at hi
      split at hi
      · split at hi
        · cases hi
          rfl
        · contradiction
      · contradiction
    dsimp only [b]
    rw [selectorMass_eq_shapeMass D t hn, DescentPlan.nodeAt, hIndex])
  change ((D.selectionNodes t).map b).sum ≤ _ at h
  refine h.trans_eq ?_
  rw [List.finRange, List.map_ofFn, Function.comp_def]
  exact congrArg List.sum (List.ofFn_getElem_eq_map _ _)

private theorem shapeMass_le_nodeListCost {k M m : ℕ} {α : ℝ}
    (c : ConstructionInputs k M m α) (D : DescentPlan k M m c.rootCount c.pBits)
    (schedule : D.schedule = c.schedule) (addresses : D.addresses = c.rootAddresses)
    (node : c.Node) : shapeMass D node.publicShape ≤ c.nodeListCost node := by
  unfold shapeMass ConstructionInputs.nodeListCost
  simp only [ForestNode.publicShape, schedule, addresses]
  split
  · simp only [ConstructionInputs.nodeSelectorCharges, selectorCharges]
    split
    · rename_i hz
      simp [hz, SelectorCharges.total]
    · simp only [SelectorCharges.total]
      omega
  · exact Nat.zero_le _

private theorem publicWork_selectorCounts (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) (hk : 0 < C.levels) (t start : ℕ) :
    let c := publicWork_construction valid shape rows
    let D := C.descentPlan I rows hk
    (↑((((D.selectorInstructions C.pairing (C.groupIndex I) (C.scalarTapeWidth I) t start).1).map
        SelectionInstructions.publicWorkMass).sum) : ℝ) ≤ c.listLengthBound := by
  classical
  let c := publicWork_construction valid shape rows
  let D : DescentPlan C.levels (C.matrixSide I) (C.nativeLength I) c.rootCount c.pBits :=
    C.descentPlan I rows hk
  have schedule : D.schedule = c.schedule := by rfl
  have addresses : D.addresses = c.rootAddresses := by rfl
  refine (Nat.cast_le.mpr (selectorMass_sum D _ _ _ t start)).trans ?_
  by_cases hd : c.direct
  · have hDirect : D.direct = true := by
      dsimp only [D]
      rw [publicWork_descent_eq valid shape rows hk]
      exact decide_eq_true hd
    simp only [DescentPlan.forestShapes, hDirect, ite_true, List.map_nil, List.sum_nil, Nat.cast_zero]
    unfold ConstructionInputs.listLengthBound
    positivity
  · obtain ⟨admissible, hbound⟩ := (lem_list_length c).2.2 hd
    let X : c.RootArrays := fun _ _ _ _ => 0
    let weights : c.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
    have hX : c.BitRoots X := fun _ _ _ _ => Or.inl rfl
    have hDirect : D.direct = false := by
      dsimp only [D]
      rw [publicWork_descent_eq valid shape rows hk]
      exact decide_eq_false hd
    have hForest : D.forestShapes = forestPublicShape (c.forest admissible X weights) := by
      unfold DescentPlan.forestShapes
      rw [hDirect]
      exact (descentForest_shape_eq c.rootAddresses c.invocationRule weights c.setup.rounds_pos
        c.setup.rows_pos admissible X).symm
    refine (hbound X weights hX).trans' ?_
    apply Nat.cast_le.mpr
    rw [hForest, forestPublicShape, List.map_map]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact List.sum_le_sum (fun node _ => shapeMass_le_nodeListCost c D schedule addresses node)

theorem publicWork_instructionMass (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) (hk : 0 < C.levels) :
    let c := publicWork_construction valid shape rows
    ((publicPlan C I rows hk).instructions.publicWorkMass : ℝ) ≤
      1 + C.levels + (1 + C.levels) * c.listLengthBound := by
  classical
  let c := publicWork_construction valid shape rows
  let D := C.descentPlan I rows hk
  let ins := (publicPlan C I rows hk).instructions
  let selectorMass (t : Fin C.levels) := ((ins.levels t).selectors.map SelectionInstructions.publicWorkMass).sum
  have base : (↑(∑ t : Fin C.levels, (D.rawFirstCount t.val + D.rawSecondCount t.val)) : ℝ) ≤
      c.listLengthBound := publicWork_baseCounts valid shape rows hk
  have selector (t : Fin C.levels) : (selectorMass t : ℝ) ≤ c.listLengthBound :=
    publicWork_selectorCounts valid shape rows hk t.val ((ins.levels t).rowStart + 6 * C.scalarTapeWidth I)
  have first (t : Fin C.levels) : (ins.levels t).first.size = D.rawFirstCount t.val :=
    D.firstProducts_size _ _ _
  have second (t : Fin C.levels) : (ins.levels t).second.size = D.rawSecondCount t.val :=
    D.secondProducts_size _ _ _
  have mass :
      ins.publicWorkMass = 1 + C.levels + (∑ t : Fin C.levels,
        (D.rawFirstCount t.val + D.rawSecondCount t.val)) + ∑ t, selectorMass t := by
    unfold InstructionList.publicWorkMass
    simp only [first, second, Nat.add_assoc 1, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, selectorMass]
    ac_rfl
  change (ins.publicWorkMass : ℝ) ≤ _
  rw [mass]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at base ⊢
  have total := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => selector t)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  linarith only [base, total]

theorem publicWork_listLengthBound_eq (valid : C.Valid) (shape : C.ValidInstance I)
    (rows : C.Rows I) :
    let ell₁ := C.pairing.elementLength .one (C.groupIndex I)
    let ell₂ := C.pairing.elementLength .two (C.groupIndex I)
    let templates := templateCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)
    (publicWork_construction valid shape rows).listLengthBound =
      6 * (C.levels : ℝ) + (totalLengthConstant C.levels : ℝ) * listFactor ell₁ ell₂ *
        ((templates * 2 ^ C.levels : ℕ) : ℝ) * (forestFactor ell₁ ell₂ (C.orderBits I) : ℝ) ^ (C.levels - 1) *
        (C.matrixSide I : ℝ) ^ (2 - gamma C.generator) := by
  unfold ConstructionInputs.listLengthBound
  rfl

end Obfuscation.FE1

end
