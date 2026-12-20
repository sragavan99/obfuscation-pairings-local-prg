module

public import Obfuscation.Lib.FE1.PaddedRootAdviceGeometry
import Mathlib.Data.List.Dedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
Outside Lean: cslib-frontier's `mapWithInput`, `mergeSortWithInput`, `dedup` and
`listGetDWithInput`, and mathlib's finite ordinals and sorted-list permutation laws.
Checks the six numerical reads in the exact order of `paddedTemplateSlot`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower Sharing Turing.MultiTapeTM ComputableInPolyTime

abbrev RawRootSlotInput := RootAdviceDimensions × ℕ
abbrev rawRootSlotInputEncoding : RawRootSlotInput ↪ List Bool := encProd rootAdviceDimensionsEncoding encUnary
abbrev rawRootSlotsEncoding : List RawRootSlot ↪ List Bool := encList rawRootSlotEncoding

abbrev RawRootEmissionInput := RootAdviceDimensions × RawRootEmission
abbrev rawRootEmissionInputEncoding : RawRootEmissionInput ↪ List Bool :=
  encProd rootAdviceDimensionsEncoding rawRootEmissionEncoding

def rawRootMaskSlots (p : RawRootEmissionInput) : List RawRootSlot :=
  let (d, f, position, v) := p
  let term := rawRootTermVertexAt d v
  let inner := term.1.1
  let left := (term.2.1, rawRootMaskType d f position.1 inner.1, 0)
  let right := (term.2.2.2, rawRootMaskType d f inner.2 (d.padding + 1), 0)
  left :: (if decide (inner.2 < d.padding + 1) then [right] else [])

theorem computable_rawRootMaskSlots : ComputableInPolyTime rawRootMaskSlots rawRootEmissionInputEncoding rawRootSlotsEncoding := by
  let p := id' (encIn := rawRootEmissionInputEncoding)
  have term := computable_rawRootTermVertexAt.comp (p.fst'.prod p.snd'.snd'.snd')
  have inner := term.fst'.fst'
  have size := unary_add' (computable_rootAdvicePadding.comp p.fst') (const 1)
  have left := term.snd'.fst'.prod ((computable_rawRootMaskType p.fst' p.snd'.fst'
    p.snd'.snd'.fst'.fst' inner.fst').prod (const (encOut := encUnary) 0))
  have right := term.snd'.snd'.snd'.prod ((computable_rawRootMaskType p.fst' p.snd'.fst'
    inner.snd' size).prod (const (encOut := encUnary) 0))
  exact left.cons' ((unary_lt' inner.snd' size).ite' (right.cons' (const [])) (const []))

theorem rawRootMaskSlots_mem {q ell W h S X : ℕ}
    (f : Fin (encodedBitCount q ell W (h + 1))) (position : SharingPosition (formulaPaddingIndex S))
    (term : TermVertex (formulaPaddingIndex S) h (JLoc q ell W)) (slot : RawRootSlot) :
    slot ∈ rawRootMaskSlots ((q, ell, W, h, S, X, Routing.M q), f.val, (position.1.val, position.2.val),
      (scalarVertexOrdinal _ _ _ (.inl term)).val) ↔
      ∃ s ∈ templateMaskSlots (S₀ := S) f position (.inl term), rawRootSlot s = slot := by
  obtain ⟨⟨⟨row, col⟩, middle⟩, a, b, c⟩ := term
  rw [rawRootMaskSlots, rawRootTermVertexAt_eq]
  let size := formulaPaddingIndex S + 1
  let right (i : Fin size) : TemplateSlot q ell W h S := (c, formulaMaskSlot (S₀ := S) f (i, Fin.last size), none)
  let left : TemplateSlot q ell W h S := (a, formulaMaskSlot (S₀ := S) f (position.1, row.castSucc), none)
  have hl : rawRootMaskType (q, ell, W, h, S, X, Routing.M q) f.val position.1.val row.val = left.2.1.val :=
    rawRootMaskType_eq f (position.1, row.castSucc)
  dsimp only [Prod.fst, Prod.snd, RootAdviceDimensions.padding]
  refine Fin.lastCases ?_ (fun i => ?_) col
  · simp only [Fin.val_last, templateMaskSlots, lt_irrefl, decide_false, Bool.false_eq_true, ite_false, Fin.lastCases_last,
      Option.toFinset_none, Finset.mem_insert, Finset.notMem_empty, or_false, List.mem_singleton, hl]
    exact ⟨fun eq => ⟨left, rfl, eq.symm⟩, fun ⟨_, rfl, eq⟩ => eq.symm⟩
  · have hr : rawRootMaskType (q, ell, W, h, S, X, Routing.M q) f.val i.val
        (formulaPaddingIndex (RootAdviceDimensions.formulaBound (q, ell, W, h, S, X, Routing.M q)) + 1) =
        (right i).2.1.val := rawRootMaskType_eq f (i, Fin.last size)
    simp only [Fin.val_castSucc, templateMaskSlots, i.isLt, decide_true, ite_true, hl, hr, Fin.lastCases_castSucc,
      Option.toFinset_some, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨left, Or.inl rfl, rfl⟩
      · exact ⟨right i, Or.inr rfl, rfl⟩
    · rintro ⟨s, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

def rootAdviceWireLocals (d : RootAdviceDimensions) : ℕ := wireVariableCount d.q d.draw

theorem computable_rootAdviceWireLocals :
    ComputableInPolyTime rootAdviceWireLocals rootAdviceDimensionsEncoding encUnary :=
  unary_mul' (unary_add' (const 1) (unary_mul' (const 2) (fst encUnary _))) computable_rootAdviceWireCoins

def rawRootLocalSlot (d : RootAdviceDimensions) (share localOrdinal : ℕ) : RawRootSlot :=
  if localOrdinal < rootAdviceWireLocals d then
    let pair := rootOrdinalPair (wireCoinCount d.q d.draw) localOrdinal
    (share, pair.2, pair.1)
  else (share, wireCoinCount d.q d.draw + (localOrdinal - rootAdviceWireLocals d), 0)

theorem computable_rawRootLocalSlot {α : Type} {enc : α ↪ List Bool}
    {d : α → RootAdviceDimensions} {share localOrdinal : α → ℕ}
    (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding)
    (hs : ComputableInPolyTime share enc encUnary) (ho : ComputableInPolyTime localOrdinal enc encUnary) :
    ComputableInPolyTime (fun p => rawRootLocalSlot (d p) (share p) (localOrdinal p)) enc rawRootSlotEncoding := by
  have wires := computable_rootAdviceWireLocals.comp hd
  have coins := computable_rootAdviceWireCoins.comp hd
  have pair := computable_rootOrdinalPair coins ho
  apply ((unary_lt' ho wires).ite' (hs.prod (pair.snd'.prod pair.fst'))
    (hs.prod ((unary_add' coins (unary_sub' ho wires)).prod (const 0)))).of_enc_eq
  intro p
  by_cases h : localOrdinal p < rootAdviceWireLocals (d p) <;> simp [rawRootLocalSlot, h]

def rawRootMiddleSlots (p : RawRootEmissionInput) : List RawRootSlot :=
  let (d, _, _, v) := p
  let term := rawRootTermVertexAt d v
  let t := term.1.2
  if t == 0 then [] else [rawRootLocalSlot d term.2.2.1 (t - 1)]

theorem computable_rawRootMiddleSlots :
    ComputableInPolyTime rawRootMiddleSlots rawRootEmissionInputEncoding rawRootSlotsEncoding := by
  let p := id' (encIn := rawRootEmissionInputEncoding)
  have term := computable_rawRootTermVertexAt.comp (p.fst'.prod p.snd'.snd'.snd')
  have t := term.fst'.snd'
  have slot := computable_rawRootLocalSlot p.fst' term.snd'.snd'.fst' (unary_sub' t (const 1))
  exact (unary_beq t (const 0)).ite' (const []) (slot.cons' (const []))

theorem rawRootMiddleSlots_eq {q ell W h S X : ℕ} (f row col : ℕ)
    (term : TermVertex (formulaPaddingIndex S) h (JLoc q ell W)) :
    rawRootMiddleSlots ((q, ell, W, h, S, X, Routing.M q), f, (row, col), (scalarVertexOrdinal _ _ _ (.inl term)).val) =
      ((templateMiddleSlot (q := q) (ellP := ell) (W := W) (h := h) (S₀ := S) (.inl term)).map rawRootSlot).toList := by
  obtain ⟨⟨pos, t⟩, a, b, c⟩ := term
  rw [rawRootMiddleSlots, rawRootTermVertexAt_eq]
  refine Fin.cases ?_ (fun i => ?_) t
  · rfl
  · simp only [Fin.val_succ, beq_iff_eq, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel, templateMiddleSlot, Fin.cases_succ]
    let e : Fin (wireVariableCount q ell) ⊕ Fin (maskTypeCount q ell W) ≃ Fin (JLoc q ell W) := finSumFinEquiv
    obtain ⟨v, rfl⟩ := e.surjective i
    cases v with
    | inl wire =>
      let we := wireVariableEquiv q ell
      obtain ⟨⟨off, coin⟩, rfl⟩ := we.surjective wire
      have wVal : (we (off, coin)).val < wireVariableCount q ell := (we (off, coin)).isLt
      have wPair : rootOrdinalPair (wireCoinCount q ell) (we (off, coin)).val =
          ((offsetEquiv q off).val, coin.val) := rootOrdinalPair_prod ((offsetEquiv q) off, coin)
      have ei : e.symm (e (.inl (we (off, coin)))) = .inl (we (off, coin)) := e.symm_apply_apply _
      change [rawRootLocalSlot (q, ell, W, h, S, X, Routing.M q) b.val (e (.inl (we (off, coin)))).val] =
        ((shareRead (slotPrefixFits q ell W h S) b (match e.symm (e (.inl (we (off, coin)))) with
          | .inl w => .inl (we.symm w)
          | .inr m => .inr (b, m))).map
            (fun x : Fin (outputTypeCount q ell W h S) × Routing.Offset q => (b, x.1, x.2)) |>.map rawRootSlot).toList
      rw [ei]
      simp only [we.symm_apply_apply]
      change [rawRootLocalSlot (q, ell, W, h, S, X, Routing.M q) b.val (we (off, coin)).val] = _
      have wFit : (we (off, coin)).val < rootAdviceWireLocals (q, ell, W, h, S, X, Routing.M q) := wVal
      rw [rawRootLocalSlot, ite_eq_left wFit]
      change [(b.val, (rootOrdinalPair (wireCoinCount q ell) (we (off, coin)).val).2,
        (rootOrdinalPair (wireCoinCount q ell) (we (off, coin)).val).1)] = _
      rw [wPair]
      rfl
    | inr mask =>
      have ei : e.symm (e (.inr mask)) = .inr mask := e.symm_apply_apply _
      change [rawRootLocalSlot (q, ell, W, h, S, X, Routing.M q) b.val (e (.inr mask)).val] =
        ((shareRead (slotPrefixFits q ell W h S) b (match e.symm (e (.inr mask)) with
          | .inl w => .inl ((wireVariableEquiv q ell).symm w)
          | .inr m => .inr (b, m))).map
            (fun x : Fin (outputTypeCount q ell W h S) × Routing.Offset q => (b, x.1, x.2)) |>.map rawRootSlot).toList
      rw [ei]
      change [rawRootLocalSlot (q, ell, W, h, S, X, Routing.M q) b.val
        (wireVariableCount q ell + mask.val)] = _
      have ge : ¬wireVariableCount q ell + mask.val <
          rootAdviceWireLocals (q, ell, W, h, S, X, Routing.M q) :=
        Nat.not_lt_of_ge (Nat.le_add_right (wireVariableCount q ell) mask.val)
      rw [rawRootLocalSlot, ite_eq_right ge]
      change [(b.val, wireCoinCount q ell + (wireVariableCount q ell + mask.val - wireVariableCount q ell), 0)] = _
      simp only [Nat.add_sub_cancel_left, shareRead]
      rfl

def rawRootEdgeSlots (p : RawRootEmissionInput) : List RawRootSlot :=
  let (d, f, pos, v) := p
  (rawRootIncidentEdges d v).map fun pair => (pair.1, rawRootEdgeType d f pos.1 pos.2 pair.2, 0)

theorem computable_rawRootEdgeSlots : ComputableInPolyTime rawRootEdgeSlots rawRootEmissionInputEncoding rawRootSlotsEncoding := by
  let p := id' (encIn := rawRootEmissionInputEncoding)
  let pairEnc := encProd encUnary encUnary
  let a := id' (encIn := encProd rawRootEmissionInputEncoding pairEnc)
  have raw := a.fst'
  have pos := raw.snd'.snd'.fst'
  have typ := computable_rawRootEdgeType raw.fst' raw.snd'.fst' pos.fst' pos.snd' a.snd'.snd'
  exact mapWithInput (computable_rawRootIncidentEdges.comp (p.fst'.prod p.snd'.snd'.snd'))
    (f := fun p pair => (pair.1, rawRootEdgeType p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 pair.2, 0))
    (a.snd'.fst'.prod (typ.prod (const 0)))

theorem rawRootEdgeSlots_mem {q ell W h S X : ℕ}
    (f : Fin (encodedBitCount q ell W (h + 1))) (position : SharingPosition (formulaPaddingIndex S))
    (v : ScalarVertex (formulaPaddingIndex S) h (JLoc q ell W)) (slot : RawRootSlot) :
    slot ∈ rawRootEdgeSlots ((q, ell, W, h, S, X, Routing.M q), f.val, (position.1.val, position.2.val),
      (scalarVertexOrdinal _ _ _ v).val) ↔
      ∃ s ∈ templateEdgeSlots (S₀ := S) f position v, rawRootSlot s = slot := by
  unfold rawRootEdgeSlots templateEdgeSlots
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨share, edge⟩, hit, eq⟩
    have bounds := rawRootIncidentEdges_bounds hit
    let u : Fin (h + 1) := ⟨share, bounds.1⟩
    let e := (treeEdgeIndex (connectorLeafCount (formulaPaddingIndex S) h (JLoc q ell W))).symm ⟨edge, bounds.2⟩
    have ei : (treeEdgeIndex _ e).val = edge := congrArg Fin.val ((treeEdgeIndex _).apply_symm_apply _)
    have mem : e ∈ incidentEdges u v := (rawRootIncidentEdges_mem (X := X) v u e).mp (by rw [ei]; exact hit)
    refine ⟨(u, formulaSlot (S₀ := S) f (.inr (position, e)), none), Finset.mem_image.mpr
      ⟨⟨u, e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem⟩, rfl⟩, ?_⟩
    rw [← eq]
    change (_, (formulaSlot (S₀ := S) f (.inr (position, e))).val, 0) =
      (_, rawRootEdgeType (q, ell, W, h, S, X, Routing.M q) f.val position.1.val position.2.val edge, 0)
    rw [← rawRootEdgeType_eq (X := X), ei]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨⟨u, e⟩, hm, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(u.val, (treeEdgeIndex _ e).val), (rawRootIncidentEdges_mem (X := X) v u e).mpr
      (Finset.mem_sigma.mp hm).2, ?_⟩
    simp only [rawRootEdgeType_eq]
    rfl

def rawRootEmissionSlots (p : RawRootEmissionInput) : List RawRootSlot :=
  (if decide (p.2.2.2 < rootAdviceTermCount p.1) then rawRootMaskSlots p ++ rawRootMiddleSlots p else []) ++
    rawRootEdgeSlots p

theorem computable_rawRootEmissionSlots :
    ComputableInPolyTime rawRootEmissionSlots rawRootEmissionInputEncoding rawRootSlotsEncoding := by
  let p := id' (encIn := rawRootEmissionInputEncoding)
  have term := unary_lt' p.snd'.snd'.snd' (computable_rootAdviceTermCount.comp p.fst')
  exact listAppend' (term.ite' (listAppend' computable_rawRootMaskSlots computable_rawRootMiddleSlots) (const []))
    computable_rawRootEdgeSlots

theorem rawRootEmissionSlots_mem {q ell W h S X : ℕ} (emission : Emission q ell W h S) (slot : RawRootSlot) :
    slot ∈ rawRootEmissionSlots ((q, ell, W, h, S, X, Routing.M q), emission.1.val,
      (emission.2.1.1.val, emission.2.1.2.val), (scalarVertexOrdinal _ _ _ emission.2.2).val) ↔
      ∃ s ∈ templateSlots (.inl emission), rawRootSlot s = slot := by
  obtain ⟨f, pos, v⟩ := emission
  unfold rawRootEmissionSlots templateSlots
  have test := rootAdviceVertex_lt_iff (q := q) (ell := ell) (W := W) (h := h) (S := S) (X := X) v
  cases v with
  | inl term =>
    simp only [test.mpr rfl, decide_true, ite_true, List.mem_append, Finset.mem_union,
      rawRootMaskSlots_mem, rawRootMiddleSlots_eq, rawRootEdgeSlots_mem, Option.mem_toList, Option.map_eq_some_iff,
      Option.mem_toFinset]
    constructor
    · rintro ((⟨s, hs, eq⟩ | ⟨s, hs, eq⟩) | ⟨s, hs, eq⟩)
      · exact ⟨s, Or.inl (Or.inl hs), eq⟩
      · exact ⟨s, Or.inl (Or.inr hs), eq⟩
      · exact ⟨s, Or.inr hs, eq⟩
    · rintro ⟨s, (hs | hs) | hs, eq⟩
      · exact Or.inl (Or.inl ⟨s, hs, eq⟩)
      · exact Or.inl (Or.inr ⟨s, hs, eq⟩)
      · exact Or.inr ⟨s, hs, eq⟩
  | inr connector =>
    have absent : ¬(scalarVertexOrdinal (formulaPaddingIndex S) h (JLoc q ell W) (.inr connector)).val <
        rootAdviceTermCount (q, ell, W, h, S, X, Routing.M q) := fun yes => Bool.false_ne_true (test.mp yes)
    simpa [absent, templateMaskSlots, templateMiddleSlot, Option.toFinset_none] using
      (rawRootEdgeSlots_mem (X := X) f pos (.inr connector) slot)

def rawRootTemplateCandidates (d : RootAdviceDimensions) (templateOrdinal : ℕ) : List RawRootSlot :=
  if decide (templateOrdinal < d.emitted) then
    rawRootEmissionSlots (d, rawRootEmissionAt d templateOrdinal)
  else
    let pair := rootOrdinalPair (maskTypeCount d.q d.draw d.group) (templateOrdinal - d.emitted)
    [(pair.1, wireCoinCount d.q d.draw + pair.2, 0)]

theorem computable_rawRootTemplateCandidates :
    ComputableInPolyTime (fun p : RawRootSlotInput => rawRootTemplateCandidates p.1 p.2)
      rawRootSlotInputEncoding rawRootSlotsEncoding := by
  let p := id' (encIn := rawRootSlotInputEncoding)
  have d := p.fst'
  have emitted := computable_rootAdviceEmitted.comp d
  have count := unary_mul' (computable_rootAdviceScalars.comp d) (computable_rootAdviceMaskWidth.comp d)
  have pair := computable_rootOrdinalPair count (unary_sub' p.snd' emitted)
  have typ := unary_add' (computable_rootAdviceWireCoins.comp d) pair.snd'
  exact (unary_lt' p.snd' emitted).ite'
    (computable_rawRootEmissionSlots.comp (d.prod computable_rawRootEmissionAt))
    ((pair.fst'.prod (typ.prod (const 0))).cons' (const []))

theorem rawRootTemplateCandidates_mem {q ell W h S X : ℕ} (template : Template q ell W h S) (slot : RawRootSlot) :
    slot ∈ rawRootTemplateCandidates (q, ell, W, h, S, X, Routing.M q)
      (templateOrdinal q ell W h S template).val ↔
        ∃ s ∈ templateSlots template, rawRootSlot s = slot := by
  cases template with
  | inl emission =>
    change slot ∈ rawRootTemplateCandidates (q, ell, W, h, S, X, Routing.M q) (emissionOrdinal q ell W h S emission).val ↔ _
    have yes : (emissionOrdinal q ell W h S emission).val < emittedTemplates q ell W h S := (emissionOrdinal _ _ _ _ _ emission).isLt
    unfold rawRootTemplateCandidates
    change slot ∈ (if decide ((emissionOrdinal q ell W h S emission).val < emittedTemplates q ell W h S) then _ else _) ↔ _
    rw [decide_eq_true yes, ite_eq_left rfl, rawRootEmissionAt_eq]
    exact rawRootEmissionSlots_mem emission slot
  | inr raw =>
    let E := emittedTemplates q ell W h S
    let O := (finProdFinEquiv raw).val
    change slot ∈ rawRootTemplateCandidates (q, ell, W, h, S, X, Routing.M q) (E + O) ↔ _
    unfold rawRootTemplateCandidates
    have ge : ¬ E + O < E := Nat.not_lt_of_ge (Nat.le_add_right E O)
    change slot ∈ (if decide (E + O < E) then _ else
      let pair := rootOrdinalPair (maskTypeCount q ell W) (E + O - E)
      [(pair.1, wireCoinCount q ell + pair.2, 0)]) ↔ _
    simp only [ge, decide_false, Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left, O, rootOrdinalPair_prod,
      templateSlots, Finset.mem_singleton, exists_eq_left, List.mem_singleton]
    exact eq_comm

def rawRootSlotCode (d : RootAdviceDimensions) (slot : RawRootSlot) : ℕ :=
  (slot.1 * d.types + slot.2.1) * (1 + Routing.bM d.q) + slot.2.2

theorem computable_rootAdviceOffsets :
    ComputableInPolyTime (fun d : RootAdviceDimensions => 1 + Routing.bM d.q) rootAdviceDimensionsEncoding encUnary :=
  unary_add' (const 1) (unary_mul' (const 2) (fst encUnary _))

theorem computable_rawRootSlotCode {α : Type} {enc : α ↪ List Bool}
    {d : α → RootAdviceDimensions} {slot : α → RawRootSlot}
    (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding)
    (hs : ComputableInPolyTime slot enc rawRootSlotEncoding) :
    ComputableInPolyTime (fun p => rawRootSlotCode (d p) (slot p)) enc encUnary :=
  unary_add' (unary_mul' (unary_add' (unary_mul' hs.fst' (computable_rootAdviceTypes.comp hd)) hs.snd'.fst')
    (computable_rootAdviceOffsets.comp hd)) hs.snd'.snd'

def rawRootSlotDecode (d : RootAdviceDimensions) (code : ℕ) : RawRootSlot :=
  let outer := rootOrdinalPair (1 + Routing.bM d.q) code
  let inner := rootOrdinalPair d.types outer.1
  (inner.1, inner.2, outer.2)

theorem computable_rawRootSlotDecode {α : Type} {enc : α ↪ List Bool}
    {d : α → RootAdviceDimensions} {code : α → ℕ}
    (hd : ComputableInPolyTime d enc rootAdviceDimensionsEncoding) (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime (fun p => rawRootSlotDecode (d p) (code p)) enc rawRootSlotEncoding := by
  have outer := computable_rootOrdinalPair (computable_rootAdviceOffsets.comp hd) hc
  have inner := computable_rootOrdinalPair (computable_rootAdviceTypes.comp hd) outer.fst'
  exact inner.fst'.prod (inner.snd'.prod outer.snd')

theorem rawRootSlotDecode_eq {q ell W h S X : ℕ} (slot : TemplateSlot q ell W h S) :
    rawRootSlotDecode (q, ell, W, h, S, X, Routing.M q) (slotCode slot) = rawRootSlot slot := by
  have eval : slotCode slot = (finProdFinEquiv
      (finProdFinEquiv (slot.1, slot.2.1), (offsetEquiv q) slot.2.2)).val := by
    simp only [slotCode, finProdFinEquiv_apply_val]
    ac_rfl
  rw [eval]
  unfold rawRootSlotDecode
  have outer := rootOrdinalPair_prod (finProdFinEquiv (slot.1, slot.2.1), (offsetEquiv q) slot.2.2)
  have inner := rootOrdinalPair_prod (slot.1, slot.2.1)
  change ((rootOrdinalPair _ (rootOrdinalPair (1 + Routing.bM q) _).1).1,
    (rootOrdinalPair _ (rootOrdinalPair (1 + Routing.bM q) _).1).2,
    (rootOrdinalPair (1 + Routing.bM q) _).2) = _
  rw [outer]
  exact congrArg (fun p => (p.1, p.2, (offsetEquiv q slot.2.2).val)) inner

theorem rootAdvice_slotCode_injective {q ell W h S : ℕ} :
    Function.Injective (slotCode (q := q) (ellP := ell) (W := W) (h := h) (S₀ := S)) := by
  intro a b eq
  apply rawRootSlot_injective
  rw [← rawRootSlotDecode_eq (X := 0) a, ← rawRootSlotDecode_eq (X := 0) b, eq]

def rawRootTemplateCodes (d : RootAdviceDimensions) (ordinal : ℕ) : List ℕ :=
  ((rawRootTemplateCandidates d ordinal).map (rawRootSlotCode d)).dedup.mergeSort (fun a b => decide (a ≤ b))

theorem computable_rawRootTemplateCodes :
    ComputableInPolyTime (fun p : RawRootSlotInput => rawRootTemplateCodes p.1 p.2)
      rawRootSlotInputEncoding (encList encUnary) := by
  let p := id' (encIn := encProd rawRootSlotInputEncoding rawRootSlotEncoding)
  have codes := mapWithInput (f := fun p slot => rawRootSlotCode p.1 slot)
    computable_rawRootTemplateCandidates (computable_rawRootSlotCode p.fst'.fst' p.snd')
  let comp := id' (encIn := encCapturedComparison rawRootSlotInputEncoding encUnary)
  exact mergeSortWithInput (r := fun (_ : RawRootSlotInput) (a b : ℕ) => a ≤ b)
    (dedup codes) (unary_le' comp.fst'.snd' comp.snd')
    (fun _ _ _ _ => Nat.le_trans) (fun _ => le_total)

theorem rawRootTemplateCodes_eq {q ell W h S X : ℕ} (template : Template q ell W h S) :
    rawRootTemplateCodes (q, ell, W, h, S, X, Routing.M q) (templateOrdinal _ _ _ _ _ template).val =
      (templateSlotList template).map slotCode := by
  have sour : (rawRootTemplateCodes (q, ell, W, h, S, X, Routing.M q)
      (templateOrdinal _ _ _ _ _ template).val).SortedLE := List.sortedLE_mergeSort
  have targ : ((templateSlotList template).map slotCode).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    exact List.pairwise_mergeSort' _ _
  have hn : (templateSlotList template).Nodup := (Finset.nodup_toList _).mergeSort
  apply List.Perm.eq_of_sortedLE sour targ
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _).mergeSort (hn.map rootAdvice_slotCode_injective)).2
  intro code
  simp only [List.mem_mergeSort, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨raw, hm, rfl⟩
    obtain ⟨slot, hs, rfl⟩ := (rawRootTemplateCandidates_mem template raw).1 hm
    exact ⟨slot, by simpa [templateSlotList] using hs, rfl⟩
  · rintro ⟨slot, hs, rfl⟩
    exact ⟨rawRootSlot slot, (rawRootTemplateCandidates_mem template _).2
      ⟨slot, by simpa [templateSlotList] using hs, rfl⟩, rfl⟩

def rawRootTemplateSlotAt (d : RootAdviceDimensions) (ordinal index : ℕ) : RawRootSlot :=
  rawRootSlotDecode d ((rawRootTemplateCodes d ordinal).getD index 0)

theorem computable_rawRootTemplateSlotAt :
    ComputableInPolyTime (fun p : RawRootSlotInput × ℕ => rawRootTemplateSlotAt p.1.1 p.1.2 p.2)
      (encProd rawRootSlotInputEncoding encUnary) rawRootSlotEncoding := by
  let p := id' (encIn := encProd rawRootSlotInputEncoding encUnary)
  exact computable_rawRootSlotDecode p.fst'.fst'
    (listGetDWithInput (computable_rawRootTemplateCodes.comp p.fst') p.snd' 0)

theorem rawRootTemplateSlotAt_eq {q ell W h S X : ℕ} (template : Template q ell W h S) (i : Fin 6) :
    rawRootTemplateSlotAt (q, ell, W, h, S, X, Routing.M q) (templateOrdinal _ _ _ _ _ template).val i.val =
      rawRootSlot (paddedTemplateSlot template i) := by
  unfold rawRootTemplateSlotAt paddedTemplateSlot
  rw [rawRootTemplateCodes_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases eq : (templateSlotList template)[i.val]? with
  | none =>
    change rawRootSlotDecode (q, ell, W, h, S, X, Routing.M q) 0 = (0, 0, 0)
    simp [rawRootSlotDecode, rootOrdinalPair]
  | some slot => exact rawRootSlotDecode_eq slot

def rawRootTemplateSlots (d : RootAdviceDimensions) (ordinal : ℕ) : List RawRootSlot :=
  (List.range 6).map (rawRootTemplateSlotAt d ordinal)

theorem computable_rawRootTemplateSlots :
    ComputableInPolyTime (fun p : RawRootSlotInput => rawRootTemplateSlots p.1 p.2)
      rawRootSlotInputEncoding rawRootSlotsEncoding := by
  unfold rawRootTemplateSlots
  exact mapWithInput (f := fun (p : RawRootSlotInput) (index : ℕ) => rawRootTemplateSlotAt p.1 p.2 index)
    (range.comp (const (encIn := rawRootSlotInputEncoding) (encOut := encUnary) 6))
    computable_rawRootTemplateSlotAt

theorem rawRootTemplateSlots_eq {q ell W h S X : ℕ} (template : Template q ell W h S) :
    rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q) (templateOrdinal _ _ _ _ _ template).val =
      List.ofFn (fun i : Fin 6 => rawRootSlot (paddedTemplateSlot template i)) := by
  unfold rawRootTemplateSlots
  rw [show List.range 6 = List.ofFn (fun i : Fin 6 => i.val) from rfl, List.map_ofFn]
  exact congrArg List.ofFn (funext (rawRootTemplateSlotAt_eq template))

end Obfuscation.FE1.PublicWorkNetwork

end
