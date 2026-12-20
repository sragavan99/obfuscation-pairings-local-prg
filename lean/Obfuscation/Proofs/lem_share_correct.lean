module

public import Obfuscation.Statements.lem_share_correct
public import Obfuscation.Proofs.lem_triangular_mask
public import Obfuscation.Lib.TrackC.ConnectorIncidence
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Matrix.Basic

/-!
Outside Lean: `Mathlib.Algebra.CharP.Two` (`CharTwo.add_self_eq_zero`),
`Mathlib.Algebra.BigOperators.Fin` (`Fin.sum_univ_castSucc`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_comm`),
`Mathlib.Algebra.BigOperators.Ring.Finset` (`Finset.sum_mul`, `Finset.mul_sum`),
`Mathlib.Data.Matrix.Mul`
(`Matrix.mul_apply`), and `CslibFrontier.Languages.Probabilistic.Sharing`
(`Cslib.ProbComp.sum_completeShares`).
Template locality uses `Mathlib.Algebra.BigOperators.Group.Finset.Sigma`
(`Finset.card_sigma`), `Mathlib.Data.Finset.Card` (`Finset.card_le_card`,
`Finset.card_image_le`, `Finset.card_union_le`), `Mathlib.Data.Finset.Image`
(`Finset.image_union`, `Finset.mem_image`), `Mathlib.Data.Finset.Lattice.Basic`
(`Finset.union_subset_union`), `Mathlib.Data.Finset.Option` (`Option.mem_toFinset`),
`Mathlib.Logic.Equiv.Fin.Basic` (`finSumFinEquiv`), `Mathlib.Logic.Equiv.Defs`
(`Equiv.symm_apply_apply`), and Lean's `Option.mem_bind_iff`,
`Nat.add_mul_div_right` and `Nat.mul_add_mod_of_lt`.
-/

@[expose] public section

namespace Obfuscation

open scoped BigOperators Matrix

theorem sharingConstant_sum (h : ℕ) (bit : ZMod 2) :
    (∑ u : Fin (h + 1), sharingConstant u bit) = bit := by
  simp [sharingConstant, Finset.sum_ite_eq']

namespace Sharing

open ExpGarbling LocalVariables OpenPower Routing

theorem sharingInputSplit_sum {XLen h : ℕ} (X : def_bits XLen)
    (coins : SharingInputShares XLen h) (i : Fin XLen) :
    (∑ u, sharingInputSplit X coins u i) = bitValue (X i) := by
  have sum := Cslib.ProbComp.sum_completeShares (h + 1) (bitValue ∘ X) coins
  simpa only [sharingInputSplit, Finset.sum_apply, Function.comp_apply] using congrFun sum i

private theorem bitValue_xor (a b : Bool) : bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

private theorem bitValue_foldl {A : Type} (l : List A) (f : A → Bool) (b : Bool) :
    bitValue (l.foldl (fun bit a => bit ^^ f a) b) = bitValue b + (l.map (bitValue ∘ f)).sum := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih, bitValue_xor, Function.comp_def, add_assoc]

theorem bitValue_localValue {q ellP W hS P₀ : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P₀)
    (output : OutputMatrix hS P₀ (Routing.M q)) (site : Site q) (entry : LocalVariable q ellP W hS) :
    (∑ u, bitValue (localShareBit fits output site u entry)) = bitValue (localValue fits output site entry) := by
  cases entry with
  | inl wire =>
    rw [LocalVariables.localValue, bitValue_foldl, Fin.sum_univ_def]
    simp [bitValue, Function.comp_def]
  | inr raw =>
    obtain ⟨owner, typ⟩ := raw
    rw [LocalVariables.localValue]
    have contribution (u : Fin hS) : bitValue (localShareBit fits output site u (.inr (owner, typ))) =
        if u = owner then bitValue (localShareBit fits output site owner (.inr (owner, typ))) else 0 := by
      by_cases same : u = owner
      · simp [same]
      · simp [LocalVariables.localShareBit, LocalVariables.shareRead, same, bitValue]
    calc
      _ = ∑ u : Fin hS, if u = owner then bitValue (localShareBit fits output site owner (.inr (owner, typ))) else 0 :=
        Finset.sum_congr rfl (fun u _ => contribution u)
      _ = _ := by simp

private theorem sharingMiddleAtom_sum {q ellP W h S₀ XLen : ℕ} (X : def_bits XLen)
    (coins : SharingInputShares XLen h)
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (site : Site q) (atom : FormulaAtom (variableCount q ellP W (h + 1) XLen)) :
    (∑ u, ∑ t, sharingMiddleAtom (sharingInputSplit X coins) output site u t atom) =
      atom.eval (fieldAssignment (slotPrefixFits q ellP W h S₀) output site X) := by
  cases atom with
  | constant bit => simp [sharingMiddleAtom, FormulaAtom.eval, sharingConstant_sum]
  | «variable» i =>
    cases entry : variableEquiv q ellP W (h + 1) XLen i with
    | inl global =>
      simp only [sharingMiddleAtom, entry, FormulaAtom.eval, fieldAssignment, assignment,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact sharingInputSplit_sum X coins global
    | inr localEntry =>
      simp only [sharingMiddleAtom, entry, FormulaAtom.eval, fieldAssignment, assignment,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact bitValue_localValue _ output site localEntry

private theorem sharingLeft_sum {n h : ℕ} (mask : Fin (h + 1) → SharingPosition n → ZMod 2) :
    (∑ u, sharingLeft mask u) = triangularMaskU (fun ij => ∑ u, mask u (ij.val.1, ij.val.2.castSucc)) := by
  ext i j
  by_cases lt : i < j
  · simp [Matrix.sum_apply, sharingLeft, triangularMaskU, lt]
  · by_cases eq : i = j
    · simp [Matrix.sum_apply, sharingLeft, triangularMaskU, eq, sharingConstant_sum]
    · simp [Matrix.sum_apply, sharingLeft, triangularMaskU, lt, eq]

private theorem sharingShift_sum {n h : ℕ} (mask : Fin (h + 1) → SharingPosition n → ZMod 2)
    (i : Fin (n + 1)) :
    (∑ u, sharingShift mask u i) = triangularMaskShift (fun k => ∑ u, mask u (k.succ, Fin.last _)) i := by
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [sharingShift, triangularMaskShift]

private theorem sharingRight_sum {n h : ℕ} (mask : Fin (h + 1) → SharingPosition n → ZMod 2) :
    (∑ u, sharingRight mask u) =
      triangularMaskV (triangularMaskShift (fun k => ∑ u, mask u (k.succ, Fin.last _))) := by
  ext i j
  rw [Matrix.sum_apply]
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [sharingRight, triangularMaskV, sharingConstant_sum]
  · simp [sharingRight, triangularMaskV]
  · simp [sharingRight, triangularMaskV, sharingShift_sum]
  · by_cases eq : i = j <;> simp [sharingRight, triangularMaskV, eq, sharingConstant_sum]

private theorem sum_initial {n h j : ℕ} (left : Fin (h + 1) → FormulaSquare n)
    (middle : Fin (h + 1) → Fin (j + 1) → FormulaSystem n)
    (right : Fin (h + 1) → Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2))
    (p : SharingPosition n) :
    (∑ v, sharingInitial left middle right p v) =
      ((∑ u, left u) * (∑ u, ∑ t, middle u t) * (∑ u, right u)) p.1 p.2 := by
  rw [Fintype.sum_sum_type]
  simp only [sharingInitial, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  calc
    _ = ∑ col : Fin (n + 2), ∑ row : Fin (n + 1),
        (∑ r₁, left r₁ p.1 row) * (∑ r₂, ∑ t, middle r₂ t row col) * (∑ r₃, right r₃ col p.2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun row _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum Finset.univ (fun r₂ : Fin (h + 1) => ∑ t, middle r₂ t row col)
        (left r₁ p.1 row), Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.mul_sum Finset.univ (fun t : Fin (j + 1) => middle r₂ t row col)
        (left r₁ p.1 row), Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
    _ = _ := by simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]

theorem sum_connectorIncidences (n h j : ℕ)
    (pads : Fin (h + 1) → TreeEdge (connectorLeafCount n h j) → ZMod 2) :
    (∑ v : ScalarVertex n h j, ∑ u, connectorIncidence u (pads u) v) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun u _ => incidence_sum (connectorEdgeEnds u) (pads u)

theorem sharingRecombine_eq_maskedSystem {q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (X : def_bits XLen)
    (coins : SharingInputShares XLen h)
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    sharingRecombine (def_sharing data X coins output) cell f = sharingMaskedSystem data X output cell f := by
  let site := gridSite cell.1 cell.2
  let H := sharingDescriptor data cell f
  let atCell := fieldAssignment (slotPrefixFits q ellP W h S₀) output site X
  let mask := maskAt output cell f
  let middle (u : Fin (h + 1)) (t : Fin (JLoc q ellP W + 1)) : FormulaSystem (formulaPaddingIndex S₀) :=
    fun i k => sharingMiddleAtom (sharingInputSplit X coins) output site u t (H i k)
  have middle_sum : (∑ u, ∑ t, middle u t) = evalFormulaSystem H atCell := by
    ext i k
    simp only [Matrix.sum_apply, evalFormulaSystem]
    exact sharingMiddleAtom_sum X coins output site (H i k)
  ext i k
  change (∑ v, sharingEmitAt (sharingInitial (sharingLeft mask) middle (sharingRight mask) (i, k))
    (fun u => edgeAt output cell f u (i, k)) v) = sharingMaskedSystem data X output cell f i k
  unfold sharingEmitAt
  rw [Finset.sum_add_distrib, sum_connectorIncidences, add_zero, sum_initial,
    sharingLeft_sum, sharingRight_sum, middle_sum]
  rfl

theorem sharingDecode_eq_transcript {q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (X : def_bits XLen)
    (coins : SharingInputShares XLen h)
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    sharingDecode (def_sharing data X coins output) cell f = sharingTranscript data X output cell f := by
  let n := formulaPaddingIndex S₀
  let atCell := fieldAssignment (slotPrefixFits q ellP W h S₀) output (gridSite cell.1 cell.2) X
  let H := def_formula_system (data.formula cell f) n (data.fits cell f) atCell
  let mask := maskAt output cell f
  let U := triangularMaskU fun ij => ∑ u, mask u (ij.val.1, ij.val.2.castSucc)
  let ζ := triangularMaskShift fun i => ∑ u, mask u (i.succ, Fin.last _)
  have hH := formulaSystem_upperUnitriangular (data.formula cell f) n (data.fits cell f) atCell
  have hU : FormulaUpperUnitriangular U := triangularMaskU_unitriangular _
  unfold sharingDecode
  rw [sharingRecombine_eq_maskedSystem]
  change formulaSolve (triangularMask H U ζ) 0 = (data.formula cell f).eval atCell
  rw [triangularMask_solve ζ hH hU]
  change formulaSolve H 0 + 0 = (data.formula cell f).eval atCell
  rw [add_zero, formulaSolve_formulaSystem_first]

private theorem optionRead_card_le_one {α : Type} (o : Option α) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

private theorem templateMaskSlots_card_le_two {q ellP W h S₀ : ℕ}
    (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    (templateMaskSlots f p v).card ≤ 2 := by
  rcases v with ⟨⟨inner, t⟩, r₁, r₂, r₃⟩ | connector
  · dsimp only [templateMaskSlots]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (optionRead_card_le_one _) 1)
  · simp [templateMaskSlots]

/-- A numerical template reserves at most two mask slots, one middle slot
and three edge slots. A raw template reserves its own bit's slot. -/
theorem templateSlots_card_le_six {q ellP W h S₀ : ℕ}
    (template : Template q ellP W h S₀) :
    (templateSlots template).card ≤ 6 := by
  rcases template with ⟨f, p, v⟩ | ⟨u, typ⟩
  · have edges : (templateEdgeSlots f p v).card ≤ 3 := by
      unfold templateEdgeSlots
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_sigma, ← scalarDegree]
      exact scalarDegree_le_three v
    calc
      _ ≤ (templateMaskSlots f p v ∪ (templateMiddleSlot v).toFinset).card +
          (templateEdgeSlots f p v).card := Finset.card_union_le _ _
      _ ≤ 2 + 1 + 3 := Nat.add_le_add
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (templateMaskSlots_card_le_two f p v) (optionRead_card_le_one _)))
        edges
  · simp [templateSlots]

private theorem templateSlotAt_none {q ellP W h S₀ : ℕ} (cell : SharingCell (Routing.M q))
    (u : Fin (h + 1)) (typ : Fin (outputTypeCount q ellP W h S₀)) :
    templateSlotAt cell ((u, typ, none) : TemplateSlot q ellP W h S₀) = (u, typ, cell) := by
  obtain ⟨row, column⟩ := cell
  have row_eq : (gridSite row column).row = row := by
    apply Fin.ext
    change (row.val * M q + column.val) / M q = row.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q),
      Nat.div_eq_of_lt column.isLt, Nat.zero_add]
  have col_eq : (gridSite row column).column = column := by
    apply Fin.ext
    change (row.val * M q + column.val) % M q = column.val
    rw [Nat.mul_add_mod_of_lt column.isLt]
  simp [templateSlotAt, applyOffset, row_eq, col_eq]

private theorem templateMiddleRead_mem {q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (cell : SharingCell (Routing.M q))
    (f : Fin (encodedBitCount q ellP W (h + 1)))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W))
    {r : TemplateOutputRead q ellP W h S₀} (read : templateMiddleRead data cell f v = some (.inl r)) :
    r ∈ (templateMiddleSlot v).toFinset.image (templateSlotAt cell) := by
  rcases v with ⟨⟨⟨i, k⟩, t⟩, r₁, u, r₃⟩ | connector
  · cases atom : sharingDescriptor data cell f i k with
    | constant bit => simp [templateMiddleRead, atom] at read
    | «variable» a =>
      by_cases active : t = middlePosition (variableEquiv q ellP W (h + 1) XLen a)
      · cases loc : variableEquiv q ellP W (h + 1) XLen a with
        | inl index => simp [templateMiddleRead, atom, active, loc] at read
        | inr localVar =>
          have middlePos : t = (localPosition localVar).succ := by
            simpa only [loc, middlePosition] using active
          cases coord : shareRead (slotPrefixFits q ellP W h S₀) u localVar with
          | none => simp [templateMiddleRead, atom, active, loc, coord] at read
          | some slot =>
            obtain ⟨typ, offset⟩ := slot
            refine Finset.mem_image.mpr ⟨(u, typ, offset), ?_, ?_⟩
            · rw [Option.mem_toFinset, Option.mem_def]
              cases localVar with
              | inl wire => simp [templateMiddleSlot, middlePos, localPosition, coord]
              | inr raw =>
                obtain ⟨owner, rawType⟩ := raw
                have usesShare : u = owner := by
                  by_contra different
                  simp [shareRead, different] at coord
                subst owner
                simp [templateMiddleSlot, middlePos, localPosition, coord]
            · simpa [templateMiddleRead, atom, active, loc, coord] using read
      · simp [templateMiddleRead, atom, active] at read
  · simp [templateMiddleRead] at read

/-- A template's actual matrix reads come from its fixed slots, interpreted at the cell. -/
theorem templateOutputReads_subset {q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (cell : SharingCell (Routing.M q))
    (template : Template q ellP W h S₀) :
    templateOutputReads data cell template ⊆ (templateSlots template).image (templateSlotAt cell) := by
  rcases template with ⟨f, p, v⟩ | ⟨u, typ⟩
  · simp only [templateOutputReads, templateSlots, Finset.image_union]
    refine Finset.union_subset_union (Finset.union_subset_union Finset.Subset.rfl ?_) Finset.Subset.rfl
    intro r mem
    rw [Option.mem_toFinset, Option.mem_bind_iff] at mem
    obtain ⟨read, atMiddle, equals⟩ := mem
    cases read with
    | inl address =>
      have eq : address = r := by simpa using equals
      subst address
      exact templateMiddleRead_mem data cell f v atMiddle
    | inr index => simp at equals
  · simp [templateOutputReads, templateSlots, templateSlotAt_none]

/-- A numerical emission reads at most six matrix coordinates. -/
theorem templateOutputReads_card_le_six {q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (cell : SharingCell (Routing.M q))
    (template : Template q ellP W h S₀) :
    (templateOutputReads data cell template).card ≤ 6 :=
  (Finset.card_le_card (templateOutputReads_subset data cell template)).trans
    (Finset.card_image_le.trans (templateSlots_card_le_six template))

/-- Agreement on the declared addresses and the optional global share bit gives the same template bit. -/
theorem templateValue_dependsOn_reads {q ellP W h S₀ XLen : ℕ}
    (data : SharingPublic q ellP W h S₀ XLen) (cell : SharingCell (Routing.M q))
    (template : Template q ellP W h S₀)
    (leftX rightX : SharingInputShares XLen (h + 1))
    (leftOutput rightOutput : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (agrees : ∀ r ∈ templateOutputReads data cell template,
      readTemplateOutput leftOutput r = readTemplateOutput rightOutput r)
    (agreesX : ∀ r, templateInputRead data cell template = some r → leftX r.1 r.2 = rightX r.1 r.2) :
    templateValue data leftX leftOutput cell template = templateValue data rightX rightOutput cell template := by
  rcases template with ⟨f, p, v⟩ | ⟨u, typ⟩
  · have maskEq : ∀ r ∈ templateMaskReads cell f p v,
        readTemplateOutput leftOutput r = readTemplateOutput rightOutput r :=
      fun r mem => agrees r (Finset.mem_union_left _ (Finset.mem_union_left _ mem))
    have middleEq : ∀ r, templateMiddleRead data cell f v = some (.inl r) →
        readTemplateOutput leftOutput r = readTemplateOutput rightOutput r := by
      intro r read
      exact agrees r (by simp [templateOutputReads, read])
    have inputEq : ∀ r, templateMiddleRead data cell f v = some (.inr r) →
        leftX r.1 r.2 = rightX r.1 r.2 :=
      fun r read => agreesX r (by simp [templateInputRead, read])
    have edgeEq : ∀ u e, e ∈ incidentEdges u v →
        edgeAt leftOutput cell f u p e = edgeAt rightOutput cell f u p e := by
      intro u e incident
      apply congrArg bitValue
      refine agrees (u, formulaSlot f (.inr (p, e)), cell) ?_
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(u, formulaSlot f (.inr (p, e)), none), ?_, templateSlotAt_none ..⟩
      exact Finset.mem_image.mpr ⟨⟨u, e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, incident⟩, rfl⟩
    simp only [templateValue, sharingEmit, sharingEmitAt]
    apply congrArg₂ (· + ·)
    · rcases v with ⟨⟨⟨i, k⟩, t⟩, r₁, r₂, r₃⟩ | connector
      · simp only [sharingInitial]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
        · by_cases upper : p.1 < i
          · simpa only [sharingLeft, upper, ite_true, maskAt, slotBit, readTemplateOutput] using
              congrArg bitValue (maskEq (r₁, formulaMaskSlot f (p.1, i.castSucc), cell)
                (Finset.mem_image.mpr ⟨(r₁, formulaMaskSlot f (p.1, i.castSucc), none),
                  by simp [templateMaskSlots], templateSlotAt_none ..⟩))
          · simp [sharingLeft, upper]
        · cases atom : sharingDescriptor data cell f i k with
          | constant b => rfl
          | «variable» a =>
            simp only [sharingMiddleAtom]
            by_cases active : t = middlePosition (variableEquiv q ellP W (h + 1) XLen a)
            · simp only [active, ite_true]
              cases loc : variableEquiv q ellP W (h + 1) XLen a with
              | inl index =>
                exact inputEq (r₂, index) (by simp [templateMiddleRead, atom, active, loc])
              | inr localVar =>
                unfold localShareBit
                cases read : shareRead (slotPrefixFits q ellP W h S₀) r₂ localVar with
                | none => simp [read]
                | some coord =>
                  obtain ⟨typ, offset⟩ := coord
                  let address := applyOffset offset (gridSite cell.1 cell.2)
                  simpa only [read, readTemplateOutput] using
                    congrArg bitValue (middleEq (r₂, typ, (address.row, address.column))
                      (by simp [templateMiddleRead, atom, active, loc, read, address, templateSlotAt]))
            · simp [active]
        · cases k using Fin.lastCases with
          | last => simp [sharingRight]
          | cast k =>
            cases p.2 using Fin.lastCases with
            | last =>
              cases k using Fin.cases with
              | zero =>
                simp only [sharingRight, Fin.lastCases_castSucc, Fin.lastCases_last, sharingShift, Fin.cons_zero]
              | succ k =>
                simpa only [sharingRight, Fin.lastCases_castSucc, Fin.lastCases_last, sharingShift,
                  Fin.cons_succ, maskAt, slotBit, readTemplateOutput] using
                  congrArg bitValue (maskEq (r₃, formulaMaskSlot f (k.succ, Fin.last _), cell)
                    (Finset.mem_image.mpr ⟨(r₃, formulaMaskSlot f (k.succ, Fin.last _), none), by
                      simp only [templateMaskSlots, Fin.lastCases_castSucc, Finset.mem_insert,
                        Option.mem_toFinset, Option.mem_def]
                      exact Or.inr trivial, templateSlotAt_none ..⟩))
            | cast column => simp [sharingRight]
      · rfl
    · apply Finset.sum_congr rfl
      intro u _
      unfold connectorIncidence incidence
      apply Finset.sum_congr rfl
      intro e _
      by_cases incident : e ∈ incidentEdges u v
      · rw [edgeEq u e incident]
      · have absent := not_or.mp ((not_congr (mem_incidentEdges u v e)).mp incident)
        simp only [absent.1, absent.2, ite_false]
  · exact congrArg bitValue
      (agrees (u, maskSlot (slotPrefixFits q ellP W h S₀) typ, cell) (by simp [templateOutputReads]))

end Sharing

theorem lem_share_correct : Statements.lem_share_correct := by
  refine ⟨Sharing.sum_connectorIncidences, ?_, ?_⟩
  · intro q ellP W h S₀ template
    refine ⟨Sharing.templateSlots_card_le_six template, ?_⟩
    intro XLen data cell
    exact ⟨Sharing.templateOutputReads_subset data cell template, Sharing.templateValue_dependsOn_reads data cell template⟩
  · intro q ellP W h S₀ XLen data X coins output
    refine ⟨Sharing.sharingInputSplit_sum X coins, ?_, fun cell f => ⟨?_, ?_⟩⟩
    · intro cell f i k
      exact Sharing.sharingMiddleAtom_sum X coins output _ _
    · exact Sharing.sharingRecombine_eq_maskedSystem data X coins output cell f
    · exact Sharing.sharingDecode_eq_transcript data X coins output cell f
end Obfuscation

end
