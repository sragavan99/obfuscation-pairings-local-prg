module

public import Obfuscation.Defs.OpenPower.Formula

/-!
Depth and size of the cell formula in `lem_formula`.
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.Formula`
(`Formula.depth_xor_le`, `Formula.depth_minterm_le`, `Formula.depthWith_orList_le`),
`CslibFrontier.Computability.Circuit.Formula` (`Formula.depth_bind_le`,
`Formula.depth_toCircuit_le`), `CslibFrontier.Computability.Circuit.Pi`
(`Circuit.depth_pi_le`), `CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce`
(`Boolean.depth_pairWithZero_le`, `Boolean.depth_sumPairs_le`),
`CslibFrontier.Computability.Circuit.Unfolding` (`Circuit.depth_toFormula_le`),
and `Mathlib.Data.Nat.Log` (`Nat.clog_mono_right`, `Nat.clog_le_of_le_pow`).
-/

public section

namespace Obfuscation.OpenPower

open Cslib.Circuits ExpGarbling Routing

/-- Expanding OR in the AND/NOT basis multiplies depth by at most three. -/
theorem depth_toAndNot_le {n : ℕ} (f : Formula Boolean.signature n) :
    (toAndNot f).depth ≤ 3 * f.depth := by
  induction f with
  | input i => simp [toAndNot, def_formula.depth]
  | gate op args ih =>
    let maximum := Finset.univ.sup fun j => (args j).depth
    change _ ≤ 3 * (maximum + 1)
    have children (i : Fin (Boolean.signature.Arity op)) :
        (toAndNot (args i)).depth ≤ 3 * maximum :=
      (ih i).trans (Nat.mul_le_mul_left 3 (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)))
    cases op with
    | const b => simp [toAndNot, def_formula.depth]
    | not =>
      simp only [toAndNot, def_formula.depth]
      have h := children 0
      omega
    | and =>
      simp only [toAndNot, def_formula.depth]
      have h0 := children 0
      have h1 := children 1
      omega
    | or =>
      simp only [toAndNot, def_formula.depth]
      have h0 := children 0
      have h1 := children 1
      omega

private theorem size_le_depth {n : ℕ} (f : def_formula n) :
    f.size + 1 ≤ 2 ^ (f.depth + 1) := by
  induction f with
  | leaf a => simp [def_formula.size, def_formula.depth]
  | and p r hp hr =>
    simp only [def_formula.size, def_formula.depth]
    have bp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.succ_le_succ (Nat.le_max_left p.depth r.depth))
    have br := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.succ_le_succ (Nat.le_max_right p.depth r.depth))
    rw [Nat.pow_succ]
    omega
  | not p hp =>
    simp only [def_formula.size, def_formula.depth]
    rw [Nat.pow_succ]
    omega

private theorem depth_wireBitFormula {q ellP W hS n : ℕ} (offset : Offset q) (track : Track q)
    (bit : Fin (wireCoinWidth ellP)) :
    (wireBitFormula (W := W) (hS := hS) (n := n) offset track bit).depth = 0 := rfl

private theorem depth_semanticBit {q ellP W hS n : ℕ} (arg : RowInput q ellP) :
    (semanticBit (W := W) (hS := hS) (n := n) arg).depth ≤ 1 := by
  unfold semanticBit
  split <;> simp [depth_wireBitFormula]

private theorem depth_tableFormula {q ellP W hS n : ℕ} (row : RowDescription q ellP) :
    (tableFormula (W := W) (hS := hS) (n := n) row).depth ≤ 11 := by
  let colours := fun code : Fin (2 ^ row.arity) => colourWord row.arity code.val
  let entries := (List.finRange (2 ^ row.arity)).filter fun i => row.table (colours i)
  let term := fun i => (Formula.minterm (colours i)).bind fun j =>
    semanticBit (W := W) (hS := hS) (n := n) (row.input j)
  have depthTerm (i : Fin (2 ^ row.arity)) : (term i).depth ≤ 5 := by
    have h := Formula.depth_bind_le (fun j => depth_semanticBit (W := W) (hS := hS) (n := n)
      (row.input j)) (Formula.minterm (colours i))
    have hm := Formula.depth_minterm_le (colours i)
    have hc : Nat.clog 2 row.arity ≤ 3 := Nat.clog_le_of_le_pow (row.arity_le.trans (by decide))
    change (term i).depth ≤ _ at h
    omega
  have count : (entries.map term).length ≤ 64 := by
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by
      rw [List.length_finRange]
      exact Nat.pow_le_pow_right (by decide) row.arity_le)
  have hc : Nat.clog 2 (entries.map term).length ≤ 6 :=
    Nat.clog_le_of_le_pow count
  have h := Formula.depthWith_orList_le (cost := 1)
    (l := entries.map term) (d := 5)
    (fun f hm => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      simpa only [Formula.depthWith_one] using depthTerm i)
    (fun _ => by decide)
  rw [Formula.depthWith_one, show (1 : Boolean.Op → ℕ) Boolean.Op.or = 1 from rfl, Nat.one_mul] at h
  change (Formula.orList (entries.map term)).depth ≤ 11
  omega

private theorem depth_selectedWordBit {q ellP W hS n : ℕ} (offset : Offset q) (track : Track q)
    (select : LocalFormula q ellP W hS n) (i : Fin 2) (k : Fin ellP) :
    (selectedWordBit offset track select i k).depth ≤ select.depth + 3 := by
  simp only [selectedWordBit, Formula.depth_or, Formula.depth_and, Formula.depth_not,
    depth_wireBitFormula]
  omega

private theorem depth_selectedLabelBit {q ellP W hS n : ℕ} (track : Track q)
    (select : LocalFormula q ellP W hS n) (bit : Fin (ellM ellP)) :
    (selectedLabelBit track select bit).depth ≤ select.depth + 3 := by
  induction bit using Fin.addCases with
  | left k => simpa only [selectedLabelBit, Fin.addCases_left] using
      depth_selectedWordBit none track select k.divNat k.modNat
  | right k =>
    simp only [selectedLabelBit, Fin.addCases_right]
    exact (Formula.depth_xor_le ..).trans (by simp [depth_wireBitFormula])

/-- The word packer evaluates one bounded-depth formula per bit in parallel. -/
theorem depth_wordCircuit_le {n w D : ℕ} (f : Fin w → Formula Boolean.signature n)
    (h : ∀ i, (f i).depth ≤ D) : (wordCircuit f).depth ≤ D :=
  Circuit.depth_pi_le _ fun i => (Formula.depth_toCircuit_le _).trans (h i)

private theorem depth_productWords_le {n p w D E : ℕ}
    (left right : Fin p → Formula Boolean.signature n)
    (hl : ∀ i, (left i).depth ≤ D) (hr : ∀ i, (right i).depth ≤ E)
    (c : def_circuit n w) (hc : c ∈ productWords left right) : c.depth ≤ max D E + 1 := by
  obtain ⟨shift, _, rfl⟩ := List.mem_map.mp hc
  refine depth_wordCircuit_le _ fun i => ?_
  split
  · rw [Formula.depth_and]
    exact Nat.add_le_add_right (max_le_max (hl _) (hr _)) 1
  · simp

private theorem depth_padWords_le {q ellP W hS n : ℕ} (row : RowDescription q ellP)
    (c : def_circuit (FormulaArity q ellP W hS n) (openedWidth ellP W hS))
    (hc : c ∈ padWords row) : c.depth ≤ 5 := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hj
  exact depth_productWords_le _ _ (D := 4) (E := 0)
    (fun k => (depth_selectedWordBit ..).trans (Nat.add_le_add_right (depth_semanticBit _) 3))
    (fun _ => le_rfl) c hi

private theorem scalarTerms_bounds {q ellP W hS n : ℕ} (d : ScalarDescription q ellP n) :
    let terms := scalarTerms (W := W) (hS := hS) d
    terms.1.depth ≤ 14 ∧
      (∀ c ∈ terms.2, c.depth ≤ 14) ∧ terms.2.length ≤ 12 * ellP := by
  cases d with
  | zero => simp [scalarTerms]
  | source a t k =>
    cases a <;> refine ⟨(depth_selectedLabelBit ..).trans ?_, by simp [scalarTerms]⟩ <;>
      simp [formulaInput]
  | gate row t k =>
    refine ⟨(depth_selectedLabelBit ..).trans (Nat.add_le_add_right (depth_tableFormula _) 3),
      fun c h => (depth_padWords_le row c h).trans (by decide), ?_⟩
    change (padWords (W := W) (hS := hS) (n := n) row).length ≤ 12 * ellP
    have count : (padWords (W := W) (hS := hS) (n := n) row).length = row.arity * (2 * ellP) := by
      simp [padWords, productWords, List.length_flatMap, List.map_const', List.sum_replicate,
        Nat.mul_comm]
      omega
    rw [count]
    exact (Nat.mul_le_mul_right (2 * ellP) row.arity_le).trans_eq (by omega)
  | mask t => simp [scalarTerms, depth_wireBitFormula]

/-- The circuit used by the formula combines bounded-depth terms by balanced carry-save addition. -/
theorem depth_maskedCircuit_le {q ellP W hS n : ℕ} (s : Scalar q ellP)
    (description : ScalarDescription q ellP n) :
    (maskedCircuit (W := W) (hS := hS) s description).depth ≤
      22 + 2 * Nat.clog 2 (openedWidth ellP W hS + 1) + 12 * Nat.clog 2 (1 + 12 * ellP + hS) := by
  let terms := scalarTerms (W := W) (hS := hS) description
  let single := wordCircuit fun i : Fin (openedWidth ellP W hS) =>
    if i.val = 0 then terms.1 else Formula.const false
  let words := single :: terms.2 ++ maskWords (W := W) (hS := hS) (n := n) s
  obtain ⟨hlow, hpads, hcount⟩ := scalarTerms_bounds (W := W) (hS := hS) description
  have hw : ∀ c ∈ words, c.depth ≤ 14 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | ht
    · refine depth_wordCircuit_le _ fun i => ?_
      split
      · exact hlow
      · simp
    · rcases List.mem_append.mp ht with hp | hm
      · exact hpads c hp
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        refine depth_wordCircuit_le _ fun i => ?_
        split <;> simp [formulaInput]
  have ht : words.length ≤ 1 + 12 * ellP + hS := by
    simp only [words, List.length_cons, List.length_append, maskWords, List.length_map,
      List.length_finRange]
    change terms.2.length ≤ 12 * ellP at hcount
    omega
  have hp : ∀ c ∈ words.map Boolean.pairWithZero, c.depth ≤ 14 := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact (Boolean.depth_pairWithZero_le u).trans (max_le (hw u hu) (by decide))
  have hm := Boolean.depth_sumPairs_le _ hp
  rw [List.length_map] at hm
  have hc := Nat.clog_mono_right 2 ht
  change (Boolean.sumPairs _ _ (words.map Boolean.pairWithZero)).depth ≤ _
  omega

/-- The unfolded AND/NOT formula satisfies the frozen depth bound. -/
theorem cellFormula_depth_le {q ellP W hS n : ℕ} (s : Scalar q ellP)
    (description : ScalarDescription q ellP n) (k : Fin (openedWidth ellP W hS)) :
    (cellFormula s description k).depth ≤ formulaDepthBound ellP W hS := by
  have h := (depth_toAndNot_le ((maskedCircuit s description).toFormula k)).trans
    (Nat.mul_le_mul_left 3 ((Circuit.depth_toFormula_le _ k).trans (depth_maskedCircuit_le s description)))
  have hwidth : openedWidth ellP W hS + 1 ≤ formulaAuxLength ellP W hS := by
    change openedWidth ellP W hS + 1 ≤ 65536 * (1 + openedWidth ellP W hS + hS + ellP)
    omega
  have hcount : 1 + 12 * ellP + hS ≤ formulaAuxLength ellP W hS := by
    change 1 + 12 * ellP + hS ≤ 65536 * (1 + openedWidth ellP W hS + hS + ellP)
    omega
  have hw := Nat.clog_mono_right 2 hwidth
  have hc := Nat.clog_mono_right 2 hcount
  unfold cellFormula formulaDepthBound
  omega

/-- Counting all nodes, the cell formula satisfies the frozen size bound. -/
theorem cellFormula_size_le {q ellP W hS n : ℕ} (s : Scalar q ellP)
    (description : ScalarDescription q ellP n) (k : Fin (openedWidth ellP W hS)) :
    (cellFormula s description k).size ≤ formulaSizeBound ellP W hS := by
  exact (Nat.le_succ _).trans ((size_le_depth _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (cellFormula_depth_le s description k))))

end Obfuscation.OpenPower

end
