module

public import Obfuscation.Defs.OpenPower.Formula
import Obfuscation.Lib.TrackD.Seams
import Obfuscation.Lib.Routing.Incidence

/-!
Evaluation of the local leaves, label selector and truth table in `lem_formula`.
Outside Lean: `CslibFrontier.Computability.Circuit.Formula`
(`Formula.eval_gate`, `Formula.eval_bind`, `Formula.eval_toCircuit`),
`CslibFrontier.Computability.Circuit.Boolean.Formula`
(`Formula.eval_orList`, `Formula.eval_minterm`, `Formula.eval_xor`),
`CslibFrontier.Computability.Circuit.Pi` (`Circuit.eval_pi`),
`CslibFrontier.Foundations.Data.BitString.BitVec` (`BitString.getLsbD_equivBitVec`),
and `Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`).
-/

public section

namespace Obfuscation.OpenPower

open Cslib.Circuits ExpGarbling LocalVariables Routing

private def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem fieldBit_not (b : Bool) : 1 + fieldBit b = fieldBit (!b) := by
  cases b <;> decide

private theorem fieldBit_and (a b : Bool) : fieldBit a * fieldBit b = fieldBit (a && b) := by
  cases a <;> cases b <;> decide

private theorem fieldBit_or (a b : Bool) :
    1 + (1 + fieldBit a) * (1 + fieldBit b) = fieldBit (a || b) := by
  cases a <;> cases b <;> decide

/-- The AND/NOT basis change preserves Boolean evaluation in the binary field. -/
theorem eval_toAndNot {n : ℕ} (f : Formula Boolean.signature n) (X : def_bits n) :
    (toAndNot f).eval (fun i => if X i then 1 else 0) =
      if f.eval Boolean.interpretation X then 1 else 0 := by
  induction f with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | const b => rfl
    | not =>
      simp only [toAndNot, def_formula.eval, Formula.eval_gate, Boolean.interpretation, ih]
      exact fieldBit_not _
    | and =>
      simp only [toAndNot, def_formula.eval, Formula.eval_gate, Boolean.interpretation, ih]
      exact fieldBit_and _ _
    | or =>
      simp only [toAndNot, def_formula.eval, Formula.eval_gate, Boolean.interpretation, ih]
      exact fieldBit_or _ _

/-- Packaged word formulas evaluate one bit at a time. -/
theorem eval_wordCircuit {n w : ℕ} (f : Fin w → Formula Boolean.signature n) (X : def_bits n) :
    (wordCircuit f).eval Boolean.interpretation X = fun i => (f i).eval Boolean.interpretation X := by
  simp only [wordCircuit, Circuit.eval_pi, Formula.eval_toCircuit]

variable {q ellP W hS P0 n : ℕ}
variable (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
variable (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (X : def_bits (n + NB ellP))

/-- A leaf in the global, offset-wire or mask reservation reads its declared variable. -/
theorem eval_formulaInput (entry : Variable q ellP W hS (n + NB ellP)) :
    (formulaInput entry).eval Boolean.interpretation (assignment fits matrix site X) =
      match entry with
      | .inl global => X global
      | .inr localVar => localValue fits matrix site localVar := by
  simp only [formulaInput, Formula.eval_input, assignment, Equiv.apply_symm_apply]
  cases entry <;> rfl

/-- A routed wire leaf reads the shared wire coin after applying its public movement. -/
theorem eval_wireBitFormula (offset : Offset q) (track : Track q) (k : Fin (wireCoinWidth ellP)) :
    (wireBitFormula offset track k).eval Boolean.interpretation (assignment fits matrix site X) =
      wireCoins matrix ((Nat.le_add_right _ _).trans fits) ⟨track, applyOffset offset site⟩ k := by
  rw [wireBitFormula, eval_formulaInput]
  rfl

/-- Semantic colour recovery XORs the row colour with the routed predecessor's mask. -/
theorem eval_semanticBit (arg : RowInput q ellP) :
    (semanticBit arg).eval Boolean.interpretation (assignment fits matrix site X) =
      (arg.colour ^^ wireMask (wireCoins matrix ((Nat.le_add_right _ _).trans fits))
        ⟨arg.track, applyOffset arg.offset site⟩) := by
  cases h : arg.colour <;>
    simp [semanticBit, h, eval_wireBitFormula, wireMask]

private theorem labelWord_label {q p : ℕ} (coins : WireCoins q p) (v : Position q) (b : Bool)
    (i : Fin 2) (k : Fin p) :
    labelWord (label coins v b) i k = coins v (labelCoinIndex b i k) := by
  simp only [labelWord, label, show ∀ j : Fin (2 * p), j.castSucc = Fin.castAdd 1 j from fun _ => rfl,
    Fin.addCases_left]
  exact congrArg (fun x : Fin 2 × Fin p => coins v (labelCoinIndex b x.1 x.2))
    (finProdFinEquiv.symm_apply_apply (i, k))

/-- The selected word bit reads the component of the label indexed by the selector. -/
theorem eval_selectedWordBit (offset : Offset q) (track : Track q) (select : LocalFormula q ellP W hS n)
    (i : Fin 2) (k : Fin ellP) :
    (selectedWordBit offset track select i k).eval Boolean.interpretation (assignment fits matrix site X) =
      labelWord (label (wireCoins matrix ((Nat.le_add_right _ _).trans fits))
        ⟨track, applyOffset offset site⟩ (select.eval Boolean.interpretation
          (assignment fits matrix site X))) i k := by
  simp only [selectedWordBit, Formula.eval_or, Formula.eval_and, Formula.eval_not,
    eval_wireBitFormula, labelWord_label]
  cases select.eval Boolean.interpretation (assignment fits matrix site X) <;> simp

/-- The selected label uses its two words for the low bits and its masked colour for the last bit. -/
theorem eval_selectedLabelBit (track : Track q) (select : LocalFormula q ellP W hS n)
    (k : Fin (ellM ellP)) :
    (selectedLabelBit track select k).eval Boolean.interpretation (assignment fits matrix site X) =
      label (wireCoins matrix ((Nat.le_add_right _ _).trans fits)) ⟨track, site⟩
        (select.eval Boolean.interpretation (assignment fits matrix site X)) k := by
  induction k using Fin.addCases with
  | left b =>
    simp only [selectedLabelBit, Fin.addCases_left, eval_selectedWordBit, applyOffset, labelWord_label,
      label]
  | right b =>
    simp only [selectedLabelBit, Fin.addCases_right, Formula.eval_xor, eval_wireBitFormula,
      applyOffset, label, wireMask]

/-- A mask leaf is the raw mask bit of the designated share. -/
theorem eval_maskInput (s : Scalar q ellP) (u : Fin hS) (k : Fin (maskWidth ellP W)) :
    (formulaInput (.inr (.inr (u, maskType s k)))).eval Boolean.interpretation
      (assignment fits matrix site X) = readMaskWord fits matrix site s u k := by
  rw [eval_formulaInput, TrackD.readMaskWord_eq_localShareBit]
  rfl

private theorem colourWord_colourCode {p : ℕ} (xs : def_bits p) :
    colourWord p (colourCode xs).val = xs := by
  funext i
  exact Cslib.BitString.getLsbD_equivBitVec xs i

/-- The disjunction of truth-table minterms evaluates to the table on its semantic inputs. -/
theorem eval_tableFormula (row : RowDescription q ellP) (values : def_bits (FormulaArity q ellP W hS n)) :
    (tableFormula row).eval Boolean.interpretation values =
      row.table (fun j => (semanticBit (row.input j)).eval Boolean.interpretation values) := by
  let xs : def_bits row.arity := fun j => (semanticBit (row.input j)).eval Boolean.interpretation values
  rw [tableFormula, Formula.eval_orList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨i, htable, rfl⟩, heval⟩
    simp only [Formula.eval_bind, Formula.eval_minterm, decide_eq_true_eq] at heval
    change xs = colourWord row.arity i.val at heval
    change row.table xs = true
    rw [heval, htable]
  · intro htable
    let i := colourCode xs
    refine ⟨_, ⟨i, ?_, rfl⟩, ?_⟩
    · rwa [colourWord_colourCode]
    · simp only [Formula.eval_bind, Formula.eval_minterm, decide_eq_true_eq]
      exact (colourWord_colourCode xs).symm

private theorem predecessorOffset_eq {q : ℕ} (cell target : Site q)
    (h : target = cell ∨ ∃ r, flipSite r cell = target) :
    applyOffset (predecessorOffset cell target) cell = target := by
  by_cases hs : cell = target
  · simp [predecessorOffset, hs, applyOffset]
  · obtain ⟨r, hr⟩ := h.resolve_left (Ne.symm hs)
    let hit := fun i : Fin (bM q) => decide (flipSite i cell = target)
    have someHit : ((List.finRange (bM q)).find? hit).isSome :=
      List.find?_isSome.mpr ⟨r, List.mem_finRange r, by simp [hit, hr]⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp someHit
    have hfound : hit i := List.find?_some hi
    have found : flipSite i cell = target := of_decide_eq_true hfound
    simp only [predecessorOffset, hs, ite_false]
    change applyOffset ((List.finRange (bM q)).find? hit) cell = target
    rw [hi]
    exact found

private theorem edge_sites {q : ℕ} {u v : Position q} {useIndex : Fin 6}
    (edge : W6Edge q u v useIndex) : u.site = v.site ∨ ∃ r, flipSite r v.site = u.site := by
  cases edge with
  | computeToPort => exact Or.inl rfl
  | portToCompute => exact Or.inl rfl
  | turn r y a p low => exact Or.inr ⟨r, flipSite_involutive r y⟩
  | ascent r h y e a f p low =>
    obtain h | h := pairSite_eq_or_flip r (e == 1) (pairSite r (f == 1) y)
    · exact Or.inl (by simpa only [pairSite_pairSite] using h)
    · exact Or.inr ⟨r, by simpa only [pairSite_pairSite] using h.symm⟩
  | descent r h y e a f p low =>
    obtain h | h := pairSite_eq_or_flip r (f == 1) (pairSite r (e == 1) y)
    · exact Or.inl (by simpa only [pairSite_pairSite] using h)
    · exact Or.inr ⟨r, by simpa only [pairSite_pairSite] using h.symm⟩

/-- The local offset extracted for a selected predecessor reaches its actual site. -/
theorem predecessorOffset_gateInput {q : ℕ} {v : Position q} (gate : Gate v) (i : Fin gate.arity) :
    applyOffset (predecessorOffset v.site (gate.input i).position.site) v.site =
      (gate.input i).position.site := by
  have hm : gate.input i ∈ predecessors v := List.get_mem _ _
  have he : W6Edge q (gate.input i).position v (gate.input i).useIndex :=
    (predecessors_iff_edge ..).mp hm
  exact predecessorOffset_eq _ _ (edge_sites he)

end Obfuscation.OpenPower

end
