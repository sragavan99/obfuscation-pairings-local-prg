module

public import Obfuscation.Lib.FE1.GarblingResample
import Obfuscation.Proofs.def_exp_garbling
import Obfuscation.Lib.ExpGarbling.ExponentIdentities
import Obfuscation.Lib.Routing.LayoutTables
import Mathlib.Data.List.Basic

/-!
Outside Lean: Mathlib's `List.mem_take_iff_idxOf_lt`, `List.Nodup.idxOf_getElem`,
`finProdFinEquiv.symm_apply_apply`, `Finset.sum_congr`, and Lean's Boolean identities.

Checks that the inactive vector of the current wire is used only through the
challenge pad in lem:exp-garbling-hybrid.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability.PMF ExpGarbling Routing

/-- Read the packed tape at the slot of a label word. -/
theorem labelWord_label {q ellP : ℕ} (coins : WireCoins q ellP) (v : Position q) (b : Bool)
    (i : Fin 2) (k : Fin ellP) : labelWord (label coins v b) i k = coins v (labelCoinIndex b i k) := by
  have inv := finProdFinEquiv.symm_apply_apply (i, k)
  change label coins v b (Fin.castAdd 1 (finProdFinEquiv (i, k))) = _
  simp only [label, Fin.addCases_left]
  change coins v (labelCoinIndex b (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2) = _
  rw [inv]

private theorem mask_agree {q ellP : ℕ} {u : Position q} {value : Bool} {a b : WireCoins q ellP}
    (h : AgreeOutsideInactive u value a b) (v : Position q) : wireMask a v = wireMask b v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, disjoint⟩ := Obfuscation.def_exp_garbling
  apply h _ _ (Or.inr ?_)
  rintro ⟨⟨i, k⟩, equal⟩
  exact disjoint ellP (!value) i k equal

private theorem label_agree {q ellP : ℕ} {u : Position q} {value : Bool} {a b : WireCoins q ellP}
    (h : AgreeOutsideInactive u value a b) (v : Position q) (bit : Bool) (uses : v ≠ u ∨ bit = value) :
    label a v bit = label b v bit := by
  obtain ⟨_, _, _, _, _, _, _, _, _, distinct, _⟩ := Obfuscation.def_exp_garbling
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [label, Fin.addCases_left]
    apply h _ _
    rcases uses with different | same
    · exact Or.inl different
    · right
      rintro ⟨⟨i, s⟩, equal⟩
      have indexEq : labelCoinIndex (!value) i s = labelCoinIndex bit k.divNat k.modNat := equal
      have tup := distinct ellP (a₁ := (!value, i, s)) (a₂ := (bit, k.divNat, k.modNat)) indexEq
      have eq := congrArg (fun p : Bool × Fin 2 × Fin ellP => p.1) tup
      exact Bool.not_ne_self value (eq.trans same)
  · simp [label, mask_agree h]

private theorem earlier_in_prefix {q : ℕ} (step : Fin (orderedPositions q).length)
    {v : Position q} (g : Gate v) (hv : v = (orderedPositions q).get step) (port : Fin g.arity) :
    (g.input port).position ∈ (orderedPositions q).take step.val := by
  rw [List.mem_take_iff_idxOf_lt (mem_orderedPositions _)]
  have earlier := (orderedCandidateGraph q).earlier _ (g.input port) (List.get_mem _ _)
  rw [congrArg (fun w => (orderedPositions q).idxOf w) hv] at earlier
  simpa only [List.get_eq_getElem, (orderedCandidateGraph q).nodup.idxOf_getElem step.val step.isLt] using earlier

/-- For a prescribed challenge row, the two inactive words of the current wire are dead reads. -/
theorem hybridScalar_inactive_congr {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length)
    (matrix : MatrixPower F κ d ellP) (rowPower : Fin (wB ellP) → F.Carrier .two κ d)
    (fresh : Sharing.OpeningIndex q ellP → F.Scalar κ d) {a b : WireCoins q ellP}
    (h : AgreeOutsideInactive ((orderedPositions q).get step) (layout.values x ((orderedPositions q).get step)) a b)
    (index : Sharing.OpeningIndex q ellP) :
    hybridScalar layout x a matrix ((orderedPositions q).take step.val)
      (some ((orderedPositions q).get step, rowPower)) fresh index =
    hybridScalar layout x b matrix ((orderedPositions q).take step.val)
      (some ((orderedPositions q).get step, rowPower)) fresh index := by
  classical
  let u := (orderedPositions q).get step
  let v : Position q := ⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩
  let prefixPositions := (orderedPositions q).take step.val
  let value := layout.values x
  have active (w : Position q) : label a w (value w) = label b w (value w) := by
    by_cases hw : w = u
    · exact label_agree h _ _ (Or.inr (congrArg value hw))
    · exact label_agree h _ _ (Or.inl hw)
  have active' (w : Position q) : label a w (layout.values x w) = label b w (layout.values x w) := active w
  have pad (w : Position q) (bit : Bool) (c : Fin (wB ellP)) :
      garblingPadAt matrix a value (some (u, rowPower)) w bit c =
        garblingPadAt matrix b value (some (u, rowPower)) w bit c := by
    simp only [garblingPadAt]
    split
    · rfl
    · rename_i hcase
      by_cases hw : w = u
      · subst w
        have hb : bit = value u := by by_contra ne; exact hcase ⟨rfl, ne⟩
        rw [hb, active]
      · rw [label_agree h w bit (Or.inl hw)]
  cases band : scalarBand index.2 with
  | source k =>
    simp only [hybridScalar, band]
    rw [show (⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩ : Position q) = v from rfl]
    have fixed := layoutValues_fixed (orderedCandidateGraph q) layout x v
    cases cell : layout.cell v with
    | zero =>
      have hv : value v = false := by rw [show value v = layout.values x v from rfl, fixed, cell]; rfl
      simp only [sourceValue, Option.map_some, Option.getD_some]
      rw [← hv, active]
    | const bit =>
      have hv : value v = bit := by rw [show value v = layout.values x v from rfl, fixed, cell]; rfl
      simp only [sourceValue, Option.map_some, Option.getD_some]
      rw [← hv, active]
    | input i =>
      have hv : value v = x i := by rw [show value v = layout.values x v from rfl, fixed, cell]; rfl
      simp only [sourceValue, Option.map_some, Option.getD_some]
      rw [← hv, active]
    | gate g => rfl
  | mask => simp only [hybridScalar, band, mask_agree h]
  | gate row k =>
    simp only [hybridScalar, band]
    rw [show (⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩ : Position q) = v from rfl]
    cases cell : layout.cell v with
    | zero => rfl
    | const bit => rfl
    | input i => rfl
    | gate gate =>
      by_cases hrow : row.val < 2 ^ gate.arity
      · simp only [hrow, ↓reduceIte, active', mask_agree h]
        let colours := colourWord gate.arity row.val
        let activeColour := fun w => labelColour (label b w (value w))
        let args := fun j => colours j ^^ wireMask b (gate.input j).position
        have pads (j : Fin gate.arity) := pad (gate.input j).position (args j)
          (padColumn (gate.input j).useIndex (otherColourCode colours j) k)
        dsimp only [args, colours, u, value] at pads
        simp only [pads]
        by_cases live : usesProcessedInactive gate activeColour prefixPositions colours = false
        · change (if usesProcessedInactive gate activeColour prefixPositions colours then _ else _) = _
          rw [live]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have output : v ≠ u ∨ gate.table args = value u := by
            by_cases hv : v = u
            · right
              have inputIsActive (j : Fin gate.arity) : colours j = activeColour (gate.input j).position := by
                by_contra ne
                have fires : usesProcessedInactive gate activeColour prefixPositions colours = true := by
                  apply List.any_eq_true.mpr
                  refine ⟨j, List.mem_finRange j, ?_⟩
                  have earlier : (gate.input j).position ∈ prefixPositions := earlier_in_prefix step gate hv j
                  simp [earlier, ne]
                rw [live] at fires
                cases fires
              have arg_eq (j : Fin gate.arity) : args j = value (gate.input j).position := by
                dsimp only [args]
                rw [inputIsActive j]
                dsimp only [activeColour]
                simp [labelColour_label]
              rw [← hv, show value v = layout.values x v from rfl,
                layoutValues_fixed (orderedCandidateGraph q) layout x v, cell]
              exact congrArg gate.table (funext arg_eq)
            · exact Or.inl hv
          have sameOutput := congrFun (label_agree h v _ output) k
          dsimp only [args, colours] at sameOutput
          simp only [sameOutput]
        · have hidden : usesProcessedInactive gate activeColour prefixPositions colours = true :=
            Bool.eq_true_of_not_eq_false live
          dsimp only [activeColour, prefixPositions, colours, value] at hidden
          simp only [hidden, ↓reduceIte]
      · simp [hrow]

end Obfuscation.FE1

end
