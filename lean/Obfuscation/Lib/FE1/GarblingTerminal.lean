module

public import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Lib.ExpGarbling.ExponentIdentities
import Obfuscation.Lib.FE1.GarblingCoins
import Obfuscation.Lib.Routing.LayoutTables

/-!
Outside Lean: Lean's `List.any_eq_true`, `List.any_eq_false`, `List.all_eq_true`,
`List.find?_some`, `List.find?_eq_none`, `List.take_length`, `Bool.xor` identities,
and Mathlib's `PMF.map_bind`, `PMF.map_comp` and `PMF.bind_map`.

Checks the fully processed garbling's pointwise agreement with the active-label
readout in lem:exp-garbling-hybrid.
-/

public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing

/-- After all positions are processed, the active labels and the clear output determine the readout. -/
theorem hybridScalar_terminal {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}
    (layout : Layout q n o) (x : def_bits n) (coins : WireCoins q ellP)
    (matrix : MatrixPower F κ d ellP) (fresh : Sharing.OpeningIndex q ellP → F.Scalar κ d)
    (index : Sharing.OpeningIndex q ellP) :
    hybridScalar layout x coins matrix (orderedPositions q) none fresh index =
      terminalGarblingScalar layout (layout.eval x) (fun v => label coins v (layout.values x v))
        matrix fresh index := by
  classical
  let v : Position q := ⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩
  have values := layoutValues_fixed (orderedCandidateGraph q) layout x v
  cases band : scalarBand index.2 with
  | source k =>
    simp only [hybridScalar, terminalGarblingScalar, band]
    rw [show (⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩ : Position q) = v from rfl]
    cases cell : layout.cell v <;> simp [cell, sourceValue, values, Cell.value, bracketElement]
  | gate row k =>
    simp only [hybridScalar, terminalGarblingScalar, band]
    rw [show (⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩ : Position q) = v from rfl]
    cases cell : layout.cell v with
    | zero => rfl
    | const b => rfl
    | input j => rfl
    | gate gate =>
      by_cases hrow : row.val < 2 ^ gate.arity
      · simp only [hrow, ↓reduceIte]
        let colours := colourWord gate.arity row.val
        let active := fun w => label coins w (layout.values x w)
        by_cases good : ∀ j, colours j = labelColour (active (gate.input j).position)
        · have noInactive : usesProcessedInactive gate (fun w => labelColour (active w))
              (orderedPositions q) colours = false := by
            apply List.any_eq_false.mpr
            intro j _
            simp [good j]
          have allActive : ((List.finRange gate.arity).all fun j =>
              colours j == labelColour (active (gate.input j).position)) = true :=
            List.all_eq_true.mpr fun j _ => beq_iff_eq.mpr (good j)
          have unmask (j : Fin gate.arity) : (colours j ^^ wireMask coins (gate.input j).position) =
              layout.values x (gate.input j).position := by
            rw [good j]
            dsimp only [active]
            rw [labelColour_label]
            cases layout.values x (gate.input j).position <;>
              cases wireMask coins (gate.input j).position <;> rfl
          dsimp only [colours, active] at noInactive allActive unmask
          simp only [noInactive, allActive, Bool.false_eq_true, ↓reduceIte, garblingPadAt, unmask]
          rw [values, cell]
          rfl
        · obtain ⟨j, hj⟩ := not_forall.mp good
          have isInactive : usesProcessedInactive gate (fun w => labelColour (active w))
              (orderedPositions q) colours = true := by
            apply List.any_eq_true.mpr
            refine ⟨j, List.mem_finRange j, ?_⟩
            simp [mem_orderedPositions, hj]
          have notAllActive : ((List.finRange gate.arity).all fun a =>
              colours a == labelColour (active (gate.input a).position)) = false := by
            apply Bool.eq_false_iff.mpr
            intro hall
            exact hj (beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_finRange j)))
          dsimp only [colours, active] at isInactive notAllActive
          simp only [isInactive, notAllActive, Bool.false_eq_true, ↓reduceIte]
      · simp [hrow]
  | mask =>
    simp only [hybridScalar, terminalGarblingScalar, band]
    rw [show (⟨scalarTrack index.2, gridSite index.1.1 index.1.2⟩ : Position q) = v from rfl]
    cases found : (List.finRange o).find? (fun j => layout.output j == v) with
    | none =>
      have noOutput : isOutput layout v = false := by
        apply List.any_eq_false.mpr
        intro j hj
        simpa using List.find?_eq_none.mp found j hj
      simp [noOutput]
    | some j =>
      have output : layout.output j = v := beq_iff_eq.mp (List.find?_some (p := fun i => layout.output i == v) found)
      have isOut : isOutput layout v = true := List.any_eq_true.mpr
        ⟨j, List.mem_finRange j, by simp [output]⟩
      simp [isOut, Layout.eval, output, labelColour_label]

/-- The last prefix law is the terminal law on the clear output. -/
theorem garblingPrefixLaw_terminal (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) :
    garblingPrefixLaw F κ ellP layout x (orderedPositions q).length =
      garblingTerminalLaw F κ ellP layout (layout.eval x) := by
  simp only [garblingPrefixLaw, garblingTerminalLaw, List.take_length]
  refine congrArg ((F.setup κ).bind) (funext fun d => ?_)
  refine congrArg ((Cslib.Probability.PMF.uniformOfFintype
    (Matrix (Fin 2) (Fin (wB ellP)) (F.Scalar κ d))).bind) (funext fun matrix => ?_)
  unfold garblingLayerLaw
  rw [PMF.map_bind, ← garblingWordLaw_active (layout.values x), PMF.bind_map]
  refine congrArg ((garblingWordLaw q (wireCoinWidth ellP)).bind) (funext fun coins => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun f => (Cslib.Probability.PMF.uniformOfFintype
    (Sharing.OpeningIndex q ellP → F.Scalar κ d)).map f) (funext fun fresh => ?_)
  exact congrArg (fun scalar => (⟨d, ⟨scalar, def_bracket F .two κ d matrix⟩⟩ : GarblingView F κ q ellP))
    (funext (hybridScalar_terminal layout x coins _ fresh))

end Obfuscation.FE1

end
