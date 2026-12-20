module

public import Obfuscation.Lib.FE1.SelectorContinuationPowers
public import Obfuscation.Lib.FE1.SelectiveSelectorRowComparison
public import Cslib.Probability.PMF

/-!
Checks the public flattening of the active selector output and the
unchanged columns and placements at the other nodes.
Outside Lean: Lean's finite list lookup and append equations, and
Mathlib's finite product equivalence.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability

variable {F : def_pairing} {κ ell : ℕ} {nodes : List SelectionInstructions}

abbrev SelectorNodeSlot (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :=
  SelectorOutputSlot F κ node.matchingCap (Fin node.grids) (Fin node.matchings)

def selectorNodeReadoutSlots (F : def_pairing) (κ : ℕ) (node : SelectionInstructions)
    (i : Fin (Fintype.card (SelectorNodeSlot F κ node))) : SelectorNodeSlot F κ node :=
  (Fintype.equivFin (SelectorNodeSlot F κ node)).symm i

abbrev selectorNodeReadoutWidth (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :=
  selectorRowReadoutLength F κ (Fintype.card (SelectorNodeSlot F κ node))

abbrev SelectorNodeReadoutInput (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :=
  (d : F.Desc κ) × node.PowerArray (F := F) (κ := κ) d

def selectorNodeReadoutSource (F : def_pairing) (κ : ℕ) (node : SelectionInstructions)
    (X : SelectorNodeReadoutInput F κ node) : def_bits (selectorNodeReadoutWidth F κ node) :=
  selectorRowReadout (selectorNodeReadoutSlots F κ node) X.1 X.2

/-- The live receiving description is carried by the row output. -/
def selectorNodeReadoutProcessor (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    QuadProcessor F κ (selectorNodeReadoutSource F κ node) where
  desc := Sigma.fst
  readDesc := (QuadComputes.project (Fin.castAdd _)).eq_output fun X => by
    funext i
    simp only [selectorNodeReadoutSource, selectorRowReadout, bitsAppend, Fin.append_left]

theorem selectorNodeReadout_power (F : def_pairing) (κ : ℕ) (node : SelectionInstructions)
    (slot : SelectorNodeSlot F κ node) :
    (selectorNodeReadoutProcessor F κ node).GroupComputes .two
      (fun X => X.2 slot.1 slot.2.1 slot.2.2.1 slot.2.2.2) 0 := by
  let ord := Fintype.equivFin (SelectorNodeSlot F κ node)
  refine (QuadComputes.project (fun i => Fin.natAdd _ (finProdFinEquiv (ord slot, i)))).eq_output ?_
  intro X
  funext i
  simp only [selectorNodeReadoutSource, selectorRowReadout, selectorNodeReadoutSlots, bitsAppend,
    Fin.append_right, Equiv.symm_apply_apply, ord, selectorNodeReadoutProcessor]

/-- Fixed data for the other nodes, including raw receiving-field words for the later honest nodes. -/
structure SelectorOtherNodeAdvice (F : def_pairing) (κ ell : ℕ) (node : SelectionInstructions) where
  data : SelectorData F κ node.matchingCap (Fin node.grids) (Fin node.matchings) Unit
  words : SelectorDrawWords F κ node.matchingCap ell (Fin node.grids) (Fin node.matchings)

/-- The placement randomness for one node that was already replaced. -/
structure SelectorOtherNodeTape (F : def_pairing) (κ ell : ℕ) (node : SelectionInstructions) where
  shifts : node.Omission → SelectorGuess node.matchingCap
  fresh : SelectorNodeSlot F κ node → def_bits ell

instance {node : SelectionInstructions} : Finite (SelectorOtherNodeTape F κ ell node) :=
  Finite.of_injective (fun tape : SelectorOtherNodeTape F κ ell node => (tape.shifts, tape.fresh)) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl)

/-- A placement draws the shifts and one fair word for every potential output. -/
def selectorOtherNodeTapeLaw (F : def_pairing) (κ ell : ℕ) (node : SelectionInstructions) :
    PMF (SelectorOtherNodeTape F κ ell node) :=
  (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind fun shifts =>
    (PMF.uniformOfFintype (SelectorNodeSlot F κ node → def_bits ell)).map (SelectorOtherNodeTape.mk shifts)

def selectorPlacedColumnsFromTapes (F : def_pairing) (κ : ℕ) {node : SelectionInstructions}
    (d : F.Desc κ) (advice : SelectorOtherNodeAdvice F κ ell node)
    (tape : SelectorOtherNodeTape F κ ell node) : List (F.Carrier .two κ d) :=
  (node.outputOrder F κ).map (selectorPlacedPowerOnTape d advice.data.correctPayloads tape.shifts tape.fresh)

def selectorHonestColumnsFromWords (F : def_pairing) (κ : ℕ) {node : SelectionInstructions}
    (d : F.Desc κ) (advice : SelectorOtherNodeAdvice F κ ell node) : List (F.Carrier .two κ d) :=
  node.columnPowers (selectorPowersOnTape d advice.data (advice.words.toCoins advice.data.old d))

/-- Evaluate one selected wire in the proper position of the active or surrounding nodes. -/
def selectorContinuationPower (i : Fin nodes.length)
    (advice : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice F κ ell (nodes.get j))
    (tapes : ∀ j : Fin nodes.length, SelectorOtherNodeTape F κ ell (nodes.get j))
    (X : SelectorNodeReadoutInput F κ (nodes.get i))
    (coord : (j : Fin nodes.length) × SelectorNodeSlot F κ (nodes.get j)) : F.Carrier .two κ X.1 :=
  let j := coord.1
  let slot := coord.2
  if hit : j = i then
    let p := cast (congrArg (fun k => SelectorNodeSlot F κ (nodes.get k)) hit) slot
    X.2 p.1 p.2.1 p.2.2.1 p.2.2.2
  else if j < i then
    selectorPlacedPowerOnTape X.1 (advice j).data.correctPayloads (tapes j).shifts (tapes j).fresh slot
  else selectorPowersOnTape X.1 (advice j).data ((advice j).words.toCoins (advice j).data.old X.1)
    slot.1 slot.2.1 slot.2.2.1 slot.2.2.2

/-- The public coordinates are flattened in exactly the order of the selector columns. -/
def selectorContinuationSlots (F : def_pairing) (κ : ℕ) (nodes : List SelectionInstructions) :
    List ((j : Fin nodes.length) × SelectorNodeSlot F κ (nodes.get j)) :=
  (List.finRange nodes.length).flatMap fun j => ((nodes.get j).outputOrder F κ).map (Sigma.mk j)

def selectorContinuationColumns (i : Fin nodes.length)
    (advice : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice F κ ell (nodes.get j))
    (tapes : ∀ j : Fin nodes.length, SelectorOtherNodeTape F κ ell (nodes.get j))
    (X : SelectorNodeReadoutInput F κ (nodes.get i)) : List (F.Carrier .two κ X.1) :=
  (selectorContinuationSlots F κ nodes).map (selectorContinuationPower i advice tapes X)

theorem selectorContinuationColumns_eq (i : Fin nodes.length)
    (advice : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice F κ ell (nodes.get j))
    (tapes : ∀ j : Fin nodes.length, SelectorOtherNodeTape F κ ell (nodes.get j))
    (X : SelectorNodeReadoutInput F κ (nodes.get i)) :
    selectorContinuationColumns i advice tapes X = (List.finRange nodes.length).flatMap fun j =>
      if h : j = i then (nodes.get j).columnPowers
        (cast (congrArg (fun k => (nodes.get k).PowerArray (F := F) (κ := κ) X.1) h.symm) X.2)
      else if j < i then selectorPlacedColumnsFromTapes F κ X.1 (advice j) (tapes j)
      else selectorHonestColumnsFromWords F κ X.1 (advice j) := by
  simp only [selectorContinuationColumns, selectorContinuationSlots, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro j _
  by_cases h : j = i
  · subst j
    simp only [selectorContinuationPower, dite_true, SelectionInstructions.columnPowers]
    rfl
  · simp only [selectorContinuationPower, h, dite_false]
    by_cases hlt : j < i
    · simp only [hlt, ite_true, selectorPlacedColumnsFromTapes]
    · simp only [hlt, ite_false, selectorHonestColumnsFromWords, SelectionInstructions.columnPowers]

/-- Uniform gate allowance for one wire read from the concatenated columns. -/
def selectorContinuationColumnCost (F : def_pairing) (κ ell : ℕ) (nodes : List SelectionInstructions) :=
  quadProcessorUnit F κ + selectorPlacedPowerCost F κ ell +
    (nodes.map fun node => SelectorHonestCircuit.honestPowerCost F κ node.matchingCap ell).sum

private theorem listCost_le_sum {β : Type} (cost : β → ℕ) (xs : List β) {x : β} (hx : x ∈ xs) :
    cost x ≤ (xs.map cost).sum := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem selectorContinuationColumn_computes (i : Fin nodes.length)
    (advice : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice F κ ell (nodes.get j))
    (tapes : ∀ j : Fin nodes.length, SelectorOtherNodeTape F κ ell (nodes.get j)) (k : ℕ) :
    (selectorNodeReadoutProcessor F κ (nodes.get i)).GroupComputes .two
      (fun X => (selectorContinuationColumns i advice tapes X)[k]?.getD 0)
      (selectorContinuationColumnCost F κ ell nodes) := by
  let K := selectorNodeReadoutProcessor F κ (nodes.get i)
  cases hs : (selectorContinuationSlots F κ nodes)[k]? with
  | none =>
    have h := (K.groupZero .two).eq_output (f' := fun X => F.encode .two κ X.1
      ((selectorContinuationColumns i advice tapes X)[k]?.getD 0)) fun X => by
        simp only [selectorContinuationColumns, List.getElem?_map, hs, Option.map_none, Option.getD_none]
        rfl
    exact h.budget (Nat.le_add_right_of_le (Nat.le_add_right _ _))
  | some coord =>
    obtain ⟨j, slot⟩ := coord
    have get (X : SelectorNodeReadoutInput F κ (nodes.get i)) :
        (selectorContinuationColumns i advice tapes X)[k]?.getD 0 =
          selectorContinuationPower i advice tapes X ⟨j, slot⟩ := by
      simp only [selectorContinuationColumns, List.getElem?_map, hs, Option.map_some, Option.getD_some]
    by_cases h : j = i
    · subst j
      refine ((selectorNodeReadout_power F κ (nodes.get i) slot).eq_output ?_).budget (Nat.zero_le _)
      intro X
      change _ = F.encode .two κ X.1 ((selectorContinuationColumns i advice tapes X)[k]?.getD 0)
      rw [get]
      simp only [selectorContinuationPower, dite_true]
      rfl
    · by_cases hlt : j < i
      · refine ((selectorPlacedPower_computes K (advice j).data.correctPayloads
          (tapes j).shifts (tapes j).fresh slot).eq_output ?_).budget ?_
        · intro X
          change _ = F.encode .two κ X.1 ((selectorContinuationColumns i advice tapes X)[k]?.getD 0)
          rw [get]
          simp only [selectorContinuationPower, h, hlt, dite_false, ite_true]
          rfl
        · unfold selectorContinuationColumnCost
          omega
      · refine ((SelectorHonestCircuit.honestPower_computes K (advice j).data (advice j).words slot).eq_output ?_).budget ?_
        · intro X
          change _ = F.encode .two κ X.1 ((selectorContinuationColumns i advice tapes X)[k]?.getD 0)
          rw [get]
          simp only [selectorContinuationPower, h, hlt, dite_false, ite_false]
          rfl
        · have hmem := listCost_le_sum (fun node => SelectorHonestCircuit.honestPowerCost F κ node.matchingCap ell)
            nodes (List.get_mem nodes j)
          unfold selectorContinuationColumnCost
          omega

end Obfuscation.FE1

end
