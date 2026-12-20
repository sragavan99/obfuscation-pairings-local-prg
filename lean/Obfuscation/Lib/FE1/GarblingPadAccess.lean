module

public import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Proofs.def_exp_garbling
import Obfuscation.Lib.ExpGarbling.ExponentIdentities
import Obfuscation.Lib.Routing.LayoutTables
import Obfuscation.Lib.TrackC.OneShareCoins

/-!
Outside Lean: Mathlib's `List.Nodup.injective_get`, `List.inj_on_of_nodup_map`,
`StrictMono.injective`, `Fin.ext`, and Lean's `List.getElem_map`.

Checks that the private pad column assigned to a new hidden coordinate is unique
and cannot be assigned to any other coordinate in lem:exp-garbling-hybrid.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing

abbrev garblingOpeningPosition {q ellP : ℕ} (i : Sharing.OpeningIndex q ellP) : Position q :=
  ⟨scalarTrack i.2, gridSite i.1.1 i.1.2⟩

/-- The position and local band uniquely recover the opening coordinate. -/
theorem garblingOpeningPosition_band_injective {q ellP : ℕ} :
    Function.Injective (fun i : Sharing.OpeningIndex q ellP =>
      (garblingOpeningPosition i, scalarBand i.2)) := by
  intro i j same
  have pos := congrArg Prod.fst same
  have band := congrArg Prod.snd same
  have recover (s : Scalar q ellP) : scalarIndex (scalarTrack s) (scalarBand s) = s := by
    obtain ⟨_, _, _, _, _, _, bijective, _, _, _, _⟩ := Obfuscation.def_exp_garbling
    obtain ⟨⟨t, c⟩, rfl⟩ := (bijective q ellP).2 s
    simp
  have hrow : i.1.1 = j.1.1 := by simpa [Sharing.gridSite_row] using congrArg (fun v => v.site.row) pos
  have hcol : i.1.2 = j.1.2 := by simpa [Sharing.gridSite_column] using congrArg (fun v => v.site.column) pos
  have htrack : scalarTrack i.2 = scalarTrack j.2 := congrArg Position.track pos
  have hscalar : i.2 = j.2 := (recover i.2).symm.trans ((congrArg₂ scalarIndex htrack band).trans (recover j.2))
  exact Prod.ext (Prod.ext hrow hcol) hscalar

/-- A gate reads a predecessor at most once. -/
theorem gateInput_position_injective {q : ℕ} {v : Position q} (g : Gate v) :
    Function.Injective (fun i => (g.input i).position) := by
  intro i j h
  have fits (k : Fin g.arity) : (g.inputs k).val < ((predecessors v).map Incident.position).length := by
    simpa only [List.length_map] using (g.inputs k).isLt
  have eq : ((predecessors v).map Incident.position).get ⟨(g.inputs i).val, fits i⟩ =
      ((predecessors v).map Incident.position).get ⟨(g.inputs j).val, fits j⟩ := by
    simpa only [Gate.input, List.get_eq_getElem, List.getElem_map] using h
  have sameSlot := (predecessors_ports v).injective_get eq
  have sameVal : (g.inputs i).val = (g.inputs j).val :=
    congrArg (fun k : Fin ((predecessors v).map Incident.position).length => k.val) sameSlot
  exact (show StrictMono g.inputs from g.inOrder).injective (Fin.ext sameVal)

private theorem gateInput_use_determines_destination {q : ℕ} {u v w : Position q}
    (g : Gate v) (g' : Gate w) (i : Fin g.arity) (j : Fin g'.arity)
    (hi : (g.input i).position = u) (hj : (g'.input j).position = u)
    (sameUse : (g.input i).useIndex = (g'.input j).useIndex) : v = w := by
  have pred (p : Position q) (h : Gate p) (k : Fin h.arity) :
      W6Edge q (h.input k).position p (h.input k).useIndex :=
    (predecessors_iff_edge _ _ _).1 (List.get_mem _ _)
  have a : (⟨v, (g.input i).useIndex⟩ : Incident q) ∈ successors u :=
    (successors_iff_edge ..).2 (hi ▸ pred v g i)
  have b : (⟨w, (g'.input j).useIndex⟩ : Incident q) ∈ successors u :=
    (successors_iff_edge ..).2 (hj ▸ pred w g' j)
  exact congrArg Incident.position (List.inj_on_of_nodup_map (successors_ports u).2 a b sameUse)

/-- An opening coordinate newly hidden by the inactive label of its chosen predecessor. -/
structure GarblingPadAccess {q n o ellP : ℕ} (layout : Layout q n o) (x : def_bits n)
    (coins : WireCoins q ellP) (processed : List (Position q)) (live : Position q)
    (index : Sharing.OpeningIndex q ellP) where
  gate : Gate (garblingOpeningPosition index)
  row : Fin 64
  bit : Fin (ellM ellP)
  port : Fin gate.arity
  isGate : layout.cell (garblingOpeningPosition index) = .gate gate
  isBand : scalarBand index.2 = .gate row bit
  validRow : row.val < 2 ^ gate.arity
  visible : usesProcessedInactive gate (fun w => labelColour (label coins w (layout.values x w)))
    processed (colourWord gate.arity row.val) = false
  source : (gate.input port).position = live
  inactive : colourWord gate.arity row.val port ≠ labelColour (label coins live (layout.values x live))

/-- Column of the fresh row that is used in this coordinate. -/
def GarblingPadAccess.column {q n o ellP : ℕ} {layout : Layout q n o} {x : def_bits n}
    {coins : WireCoins q ellP} {processed : List (Position q)} {live : Position q}
    {index : Sharing.OpeningIndex q ellP} (a : GarblingPadAccess layout x coins processed live index) :
    Fin (wB ellP) := padColumn (a.gate.input a.port).useIndex
      (otherColourCode (colourWord a.gate.arity a.row.val) a.port) a.bit

private theorem padAccess_row_eq {q n o : ℕ} (layout : Layout q n o) {u v w : Position q}
    (pos : v = w) (g : Gate v) (g' : Gate w) (i : Fin g.arity) (j : Fin g'.arity)
    (vg : layout.cell v = .gate g) (wg : layout.cell w = .gate g')
    (hi : (g.input i).position = u) (hj : (g'.input j).position = u)
    (row row' : Fin 64) (hr : row.val < 2 ^ g.arity) (hr' : row'.val < 2 ^ g'.arity)
    (active : Bool) (hc : colourWord g.arity row.val i ≠ active)
    (hc' : colourWord g'.arity row'.val j ≠ active)
    (same : otherColourCode (colourWord g.arity row.val) i =
      otherColourCode (colourWord g'.arity row'.val) j) : row = row' := by
  subst w
  have sameGate : g = g' := Cell.gate.inj (vg.symm.trans wg)
  subst g'
  have samePort : i = j := gateInput_position_injective g (hi.trans hj.symm)
  subst j
  have colourEquals (a : Bool) (ha : a ≠ active) : a = !active := by
    cases active <;> cases a <;> simp_all
  obtain ⟨_, _, _, _, _, injective, _, _, _, _, _⟩ := Obfuscation.def_exp_garbling
  let a : {c : def_bits g.arity // c i = !active} := ⟨_, colourEquals _ hc⟩
  let b : {c : def_bits g.arity // c i = !active} := ⟨_, colourEquals _ hc'⟩
  have equal : a = b := injective g.arity g.arity_le i (!active) (a₁ := a) (a₂ := b) same
  exact Fin.ext (pairingNatWord_injective hr hr' (congrArg Subtype.val equal))

/-- Distinct new hidden coordinates use distinct columns of the challenge row. -/
theorem GarblingPadAccess.index_eq_of_column_eq {q n o ellP : ℕ} {layout : Layout q n o} {x : def_bits n}
    {coins : WireCoins q ellP} {processed : List (Position q)} {live : Position q}
    {i j : Sharing.OpeningIndex q ellP} (a : GarblingPadAccess layout x coins processed live i)
    (b : GarblingPadAccess layout x coins processed live j) (same : a.column = b.column) : i = j := by
  obtain ⟨_, _, _, _, bijective, _, _, _, _, _, _⟩ := Obfuscation.def_exp_garbling
  let params := fun {k : Sharing.OpeningIndex q ellP} (access : GarblingPadAccess layout x coins processed live k) =>
    ((access.gate.input access.port).useIndex,
      otherColourCode (colourWord access.gate.arity access.row.val) access.port, access.bit)
  have hparams : params a = params b := (bijective ellP).1 (a₁ := params a) (a₂ := params b) same
  have sameUse : (a.gate.input a.port).useIndex = (b.gate.input b.port).useIndex := congrArg Prod.fst hparams
  have pos := gateInput_use_determines_destination a.gate b.gate a.port b.port a.source b.source sameUse
  have sameColours : otherColourCode (colourWord a.gate.arity a.row.val) a.port =
      otherColourCode (colourWord b.gate.arity b.row.val) b.port := congrArg (fun p => p.2.1) hparams
  have rows := padAccess_row_eq layout pos a.gate b.gate a.port b.port a.isGate b.isGate a.source b.source
    a.row b.row a.validRow b.validRow _ a.inactive b.inactive sameColours
  have bits : a.bit = b.bit := congrArg (fun p => p.2.2) hparams
  have band : scalarBand i.2 = scalarBand j.2 := a.isBand.trans
    ((congrArg₂ ScalarBand.gate rows bits).trans b.isBand.symm)
  exact garblingOpeningPosition_band_injective (Prod.ext pos band)

/-- At a fixed opening coordinate all witnesses pick the same column. -/
theorem GarblingPadAccess.column_unique {q n o ellP : ℕ} {layout : Layout q n o} {x : def_bits n}
    {coins : WireCoins q ellP} {processed : List (Position q)} {live : Position q}
    {i : Sharing.OpeningIndex q ellP} (a b : GarblingPadAccess layout x coins processed live i) :
    a.column = b.column := by
  obtain ⟨g, r, k, p, hg, hb, hv, vis, hs, hi⟩ := a
  obtain ⟨g', r', k', p', hg', hb', hv', vis', hs', hi'⟩ := b
  have gateEq : g = g' := Cell.gate.inj (hg.symm.trans hg')
  subst g'
  have portEq : p = p' := gateInput_position_injective g (hs.trans hs'.symm)
  subst p'
  obtain ⟨rfl, rfl⟩ := ScalarBand.gate.inj (hb.symm.trans hb')
  rfl

end Obfuscation.FE1

end
