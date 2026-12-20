module

public import Obfuscation.Lib.FE1.OrderPrefixTape
public import Obfuscation.Lib.FE1.OrderSetupTapeLaw
public import Obfuscation.Lib.FE1.OrderStateInvariance
public import Obfuscation.Lib.FE1.OrderSelectorTapeLaw
public import Obfuscation.Lib.FE1.InstructionOffsets
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: cslib-frontier's `PMF.uniformOfFintype_map_equiv`,
`PMF.uniformOfFintype_prod` and `PMF.pi_uniformOfFintype`, Mathlib's
`Equiv.curry`, `Equiv.arrowCongr` and PMF map and bind equations, and
Lean's `Fin.cases` and dependent function update equations.
Checks the native state unaffected by refreshing only the setup and row
draws of one quadratic level in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

namespace SetupPlan

variable (S : SetupPlan C I o)

abbrev QuadraticRowDraws := (t : Fin C.levels) → Fin 6 → C.pairing.Scalar (C.groupIndex I) (S.groups t)

abbrev SelectorLevelDraws (t : Fin C.levels) :=
  (i : Fin (S.plan.instructions.levels t).selectors.length) →
    SelectorTapeDraws C.pairing (C.groupIndex I) (S.groups t) (S.nextDescription t)
      ((S.plan.instructions.levels t).selectors.get i)

abbrev LevelSelectorDraws := (t : Fin C.levels) → S.SelectorLevelDraws t

private def suffixDrawEquiv : S.EncryptionSuffixDraws ≃ S.QuadraticRowDraws × S.LevelSelectorDraws where
  toFun p := (fun t => (p t).1, fun t => (p t).2)
  invFun p t := (p.1 t, p.2 t)
  left_inv p := funext fun t => Prod.eta (p t)
  right_inv p := Prod.eta p

theorem uniformEncryptionSuffix_split :
    PMF.uniformOfFintype S.EncryptionSuffixDraws =
      (PMF.uniformOfFintype S.QuadraticRowDraws).bind fun rows =>
        (PMF.uniformOfFintype S.LevelSelectorDraws).map fun selectors t => (rows t, selectors t) := by
  rw [← PMF.uniformOfFintype_map_equiv S.suffixDrawEquiv.symm, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

theorem orderState_exact_draws (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I) :
    S.orderState x true =
      (PMF.uniformOfFintype (SetupDraws S)).bind fun setup =>
      (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind fun leading =>
      (PMF.uniformOfFintype S.QuadraticRowDraws).bind fun rows =>
      (PMF.uniformOfFintype S.LevelSelectorDraws).map fun selectors =>
        some (S.honestStateFromPrefix x fit (SetupDrawTail S setup) leading
          (S.packEncryptionSuffix (fun t => (rows t, selectors t)))) := by
  simp only [S.orderState_exact_prefix x fit prefixWidth, exactSetupTail_packed,
    PMF.pi_uniformOfFintype, PMF.bind_map, Function.comp_def, S.uniformEncryptionSuffix_split,
    PMF.map_bind, PMF.map_comp]

/-- A state on the exact draws, with quadratic and selector words separated. -/
@[expose] def honestStateOnDraws (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws) : OrderHonestState S :=
  S.honestStateFromPrefix x fit (SetupDrawTail S setup) leading
    (S.packEncryptionSuffix (fun t => (rows t, selectors t)))

theorem honestStateOnDraws_tape (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    H.encryption.tape =
      packEncryptionTape S ⟨Equiv.cast (congrArg def_bits prefixWidth.symm) (packEncryptionPrefix C I leading),
        fun t => (rows t, selectors t)⟩ := by
  have castList {u v : ℕ} (h : u = v) (bits : def_bits u) :
      List.ofFn bits = List.ofFn (Equiv.cast (congrArg def_bits h) bits) := by
    subst v
    rfl
  exact congrArg (· ++ S.packEncryptionSuffix (fun t => (rows t, selectors t)))
    (castList prefixWidth.symm (packEncryptionPrefix C I leading))

theorem publicInstructionOffsets (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) :
    (∀ t, (S.plan.instructions.levels t).rowStart =
      S.plan.instructions.prefixWidth + ∑ prior : Fin C.levels, if prior < t then
        6 * C.scalarTapeWidth I + ((S.plan.instructions.levels prior).selectors.map fun node =>
          node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum else 0) ∧
    ∀ (t : Fin C.levels) (i : Fin (S.plan.instructions.levels t).selectors.length),
      ((S.plan.instructions.levels t).selectors.get i).tapeStart =
        (S.plan.instructions.levels t).rowStart + 6 * C.scalarTapeWidth I +
        (((S.plan.instructions.levels t).selectors.take i.val).map fun node =>
          node.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum := by
  rw [hPlan]
  exact ⟨fun t => DescentPlan.instructionList_rowStart _ _ _ _ _ _ _ t,
    fun t i => (DescentPlan.instructionList_selector_get _ _ _ _ _ _ _ t i).1⟩

end SetupPlan

private def threeRowsEquiv (R : Type) : (Fin 3 → R) ≃ R × R × R where
  toFun f := (f 0, f 1, f 2)
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 (fun _ => p.2.2))
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

/-- The three fixed row slices form the typed quadratic encryption tape. -/
def quadRowsOfDraws {R : Type} (draw : Fin 6 → R) : QuadEncTape R :=
  ⟨fun i => draw (finProdFinEquiv ((0 : Fin 3), i)),
    fun i => draw (finProdFinEquiv ((1 : Fin 3), i)),
    fun i => draw (finProdFinEquiv ((2 : Fin 3), i))⟩

theorem uniform_quadRowsOfDraws (F : def_pairing) (κ : ℕ) (d : F.Desc κ) :
    (PMF.uniformOfFintype (Fin 6 → F.Scalar κ d)).map quadRowsOfDraws = quadEncTapeLaw F κ d := by
  let R := F.Scalar κ d
  let e :=
    (Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm (Equiv.refl R)).trans
      ((Equiv.curry (Fin 3) (Fin 2) R).trans (threeRowsEquiv (Fin 2 → R)))
  let pack (rows : (Fin 2 → R) × (Fin 2 → R) × (Fin 2 → R)) : QuadEncTape R :=
    ⟨rows.1, rows.2.1, rows.2.2⟩
  change (PMF.uniformOfFintype _).map (pack ∘ e) = _
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  unfold quadEncTapeLaw
  apply congrArg (PMF.uniformOfFintype (Fin 2 → R)).bind
  funext first
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl


namespace SetupPlan

variable (S : SetupPlan C I o) (x : def_bits I.messageWidth)
variable (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
variable (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)

include hPlan

private theorem publicPrefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I := by
  rw [hPlan]
  rfl

theorem honestStateOnDraws_fieldRows (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws) (t : Fin C.levels)
    (hfit : C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    (S.honestStateOnDraws x fit setup leading rows selectors).fieldRows t = quadRowsOfDraws (rows t) :=
  OrderHonestState.fieldRows_fromPacked _ _ (S.honestStateOnDraws_tape x fit (S.publicPrefixWidth hPlan) ..)
    t ((S.publicInstructionOffsets hPlan).1 t) hfit

theorem honestStateOnDraws_selectorWords (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws) (t : Fin C.levels)
    (i : Fin (S.plan.instructions.levels t).selectors.length) :
    let node := (S.plan.instructions.levels t).selectors.get i
    node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
      (S.honestStateOnDraws x fit setup leading rows selectors).encryption.tape =
      ({node with tapeStart := 0} : SelectionInstructions).selectorDrawWords C.pairing (C.groupIndex I)
        (C.scalarTapeWidth I) (packSelectorTape (C.scalarTapeWidth I) (selectors t i)) := by
  dsimp only
  rw [S.honestStateOnDraws_tape x fit (S.publicPrefixWidth hPlan)]
  exact selectorDrawWords_fromPacked S _ t i ((S.publicInstructionOffsets hPlan).1 t)
    ((S.publicInstructionOffsets hPlan).2 t i)

private theorem honestStateOnDraws_rowWord (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws) (t : Fin C.levels) (i : Fin 6) :
    tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels t).rowStart + i.val * C.scalarTapeWidth I)
      (S.honestStateOnDraws x fit setup leading rows selectors).encryption.tape =
      pairingNatWord (C.scalarTapeWidth I) (rows t i).val := by
  rw [S.honestStateOnDraws_tape x fit (S.publicPrefixWidth hPlan)]
  exact packEncryptionTape_readRow S _ t i ((S.publicInstructionOffsets hPlan).1 t)

omit hPlan in
theorem honestStateOnDraws_samePrefix (setup setup' : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows rows' : S.QuadraticRowDraws) (selectors selectors' : S.LevelSelectorDraws) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    let K := S.honestStateOnDraws x fit setup' leading rows' selectors'
    H.encryption.seeds = K.encryption.seeds ∧
    H.encryption.inputShares = K.encryption.inputShares ∧
    H.encryption.rawB = K.encryption.rawB := by
  have wiring (tail : List Bool) : (S.issue tail).publicKey.wirings = S.wirings := rfl
  dsimp only [honestStateOnDraws, honestStateFromPrefix]
  constructor
  · simp only [wiring]
  · exact ⟨rfl, rfl⟩

theorem honestStateOnDraws_words_eq (setup setup' : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows rows' : S.QuadraticRowDraws) (selectors selectors' : S.LevelSelectorDraws)
    (j : Fin C.levels) (same : selectors j = selectors' j) (node : SelectionInstructions)
    (hit : node ∈ (S.plan.instructions.levels j).selectors) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    let K := S.honestStateOnDraws x fit setup' leading rows' selectors'
    node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hit
  have a := S.honestStateOnDraws_selectorWords x fit hPlan setup leading rows selectors j i
  have b := S.honestStateOnDraws_selectorWords x fit hPlan setup' leading rows' selectors' j i
  dsimp only at a b
  rw [← same] at b
  exact a.trans b.symm

theorem honestStateOnDraws_rows_eq (setup setup' : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows rows' : S.QuadraticRowDraws) (selectors selectors' : S.LevelSelectorDraws)
    (j : Fin C.levels) (same : rows j = rows' j) (i : Fin 6) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    let K := S.honestStateOnDraws x fit setup' leading rows' selectors'
    tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels j).rowStart + i.val * C.scalarTapeWidth I)
      H.encryption.tape =
    tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels j).rowStart + i.val * C.scalarTapeWidth I)
      K.encryption.tape := by
  have a := S.honestStateOnDraws_rowWord x fit hPlan setup leading rows selectors j i
  have b := S.honestStateOnDraws_rowWord x fit hPlan setup' leading rows' selectors' j i
  rw [← same] at b
  exact a.trans b.symm

omit hPlan in
theorem honestStateOnDraws_master_eq (setup setup' : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows rows' : S.QuadraticRowDraws) (selectors selectors' : S.LevelSelectorDraws)
    (j : Fin C.levels) (fieldFit : C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (same : setup j = setup' j) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    let K := S.honestStateOnDraws x fit setup' leading rows' selectors'
    S.quadMaster j H.setupTail = S.quadMaster j K.setupTail := by
  change S.quadMaster j (SetupDrawTail S setup) = S.quadMaster j (SetupDrawTail S setup')
  simp only [SetupPlan.quadMaster, setupTape_readDraws S _ _ fieldFit, same]

theorem honestStateOnDraws_retain (t : Fin C.levels) (setup updatedSetup : SetupDraws S)
    (leading : OrderPrefixDraws C I) (rows updatedRows : S.QuadraticRowDraws)
    (selectors : S.LevelSelectorDraws)
    (fieldFit : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (sameSetup : ∀ j < t, setup j = updatedSetup j)
    (sameRows : ∀ j < t, rows j = updatedRows j) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    let K := S.honestStateOnDraws x fit updatedSetup leading updatedRows selectors
    H.quadData t = K.quadData t ∧
    H.finishOrderLevel (n := n) t = K.finishOrderLevel t := by
  let H := S.honestStateOnDraws x fit setup leading rows selectors
  let K := S.honestStateOnDraws x fit updatedSetup leading updatedRows selectors
  obtain ⟨seeds, shares, raw⟩ := S.honestStateOnDraws_samePrefix x fit setup updatedSetup leading
    rows updatedRows selectors selectors
  let words j := S.honestStateOnDraws_words_eq x fit hPlan setup updatedSetup leading rows updatedRows
    selectors selectors j rfl
  let readRows j hj := S.honestStateOnDraws_rows_eq x fit hPlan setup updatedSetup leading rows updatedRows
    selectors selectors j (sameRows j hj)
  let master j hj := S.honestStateOnDraws_master_eq x fit setup updatedSetup leading rows updatedRows
    selectors selectors j (fieldFit j) (sameSetup j hj)
  exact H.quadPrefix_congr K t master readRows (fun j _ => words j) shares seeds raw
    (H.readPointer_eq_of_selectorWords K seeds words)

end SetupPlan
end Obfuscation.FE1

end

