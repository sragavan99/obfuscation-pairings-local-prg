module

public import Obfuscation.Lib.FE1.TerminalSelectorSetup
public import Obfuscation.Lib.FE1.TerminalSelectorMajorant
public import Obfuscation.Lib.FE1.TerminalQuadCircuit

/-!
Checks one live suffix transition from a padded completed previous level,
including the native selector powers and the quadratic simulator's presence bit.
Outside Lean: Lean's dependent equality and function-update laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

abbrev TerminalSuffixIndex (C : Configuration) := Fin ((List.finRange C.levels).drop 1).length

namespace SetupPlan

variable (S : SetupPlan C I o)

theorem terminalLaterLevel_previous (i : TerminalSuffixIndex C) :
    InstructionList.previousLevel S.orderLaterLevels[i.val] = some (S.terminalPrevious i) := by
  unfold InstructionList.previousLevel
  have t := S.terminalLaterLevel_val i
  have hPos : 0 < S.orderLaterLevels[i.val].val := by omega
  rw [dite_eq_left hPos]
  apply congrArg some
  apply Fin.ext
  simp only [t, terminalPrevious, Nat.add_sub_cancel]

abbrev TerminalPreviousWord (i : TerminalSuffixIndex C) := S.plan.CompleteLevelWord (S.terminalPrevious i)

def terminalPreviousCiphertext (i : TerminalSuffixIndex C) (word : S.TerminalPreviousWord i) :
    def_bits (quadCiphertextLength C.pairing (C.groupIndex I)
      (S.plan.firstWidth (S.terminalPrevious i)) (S.plan.secondWidth (S.terminalPrevious i))) :=
  (S.plan.splitCompleteLevel (S.terminalPrevious i) word).ciphertext

/-- Native output powers when the previous complete quadratic word is present. -/
def terminalSuffixPowers (i : TerminalSuffixIndex C) (word : S.TerminalPreviousWord i)
    (tape : OrderSuffixLevelTape S.plan S.orderLaterLevels[i.val]) (column : ℕ) :
    C.pairing.Carrier .two (C.groupIndex I) (S.groups S.orderLaterLevels[i.val]) :=
  (selectorSuffixLevelOnTapes (S.groups (S.terminalPrevious i)) (S.groups S.orderLaterLevels[i.val])
    (S.terminalPreviousCiphertext i word) (S.plan.instructions.incoming S.orderLaterLevels[i.val])
    tape.1)[column]?.getD 0

/-- Native standalone suffix step, before updating the full level array. -/
def terminalSuffixResult (i : TerminalSuffixIndex C) (word : S.TerminalPreviousWord i)
    (tape : OrderSuffixLevelTape S.plan S.orderLaterLevels[i.val]) :
    Option (S.plan.CompleteLevelWord S.orderLaterLevels[i.val]) :=
  let t := S.orderLaterLevels[i.val]
  quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t)
    (fun q => S.terminalSuffixPowers i word tape q.val) tape.2

theorem orderSuffixStepOnTape_some_eq (i : TerminalSuffixIndex C) (words : S.plan.CompleteLevelWords)
    (tape : OrderSuffixLevelTape S.plan S.orderLaterLevels[i.val]) :
    S.orderSuffixStepOnTape (some words) S.orderLaterLevels[i.val] tape =
      (S.terminalSuffixResult i (words (S.terminalPrevious i)) tape).map
        (Function.update words S.orderLaterLevels[i.val]) := by
  simp only [orderSuffixStepOnTape, S.terminalLaterLevel_previous]
  rfl

end SetupPlan

private theorem terminalFinFun_heq {G : Type} (f : ℕ → G) {a b : ℕ} (h : a = b) :
    HEq (fun i : Fin a => f i.val) (fun i : Fin b => f i.val) := by
  cases h
  rfl

private theorem terminalPadQuadResult_congr {F : def_pairing} {κ w m u v q u' v' q' : ℕ} {desc : F.Desc κ}
    (h₁ : u = u') (h₂ : v = v') (h₃ : q = q')
    (forms : Fin q → QuadForm (F.Scalar κ desc) u v) (forms' : Fin q' → QuadForm (F.Scalar κ desc) u' v')
    (powers : Fin q → F.Carrier .two κ desc) (powers' : Fin q' → F.Carrier .two κ desc)
    (raw : QuadSimulatorSlot u v → def_bits w) (raw' : QuadSimulatorSlot u' v' → def_bits w)
    (hForm : HEq forms forms') (hPower : HEq powers powers') (hRaw : HEq raw raw') :
    terminalPadWord (m := m) (encodeQuadSimulatorResult (quadSimulatorBounded forms powers raw)) =
      terminalPadWord (m := m) (encodeQuadSimulatorResult (quadSimulatorBounded forms' powers' raw')) := by
  subst u' v' q'
  rw [eq_of_heq hForm, eq_of_heq hPower, eq_of_heq hRaw]

section Driver

variable {α : Type} {n U V Q : ℕ} (plans : α → SetupPlan C I o) (i : TerminalSuffixIndex C)

/-- The previous level enters as a padded complete word, independently of the other levels. -/
abbrev TerminalSuffixInput := (x : α) × (plans x).TerminalPreviousWord i

def terminalSuffixInputSource (common : α → def_bits n) (p : TerminalSuffixInput plans i) :
    def_bits (n + quadViewLength C.pairing (C.groupIndex I) U V Q) :=
  bitsAppend (common p.1) (terminalPadWord p.2)

set_option maxHeartbeats 950000 in
/-- A suffix transition with live metadata, scalar coefficients, and tape
words implements the exact native successful-predecessor step. -/
theorem terminalSuffixTransition_computes (common : α → def_bits n)
    (tape : (x : α) → OrderSuffixLevelTape (plans x).plan (plans x).orderLaterLevels[i.val])
    (live : TerminalSuffixInput plans i → TerminalQuadShape U V Q)
    (shape : ∀ p, (live p).left = (plans p.1).plan.firstWidth (plans p.1).orderLaterLevels[i.val] ∧
      (live p).right = (plans p.1).plan.secondWidth (plans p.1).orderLaterLevels[i.val] ∧
      (live p).keys = (plans p.1).plan.columns (plans p.1).orderLaterLevels[i.val])
    {guardCost formCost selectorCost tapeCost : ℕ}
    (readOld : QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common)
      (fun p => C.pairing.encodeDesc (C.groupIndex I) ((plans p.1).groups ((plans p.1).terminalPrevious i))) 0)
    (readNew : QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common)
      (fun p => C.pairing.encodeDesc (C.groupIndex I) ((plans p.1).groups (plans p.1).orderLaterLevels[i.val])) 0)
    (guard : ∀ s, QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common)
      (fun p (_ : Fin 1) => decide (live p = s)) guardCost)
    (readSelector : ∀ j : ℕ, j < Q → QuadComputes
      (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common) (fun p =>
        terminalSelectorColumnWord (terminalSelectorColumnRead ((plans p.1).groups ((plans p.1).terminalPrevious i))
          ((plans p.1).terminalPreviousCiphertext i p.2)
          ((plans p.1).plan.instructions.incoming (plans p.1).orderLaterLevels[i.val]) (tape p.1).1 j)) selectorCost)
    (forms : (s : TerminalQuadShape U V Q) → (p : TerminalSuffixInput plans i) → Fin s.keys →
      QuadForm (C.pairing.Scalar (C.groupIndex I) ((plans p.1).groups (plans p.1).orderLaterLevels[i.val])) s.left s.right)
    (raw : (s : TerminalQuadShape U V Q) → TerminalSuffixInput plans i → QuadSimulatorSlot s.left s.right →
      def_bits (C.scalarTapeWidth I))
    (readForm : ∀ s q j, QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common)
      (fun p => C.pairing.encodeScalar (C.groupIndex I) ((plans p.1).groups (plans p.1).orderLaterLevels[i.val])
        (forms s p q j)) formCost)
    (readTape : ∀ s j, QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common)
      (fun p => raw s p j) tapeCost)
    (formEq : ∀ p, HEq (forms (live p) p) ((plans p.1).plan.orderForms (C.rows I (plans p.1).wirings)
      (plans p.1).sharing ((plans p.1).groups (plans p.1).orderLaterLevels[i.val]) (plans p.1).orderLaterLevels[i.val]))
    (tapeEq : ∀ p, HEq (raw (live p) p) (tape p.1).2) :
    QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common)
      (fun p => terminalPadWord (m := terminalQuadResultWidth C.pairing (C.groupIndex I) U V Q)
        (encodeQuadSimulatorResult ((plans p.1).terminalSuffixResult i p.2 (tape p.1))))
      (terminalQuadGateBound C.pairing (C.groupIndex I) U V Q (C.scalarTapeWidth I) guardCost formCost
        (terminalSelectorColumnCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I) selectorCost selectorCost selectorCost)
        tapeCost) := by
  let src := terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common
  let old : QuadProcessor C.pairing (C.groupIndex I) src :=
    ⟨fun p => (plans p.1).groups ((plans p.1).terminalPrevious i), readOld⟩
  let next : QuadProcessor C.pairing (C.groupIndex I) src :=
    ⟨fun p => (plans p.1).groups (plans p.1).orderLaterLevels[i.val], readNew⟩
  let powers (s : TerminalQuadShape U V Q) (p : TerminalSuffixInput plans i) (q : Fin s.keys) : next.Group .two p :=
    (plans p.1).terminalSuffixPowers i p.2 (tape p.1) q.val
  have readPowers (s : TerminalQuadShape U V Q) (q : Fin s.keys) :
      next.GroupComputes .two (fun p => powers s p q)
        (terminalSelectorColumnCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I) selectorCost selectorCost selectorCost) :=
    terminalSelectorLevelColumn_computes old next _ _ _ _ _ _ (readSelector q.val (q.isLt.trans_le s.keys_le))
  apply (terminalQuad_computes next live forms powers raw guard readForm readPowers readTape).eq_output
  intro p
  obtain ⟨h₁, h₂, h₃⟩ := shape p
  apply terminalPadQuadResult_congr h₁ h₂ h₃ _ _ _ _ _ _ (formEq p) _ (tapeEq p)
  exact terminalFinFun_heq ((plans p.1).terminalSuffixPowers i p.2 (tape p.1)) h₃

end Driver

end Obfuscation.FE1

end
