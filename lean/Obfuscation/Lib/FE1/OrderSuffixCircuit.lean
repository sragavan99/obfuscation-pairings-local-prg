module

public import Obfuscation.Lib.FE1.OrderSuffixTape
public import Obfuscation.Lib.FE1.OrderFormCircuit
public import Obfuscation.Lib.FE1.QuadSimulatorCircuit

/-!
Checks a fixed-tape suffix circuit, including a single success bit and the
complete level words. The expense at each level is bounded explicitly by
the selector and quadratic circuits.
Outside Lean: Lean's `Function.update` equations and cslib's finite append wiring.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- A representation of a partial simulation by a success bit and encoded level words. -/
structure OrderSuffixStateComputes (S : SetupPlan C I o) {α : Type} {n : ℕ}
    (src : α → def_bits n) (state : α → S.suffixState) (cost : ℕ) where
  ok : α → Bool
  words : α → S.plan.CompleteLevelWords
  state_eq : ∀ x, state x = if ok x then some (words x) else none
  ok_computes : QuadComputes src (fun x (_ : Fin 1) => ok x) cost
  word_computes : ∀ t, QuadComputes src (fun x => words x t) cost

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- Allow each group description to arrive on the input wires. -/
def suffixWithGroups (groups : C.LevelDescriptions I) : SetupPlan C I o := { S with groups := groups }

/-- The suffix step gate allowance before converting to circuit size. -/
def orderSuffixStepGateBound (width : ℕ) (t : Fin C.levels) (cap : ℕ) : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let ellP := C.scalarTapeWidth I
  let P := S.plan
  cap + 4 + quadSimulatorGates F κ (P.firstWidth t) (P.secondWidth t) (P.columns t)
    (quadProcessorUnit F κ + orderFormScalarGates F κ width + selectorSuffixPowerCost F κ ellP cap +
      reshareDrawCost F κ ellP)

/-- Compose the step bounds in the public level order. -/
def orderSuffixGateBound (width : ℕ) (levels : List (Fin C.levels)) (initial : ℕ) : ℕ :=
  levels.foldl (fun cap t => S.orderSuffixStepGateBound width t cap) initial

theorem result_ok {w : ℕ} (res : Option (def_bits w)) (i : Fin 1) :
    encodeQuadSimulatorResult res (Fin.castAdd w i) = res.isSome := by
  cases res with
  | none => rfl
  | some payload => exact Fin.append_left (fun _ : Fin 1 => true) payload i

theorem result_word {w : ℕ} (res : Option (def_bits w)) (i : Fin w) :
    encodeQuadSimulatorResult res (Fin.natAdd 1 i) = (res.getD (fun _ => false)) i := by
  cases res with
  | none => rfl
  | some payload => exact Fin.append_right (fun _ : Fin 1 => true) payload i

theorem readLevelCiphertext {α : Type} {n cost : ℕ} {src : α → def_bits n}
    (level : Fin C.levels) {word : α → S.plan.CompleteLevelWord level}
    (h : QuadComputes src word cost) :
    QuadComputes src (fun x => (S.plan.splitCompleteLevel level (word x)).ciphertext) cost :=
  (h.select (fun bit => Fin.natAdd _ (Fin.natAdd _ bit))).eq_output fun _ => rfl

set_option maxHeartbeats 1100000 in
/-- Extend any previous bounded state circuit by one suffix level. -/
def orderSuffixStep_computes {α : Type} {n cap width : ℕ} {src : α → def_bits n}
    (K : Fin C.levels → QuadProcessor C.pairing (C.groupIndex I) src)
    (t : Fin C.levels) (tape : OrderSuffixLevelTape S.plan t)
    (fits : ∀ q i, (S.plan.coefficient (C.rows I S.wirings) S.sharing t q i).natAbs < 2 ^ width)
    {state : α → S.suffixState} (hstate : OrderSuffixStateComputes S src state cap) :
    OrderSuffixStateComputes S src
      (fun x => (S.suffixWithGroups (fun t => (K t).desc x)).orderSuffixStepOnTape (state x) t tape)
      (S.orderSuffixStepGateBound width t cap) := by
  classical
  cases hp : InstructionList.previousLevel t with
  | none =>
    refine ⟨fun _ => false, hstate.words, ?_, QuadComputes.zero.budget (Nat.zero_le _), ?_⟩
    · intro x
      cases hs : state x
      all_goals simp only [orderSuffixStepOnTape, hp, Bool.false_eq_true, ite_false]
      all_goals rfl
    · intro i
      refine (hstate.word_computes i).budget ?_
      dsimp only [orderSuffixStepGateBound]
      omega
  | some old =>
    let F := C.pairing
    let κ := C.groupIndex I
    let ellP := C.scalarTapeWidth I
    let P := S.plan
    let ct := fun x => (P.splitCompleteLevel old (hstate.words x old)).ciphertext
    have hct : QuadComputes src ct cap := S.readLevelCiphertext old (hstate.word_computes old)
    let powers x := selectorSuffixLevelOnTapes (u := P.firstWidth old) ((K old).desc x) ((K t).desc x)
      (ct x) (P.instructions.incoming t) tape.1
    let form := fun x => P.orderForms (C.rows I S.wirings) S.sharing ((K t).desc x) t
    let output := fun x => quadSimulatorBounded (form x) (fun j => (powers x)[j.val]?.getD 0) tape.2
    let localCap := quadSimulatorGates F κ (P.firstWidth t) (P.secondWidth t) (P.columns t)
      (quadProcessorUnit F κ + orderFormScalarGates F κ width + selectorSuffixPowerCost F κ ellP cap +
        reshareDrawCost F κ ellP)
    have hPower (i : Fin (P.columns t)) : (K t).GroupComputes .two (fun x => (powers x)[i.val]?.getD 0)
        (selectorSuffixPowerCost F κ ellP cap) :=
      selectorSuffixLevelColumn_computes (K old) (K t) (P.instructions.incoming t) tape.1 hct i.val
    have hForm : ∀ q i, (K t).ScalarComputes (fun x => form x q i) (orderFormScalarGates F κ width) :=
      P.orderForms_computes (K t) (C.rows I S.wirings) S.sharing t fits
    have hOutput : QuadComputes src (fun x => encodeQuadSimulatorResult (output x)) localCap :=
      quadSimulatorBounded_computes (K t) hForm hPower (fun i => QuadComputes.const (tape.2 i))
    have hQuadOk := (hOutput.select (Fin.castAdd _)).eq_output (f' := fun x (_ : Fin 1) => (output x).isSome)
      fun x => funext (result_ok (output x))
    have hQuadWord := (hOutput.select (Fin.natAdd 1)).eq_output fun x => funext (result_word (output x))
    let ok := fun x => hstate.ok x && (output x).isSome
    let words := fun x => Function.update (hstate.words x) t ((output x).getD (fun _ => false))
    refine ⟨ok, words, ?_, ?_, ?_⟩
    · intro x
      dsimp only [ok, words]
      rw [hstate.state_eq x]
      by_cases he : hstate.ok x = true
      · simp only [he, ite_true, Bool.true_and, orderSuffixStepOnTape, hp, suffixWithGroups]
        change Option.map (Function.update (hstate.words x) t) (output x) = _
        cases output x <;> rfl
      · have hn : hstate.ok x = false := Bool.eq_false_iff.mpr he
        simp only [hn, Bool.false_eq_true, Bool.false_and, ite_false, orderSuffixStepOnTape]
        rfl
    · have h := hstate.ok_computes.mux hQuadOk QuadComputes.zero
      refine (h.eq_output (f' := fun x (_ : Fin 1) => ok x) fun x => ?_).budget ?_
      · funext i
        cases h : hstate.ok x <;> simp [ok, h]
      · dsimp only [orderSuffixStepGateBound, localCap, F, κ, P, ellP]
        omega
    · intro i
      by_cases hi : i = t
      · subst i
        have h := hQuadWord.eq_output (f' := fun x => words x t) fun x => by simp [words]
        exact h.budget (by dsimp only [orderSuffixStepGateBound, localCap, F, κ, P, ellP]; omega)
      · have h := (hstate.word_computes i).eq_output (f' := fun x => words x i) fun x => by simp [words, hi]
        exact h.budget (by dsimp only [orderSuffixStepGateBound]; omega)

/-- Compose the circuits in public order. Only the descriptions and starting state are live. -/
def orderSuffixOnTapes_computes {α : Type} {n cap width : ℕ} {src : α → def_bits n}
    (K : Fin C.levels → QuadProcessor C.pairing (C.groupIndex I) src)
    (fits : ∀ (t : Fin C.levels) (q : Fin (S.plan.columns t)) i, (S.plan.coefficient (C.rows I S.wirings) S.sharing t q i).natAbs < 2 ^ width)
    (levels : List (Fin C.levels)) (tape : OrderSuffixTapes S.plan levels)
    {state : α → S.suffixState} (hstate : OrderSuffixStateComputes S src state cap) :
    OrderSuffixStateComputes S src
      (fun x => (S.suffixWithGroups (fun t => (K t).desc x)).orderSuffixOnTapes levels tape (state x))
      (S.orderSuffixGateBound width levels cap) := by
  induction levels generalizing cap state with
  | nil => exact hstate
  | cons t ts ih =>
    exact ih tape.2 (S.orderSuffixStep_computes K t tape.1 (fits t) hstate)

end SetupPlan

end Obfuscation.FE1

end
