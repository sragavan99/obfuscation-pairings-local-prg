module

public import Obfuscation.Lib.FE1.OrderSuffixCircuit
public import Obfuscation.Lib.FE1.OrderTerminalTape
public import Obfuscation.Lib.FE1.TerminalQuadWires
public import Obfuscation.Lib.FE1.TerminalTapeSlices

/-!
Checks the live root-to-suffix circuit composition on padded complete words,
with failure propagated by a single success bit and one bound for the sweep.
Outside Lean: Lean's `Function.update`, option map and finite ordinal equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ}

namespace SetupPlan

/-- The newly produced word depends only on the preceding complete level. -/
def terminalStepResult (S : SetupPlan C I o) (t old : Fin C.levels)
    (tape : OrderSuffixLevelTape S.plan t) (previous : S.plan.CompleteLevelWord old) :
    Option (S.plan.CompleteLevelWord t) :=
  let ct := (S.plan.splitCompleteLevel old previous).ciphertext
  let powers := selectorSuffixLevelOnTapes (u := S.plan.firstWidth old) (v := S.plan.secondWidth old)
    (S.groups old) (S.groups t) ct (S.plan.instructions.incoming t) tape.1
  quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t)
    (fun j => powers[j.val]?.getD 0) tape.2

end SetupPlan

/-- The success bit records precisely when the native state has a complete-word array. -/
structure TerminalSweepComputes {α : Type} {n w : ℕ} (S : α → SetupPlan C I o)
    (src : α → def_bits n) (state : (x : α) → (S x).suffixState) (cost : ℕ) where
  success : α → Bool
  word : Fin C.levels → α → def_bits w
  success_eq : ∀ x, success x = (state x).isSome
  word_eq : ∀ x actual, state x = some actual → ∀ t, word t x = terminalPadWord (actual t)
  success_computes : QuadComputes src (fun x (_ : Fin 1) => success x) cost
  word_computes : ∀ t, QuadComputes src (word t) cost

namespace TerminalSweepComputes

variable {α : Type} {n w : ℕ} {S : α → SetupPlan C I o} {src : α → def_bits n}

theorem terminalPadWord_zero {m : ℕ} :
    terminalPadWord (m := w) (fun _ : Fin m => false) = fun _ => false := by
  funext i
  simp only [terminalPadWord, dite_eq_ite]
  split <;> rfl

/-- Read the root flag and initialize all later complete words to zero. -/
def ofRoot {k : ℕ} (hk : 0 < C.levels) (root : (x : α) → Option ((S x).plan.CompleteLevelWord (S x).rootLevel))
    (compute : QuadComputes src (fun x => encodeQuadSimulatorResult ((root x).map (terminalPadWord (m := w)))) k) :
    TerminalSweepComputes (w := w) S src (fun x => (root x).map (S x).orderStartWords) k := by
  classical
  let first : Fin C.levels := ⟨0, hk⟩
  let bits : α → def_bits (1 + w) := fun x => encodeQuadSimulatorResult ((root x).map terminalPadWord)
  let flag x := bits x 0
  let word (t : Fin C.levels) (x : α) : def_bits w :=
    if t = first then bits x ∘ Fin.natAdd 1 else fun _ => false
  refine ⟨flag, word, ?_, ?_, ?_, ?_⟩
  · intro x
    change encodeQuadSimulatorResult ((root x).map (terminalPadWord (m := w))) (Fin.castAdd w (0 : Fin 1)) = _
    rw [SetupPlan.result_ok]
    cases root x <;> rfl
  · intro x actual h t
    cases hr : root x with
    | none => simp [hr] at h
    | some value =>
      have he : (S x).orderStartWords value = actual := by simpa only [hr, Option.map_some, Option.some.injEq] using h
      subst actual
      have hf : first = (S x).rootLevel := rfl
      by_cases ht : t = first
      · subst t
        rw [hf]
        funext j
        simp only [word, hf, ↓reduceIte, bits, hr, Option.map_some,
          SetupPlan.result_word, Option.getD_some, Function.comp_apply,
          SetupPlan.orderStartWords, Function.update_self]
      · have ht' : t ≠ (S x).rootLevel := fun e => ht (e.trans hf.symm)
        simp only [word, ht, ↓reduceIte, SetupPlan.orderStartWords, Function.update_of_ne ht', terminalPadWord_zero]
  · exact (compute.select (fun _ : Fin 1 => 0)).eq_output fun _ => rfl
  · intro t
    by_cases ht : t = first
    · exact (compute.select (Fin.natAdd 1)).eq_output fun x => by simp only [word, ht, ↓reduceIte]; rfl
    · exact (QuadComputes.zero.budget (Nat.zero_le k)).eq_output fun x => by simp [word, ht]

/-- Compose a live suffix circuit with the already computed previous-level word. -/
def step {cap k : ℕ} {state : (x : α) → (S x).suffixState}
    (current : TerminalSweepComputes (w := w) S src state cap)
    (t : Fin C.levels) (tape : ∀ x, OrderSuffixLevelTape (S x).plan t)
    (compute : ∀ old, InstructionList.previousLevel t = some old →
      QuadComputes (fun p : (x : α) × (S x).plan.CompleteLevelWord old =>
          bitsAppend (src p.1) (terminalPadWord (m := w) p.2))
        (fun p => encodeQuadSimulatorResult
          (((S p.1).terminalStepResult t old (tape p.1) p.2).map (terminalPadWord (m := w)))) k) :
    TerminalSweepComputes (w := w) S src (fun x => (S x).orderSuffixStepOnTape (state x) t (tape x))
      (2 * cap + k + 5) := by
  classical
  cases hOld : InstructionList.previousLevel t with
  | none =>
    refine ⟨fun _ => false, current.word, ?_, ?_, QuadComputes.zero.budget (Nat.zero_le _), ?_⟩
    · intro x
      cases state x <;> simp [SetupPlan.orderSuffixStepOnTape, hOld]
    · intro x native h _
      cases hs : state x <;> simp [SetupPlan.orderSuffixStepOnTape, hOld, hs] at h
    · intro i
      exact (current.word_computes i).budget (by omega)
  | some old =>
    let compiled := (compute old hOld).exists_circuit
    let D := Classical.choose compiled
    have hSize := (Classical.choose_spec compiled).1
    have hEval := (Classical.choose_spec compiled).2
    let packed x := bitsAppend (src x) (current.word old x)
    have hPacked : QuadComputes src packed cap := by
      simpa only [packed, Nat.zero_add] using
        (QuadComputes.project (src := src) (fun i : Fin n => i)).append (current.word_computes old)
    let result x := evalCircuit D (packed x)
    have hResult : QuadComputes src result (cap + (k + 1)) :=
      hPacked.via_bounded D hSize fun _ => rfl
    let success x := current.success x && result x 0
    let word (i : Fin C.levels) (x : α) : def_bits w :=
      if i = t then result x ∘ Fin.natAdd 1 else current.word i x
    have result_eq (x : α) (native : (S x).plan.CompleteLevelWords) (hs : state x = some native) :
        result x = encodeQuadSimulatorResult
          (((S x).terminalStepResult t old (tape x) (native old)).map (terminalPadWord (m := w))) := by
      rw [show result x = evalCircuit D (bitsAppend (src x) (terminalPadWord (native old))) by
        simp only [result, packed, current.word_eq x native hs old]]
      exact hEval ⟨x, native old⟩
    refine ⟨success, word, ?_, ?_, ?_, ?_⟩
    · intro x
      cases hs : state x with
      | none => simp [success, current.success_eq, hs, SetupPlan.orderSuffixStepOnTape]
      | some native =>
        rw [show (S x).orderSuffixStepOnTape (some native) t (tape x) =
            ((S x).terminalStepResult t old (tape x) (native old)).map (Function.update native t) by
          simp only [SetupPlan.orderSuffixStepOnTape, hOld, SetupPlan.terminalStepResult]]
        simp only [success, current.success_eq, hs, Option.isSome_some, Bool.true_and, result_eq x native hs]
        change encodeQuadSimulatorResult _ (Fin.castAdd w (0 : Fin 1)) = _
        rw [SetupPlan.result_ok]
        cases (S x).terminalStepResult t old (tape x) (native old) <;> rfl
    · intro x native h i
      cases hs : state x with
      | none => simp [SetupPlan.orderSuffixStepOnTape, hs] at h
      | some before =>
        have hu : ((S x).terminalStepResult t old (tape x) (before old)).map (Function.update before t) =
            some native := by
          simpa only [hs, SetupPlan.orderSuffixStepOnTape, hOld, SetupPlan.terminalStepResult] using h
        cases hval : (S x).terminalStepResult t old (tape x) (before old) with
        | none => simp [hval] at hu
        | some value =>
          have hNative : Function.update before t value = native := by simpa [hval] using hu
          subst native
          by_cases hi : i = t
          · subst i
            funext j
            simp only [word, ↓reduceIte, Function.comp_apply, result_eq x before hs, hval,
              Option.map_some, SetupPlan.result_word, Option.getD_some, Function.update_self]
          · simp only [word, hi, ↓reduceIte, Function.update_of_ne hi, current.word_eq x before hs]
    · have hTag := hResult.select (fun _ : Fin 1 => 0)
      have hFlag := current.success_computes.mux hTag QuadComputes.zero
      refine (hFlag.eq_output (f' := fun x (_ : Fin 1) => success x) ?_).budget (by omega)
      intro x
      funext i
      cases hh : current.success x <;> simp [success, hh]
    · intro i
      by_cases hi : i = t
      · exact ((hResult.select (Fin.natAdd 1)).eq_output (fun x => by simp only [word, hi, ↓reduceIte]; rfl)).budget (by omega)
      · exact ((current.word_computes i).eq_output (fun x => by simp [word, hi])).budget (by omega)

/-- A polynomial in the two local gate bounds because the level count is fixed by the configuration. -/
def terminalSweepGateBound (count start localCost : ℕ) : ℕ :=
  2 ^ count * (start + localCost + 5)

/-- Propagate success and all level words through the dependent native tape sequence. -/
def sweep {cap k : ℕ} {state : (x : α) → (S x).suffixState}
    (current : TerminalSweepComputes (w := w) S src state cap)
    (levels : List (Fin C.levels)) (tape : ∀ x, OrderSuffixTapes (S x).plan levels)
    (compute : ∀ j : Fin levels.length, ∀ old, InstructionList.previousLevel levels[j.val] = some old →
      QuadComputes (fun p : (x : α) × (S x).plan.CompleteLevelWord old =>
          bitsAppend (src p.1) (terminalPadWord (m := w) p.2))
        (fun p => encodeQuadSimulatorResult
          (((S p.1).terminalStepResult levels[j.val] old ((S p.1).orderSuffixTapeAt levels j (tape p.1)) p.2).map
            (terminalPadWord (m := w)))) k) :
    TerminalSweepComputes (w := w) S src (fun x => (S x).orderSuffixOnTapes levels (tape x) (state x))
      (terminalSweepGateBound levels.length cap k) := by
  induction levels generalizing cap state with
  | nil =>
    exact ⟨current.success, current.word, current.success_eq, current.word_eq,
      current.success_computes.budget (by simp only [terminalSweepGateBound, List.length_nil, pow_zero, one_mul]; omega),
      fun t => (current.word_computes t).budget (by simp only [terminalSweepGateBound, List.length_nil, pow_zero, one_mul]; omega)⟩
  | cons t ts ih =>
    have next := current.step t (fun x => (tape x).1) (compute 0)
    have done := ih next (fun x => (tape x).2) (fun j => compute j.succ)
    refine ⟨done.success, done.word, done.success_eq, done.word_eq, ?_, ?_⟩
    all_goals
      have eq : terminalSweepGateBound ts.length (2 * cap + k + 5) k =
          terminalSweepGateBound (List.length (t :: ts)) cap k := by
        simp only [terminalSweepGateBound, List.length_cons, pow_succ]
        ring
    · exact done.success_computes.budget eq.le
    · exact fun i => (done.word_computes i).budget eq.le

end TerminalSweepComputes

end Obfuscation.FE1

end
