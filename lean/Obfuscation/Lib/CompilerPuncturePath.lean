module

public import Obfuscation.Defs.Compiler.Circuits

@[expose] public section

namespace Obfuscation.Compiler

/-- The private seed at the current depth and the sibling words recorded so far. -/
abbrev PunctureState (k i : ℕ) := def_bits k × (Fin i → def_bits k)

/-- Read the child on the path and record the other child at this depth. -/
def punctureRoute {k i : ℕ} (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) (both : def_bits (2 * k)) : PunctureState k i :=
  (child both (hole j), Function.update siblings j (child both (!(hole j))))

def foldPathSteps {α : Type} {i : ℕ} (advance : α → Fin i → α) :
    ℕ → ℕ → α → α
  | 0, _, state => state
  | count + 1, start, state =>
      if h : start < i then foldPathSteps advance count (start + 1) (advance state ⟨start, h⟩)
      else state

private theorem foldPathSteps_eq_foldl {α : Type} {i : ℕ} (advance : α → Fin i → α)
    (count start : ℕ) (state : α) (h : start + count ≤ i) :
    foldPathSteps advance count start state =
      Fin.foldl count (fun acc j => advance acc ⟨start + j.val, by omega⟩) state := by
  induction count generalizing start state with
  | zero => rfl
  | succ count ih =>
    have hs : start < i := by omega
    rw [foldPathSteps, dite_eq_left hs, Fin.foldl_succ, ih _ _ (by omega)]
    congr 1
    funext acc j
    apply congrArg (advance acc)
    exact Fin.ext (by simp; omega)

/-- The path steps at depths from `start` through `i-1`. -/
def foldPathSuffix {α : Type} {i : ℕ} (advance : α → Fin i → α)
    (start : ℕ) (state : α) : α :=
  foldPathSteps advance (i - start) start state

theorem foldPathSuffix_of_le {α : Type} {i start : ℕ} (advance : α → Fin i → α)
    (state : α) (h : i ≤ start) : foldPathSuffix advance start state = state := by
  rw [foldPathSuffix, Nat.sub_eq_zero_of_le h]
  rfl

@[simp] theorem foldPathSuffix_zero {α : Type} {i : ℕ} (advance : α → Fin i → α)
    (state : α) : foldPathSuffix advance 0 state = Fin.foldl i advance state := by
  rw [foldPathSuffix, Nat.sub_zero, foldPathSteps_eq_foldl _ _ _ _ (by omega)]
  congr
  funext acc j
  congr
  simp

theorem foldPathSuffix_step {α : Type} {i start : ℕ} (advance : α → Fin i → α)
    (state : α) (h : start < i) :
    foldPathSuffix advance start state =
      foldPathSuffix advance (start + 1) (advance state ⟨start, h⟩) := by
  unfold foldPathSuffix
  rw [show i - start = (i - (start + 1)) + 1 by omega, foldPathSteps, dite_eq_left h]

/-- A suffix fold only reads the steps at or after its start. -/
theorem foldPathSuffix_congr {α β : Type} {i : ℕ} {R : α → β → Prop}
    (advance₁ : α → Fin i → α) (advance₂ : β → Fin i → β)
    (start : ℕ) {s₁ : α} {s₂ : β} (h : R s₁ s₂)
    (step : ∀ j : Fin i, start ≤ j.val → ∀ x y, R x y → R (advance₁ x j) (advance₂ y j)) :
    R (foldPathSuffix advance₁ start s₁) (foldPathSuffix advance₂ start s₂) := by
  unfold foldPathSuffix
  generalize i - start = count
  induction count generalizing start s₁ s₂ with
  | zero => exact h
  | succ count ih =>
    by_cases hs : start < i
    · simp only [foldPathSteps, hs, ↓reduceDIte]
      exact ih _ (step ⟨start, hs⟩ le_rfl _ _ h) (fun j hj => step j (by omega))
    · simpa only [foldPathSteps, hs, ↓reduceDIte] using h

/-- The remaining ordinary path starting from the supplied seed and sibling array. -/
def puncturePath {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (start : ℕ)
    (state : PunctureState k i) : PunctureState k i :=
  foldPathSuffix (fun s j =>
    punctureRoute hole j s.2 (evalCircuit (Generator.fixedStep G (wirings j.castSucc)) s.1)) start state

theorem puncturePath_done {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (state : PunctureState k i) :
    puncturePath G hole wirings i state = state :=
  foldPathSuffix_of_le _ _ le_rfl

theorem puncturePath_step {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (j : Fin i) (state : PunctureState k i) :
    puncturePath G hole wirings j.val state =
      puncturePath G hole wirings (j.val + 1)
        (punctureRoute hole j state.2 (evalCircuit (Generator.fixedStep G (wirings j.castSucc)) state.1)) :=
  foldPathSuffix_step _ _ j.isLt

/-- Once a depth is past, its wiring is unused. -/
theorem puncturePath_congr_wirings {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (w₁ w₂ : Fin (i + 1) → def_bits G.wiringWidth) (start : ℕ)
    (state : PunctureState k i)
    (h : ∀ j : Fin i, start ≤ j.val → w₁ j.castSucc = w₂ j.castSucc) :
    puncturePath G hole w₁ start state = puncturePath G hole w₂ start state := by
  apply foldPathSuffix_congr (R := Eq) _ _ _ rfl
  intro j hj x y hxy
  subst y
  rw [h j hj]

/-- A real path overwrites the entire initial sibling array. -/
theorem puncturePath_zero_siblings {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (seed : def_bits k)
    (sib₁ sib₂ : Fin i → def_bits k) :
    puncturePath G hole wirings 0 (seed, sib₁) = puncturePath G hole wirings 0 (seed, sib₂) := by
  suffices aux : ∀ start steps, i - start = steps → ∀ s₁ s₂ : PunctureState k i,
      s₁.1 = s₂.1 → (∀ j : Fin i, j.val < start → s₁.2 j = s₂.2 j) →
      puncturePath G hole wirings start s₁ = puncturePath G hole wirings start s₂ from
    aux 0 i (Nat.sub_zero _) _ _ rfl (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  intro start steps hs s₁ s₂ hseed hprefix
  induction steps generalizing start s₁ s₂ with
  | zero =>
    have hs' : i ≤ start := by omega
    rw [puncturePath, foldPathSuffix_of_le _ _ hs', puncturePath, foldPathSuffix_of_le _ _ hs']
    exact Prod.ext hseed (funext fun j => hprefix j (j.isLt.trans_le hs'))
  | succ steps ih =>
    let j : Fin i := ⟨start, by omega⟩
    change puncturePath G hole wirings j.val s₁ = puncturePath G hole wirings j.val s₂
    rw [puncturePath_step, puncturePath_step]
    apply ih (j.val + 1) (by dsimp [j]; omega)
    · simp only [punctureRoute, hseed]
    · intro j' hj'
      simp only [punctureRoute]
      by_cases eq : j' = j
      · subst j'
        simp [hseed]
      · rw [Function.update_of_ne eq, Function.update_of_ne eq]
        have neVal : j'.val ≠ j.val := fun hv => eq (Fin.ext hv)
        exact hprefix j' (by dsimp [j] at hj' neVal; omega)

/-- The suffix fold's seed does not depend on its saved siblings. -/
theorem puncturePath_zero_seed {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (state : PunctureState k i) :
    (puncturePath G hole wirings 0 state).1 =
      Fin.foldl i (fun seed j =>
        child (evalCircuit (Generator.fixedStep G (wirings j.castSucc)) seed) (hole j)) state.1 := by
  rw [← foldPathSuffix_zero]
  exact foldPathSuffix_congr (R := fun (pair : PunctureState k i) seed => pair.1 = seed) _ _ _ rfl
    (fun j _ x y h => congrArg (fun seed =>
      child (evalCircuit (Generator.fixedStep G (wirings j.castSucc)) seed) (hole j)) h)

/-- The key formed from a real path is the frozen puncturing operation. -/
theorem puncturePath_zero_key {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (root : def_bits k)
    (siblings : Fin i → def_bits k) :
    (⟨true, hole, fun _ => false, (puncturePath G hole wirings 0 (root, siblings)).2, wirings⟩ :
      TapeKey k G.wiringWidth i) = (TapeKey.regular root wirings).puncture G hole rfl := by
  rw [puncturePath_zero_siblings G hole wirings root siblings (fun _ _ => false)]
  simp only [puncturePath, foldPathSuffix_zero]
  rfl

end Obfuscation.Compiler

end
