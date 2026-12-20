module

public import Obfuscation.Lib.FE1.QuadSimulatorTape
public import Obfuscation.Lib.FE1.SelectiveScalarWord
public import Obfuscation.Lib.TrackC.QuadViewCircuits

/-!
Checks the live-description quadratic-order simulator circuit, its abort bit and
the gate cost for arbitrary circuits supplying the forms, powers and tape.
Outside Lean: Mathlib's `Fintype.card_sum`, `Fintype.card_prod`,
`Fintype.card_fin`, `Fin.addCases` and polynomial arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped Matrix

/-- The option is encoded by a presence bit followed by the view, padded with zeros on abort. -/
def encodeQuadSimulatorResult {w : ℕ} (view : Option (def_bits w)) : def_bits (1 + w) :=
  match view with
  | none => fun _ => false
  | some payload => bitsAppend (fun _ => true) payload

/-- Recover the view if its presence bit is set. -/
def decodeQuadSimulatorResult {w : ℕ} (word : def_bits (1 + w)) : Option (def_bits w) :=
  if word (Fin.castAdd w (0 : Fin 1)) then some (word ∘ Fin.natAdd 1) else none

theorem decode_encodeQuadSimulatorResult {w : ℕ} (view : Option (def_bits w)) :
    decodeQuadSimulatorResult (encodeQuadSimulatorResult view) = view := by
  cases view with
  | none => rfl
  | some payload =>
    have present : bitsAppend (fun _ : Fin 1 => true) payload (Fin.castAdd w (0 : Fin 1)) = true :=
      Fin.append_left (fun _ : Fin 1 => true) payload 0
    have read : bitsAppend (fun _ : Fin 1 => true) payload ∘ Fin.natAdd 1 = payload :=
      funext (Fin.append_right (fun _ : Fin 1 => true) payload)
    simp only [decodeQuadSimulatorResult, encodeQuadSimulatorResult, present, read, ite_true]

/-- Gates for each of the three entries of one secret key column. -/
def quadSimulatorKeyGates (u v unit : ℕ) : ℕ :=
  let tensor := u * v
  let stack := 2 * v + 2 * u
  let row := (stack * (6 * tensor + 4) + 6 * tensor + 7) * unit
  3 * row + 220 * unit

/-- Serialization is wiring. The final multiplexer includes the presence bit. -/
def quadSimulatorGates (F : def_pairing) (κ u v Q unit : ℕ) : ℕ :=
  31 * unit + (1 + ((6 + 8 * u + 6 * v) * (3 * unit) +
    (Q * 3 * quadSimulatorKeyGates u v unit + (3 + 3 * u + 3 * v) * (3 * unit)))) +
    4 * (1 + quadViewLength F κ u v Q)

set_option maxRecDepth 2048 in
theorem quadSimulatorOnTape_computes {α : Type} {n : ℕ} {F : def_pairing} {κ u v Q : ℕ}
    {src : α → def_bits n} (K : QuadProcessor F κ src)
    {forms : (x : α) → Fin Q → QuadForm (K.Scalar x) u v}
    {powers : (x : α) → Fin Q → K.Group .two x}
    {tape : (x : α) → QuadSimulatorSlot u v → K.Scalar x}
    {formCost powerCost drawCost : ℕ}
    (readForm : ∀ q i, K.ScalarComputes (fun x => forms x q i) formCost)
    (readPower : ∀ q, K.GroupComputes .two (fun x => powers x q) powerCost)
    (draw : ∀ i, K.ScalarComputes (fun x => tape x i) drawCost) :
    QuadComputes src (fun x => encodeQuadSimulatorResult (quadSimulatorOnTape (forms x) (powers x) (tape x)))
      (quadSimulatorGates F κ u v Q (quadProcessorUnit F κ + formCost + powerCost + drawCost)) := by
  let base := quadProcessorUnit F κ
  let U := base + formCost + powerCost + drawCost
  have hBase : base ≤ U := by dsimp only [U]; omega
  have hDraw (i : QuadSimulatorSlot u v) : K.ScalarComputes (fun x => tape x i) U :=
    (draw i).budget (by dsimp only [U]; omega)
  have hForm (q : Fin Q) (i : Fin u × Fin v) : K.ScalarComputes (fun x => forms x q i) U :=
    (readForm q i).budget (by dsimp only [U]; omega)
  let J := fun x => quadSimulatorStack (tape x)
  have hJ (i j : Fin 3) : K.ScalarComputes (fun x => J x i j) U := by
    refine Fin.addCases (m := 2) (n := 1) (fun k => ?_) (fun k => ?_) i
    · simpa only [J, quadSimulatorStack, quadSimStack, Fin.append_left] using
        hDraw (QuadSimulatorSlot.A₀ k j)
    · simpa only [J, quadSimulatorStack, quadSimStack, Fin.append_right, Function.comp_def] using
        hDraw (QuadSimulatorSlot.c₀ j)
  have hSing : QuadComputes src (fun x (_ : Fin 1) => decide ((J x).det = 0)) (31 * U) :=
    (K.isZero (K.determinant hJ)).budget (by change 15 * U + 15 * base + base ≤ _; omega)
  have hBracket (s : PairingSide) (i : QuadSimulatorSlot u v) :
      K.GroupComputes s (fun x => bracketElement F s κ (K.desc x) (tape x i)) (3 * U) :=
    (K.bracket s (hDraw i)).budget (by change U + 2 * base ≤ _; omega)
  let prod' := fun x i j => tape x (QuadSimulatorSlot.product i j)
  let y₀ := fun x j => tape x (QuadSimulatorSlot.y₀ j)
  let y₁ := fun x j => tape x (QuadSimulatorSlot.y₁ j)
  let y₂ := fun x j => tape x (QuadSimulatorSlot.y₂ j)
  let pk : (x : α) → QuadPublicKey F κ (K.desc x) u v := fun x =>
    ⟨def_bracket F .one κ (K.desc x) (fun i j => tape x (QuadSimulatorSlot.A₀ i j)),
      def_bracket F .one κ (K.desc x) (prod' x),
      def_bracket F .one κ (K.desc x) (fun i j => tape x (QuadSimulatorSlot.A₁ i j)),
      def_bracket F .two κ (K.desc x) (fun i j => tape x (QuadSimulatorSlot.A₁ i j)),
      def_bracket F .two κ (K.desc x) (fun i j => tape x (QuadSimulatorSlot.A₂ i j))⟩
  let ct : (x : α) → QuadCiphertext F κ (K.desc x) u v := fun x =>
    ⟨fun i => bracketElement F .one κ (K.desc x) (tape x (QuadSimulatorSlot.c₀ i)),
      bracketElement F .one κ (K.desc x) ∘ y₁ x,
      bracketElement F .one κ (K.desc x) ∘ y₀ x,
      bracketElement F .two κ (K.desc x) ∘ y₂ x⟩
  have hpk := K.encodePublicKey (pk := pk)
    (fun i j => hBracket .one (QuadSimulatorSlot.A₀ i j))
    (fun i j => hBracket .one (QuadSimulatorSlot.product i j))
    (fun i j => hBracket .one (QuadSimulatorSlot.A₁ i j))
    (fun i j => hBracket .two (QuadSimulatorSlot.A₁ i j))
    (fun i j => hBracket .two (QuadSimulatorSlot.A₂ i j))
  have hct := K.encodeCiphertext (ct := ct)
    (fun i => hBracket .one (QuadSimulatorSlot.c₀ i))
    (fun i => hBracket .one (QuadSimulatorSlot.y₁ i))
    (fun i => hBracket .one (QuadSimulatorSlot.y₀ i))
    (fun i => hBracket .two (QuadSimulatorSlot.y₂ i))
  let keys := fun x q => quadSimKey (J x) (pk x) (prod' x) (y₀ x) (y₁ x) (y₂ x) (forms x q) (powers x q)
  have hkeys (q : Fin Q) (i : Fin 3) :
      K.GroupComputes .two (fun x => keys x q i) (quadSimulatorKeyGates u v U) := by
    let tensor := u * v
    let stack := 2 * v + 2 * u
    have hStackCard : Fintype.card (QuadStackIndex u v) = stack := by
      simp only [stack, QuadStackIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    let hf := fun x => quadEncodedHF (pk x) (forms x q)
    have hF (j : QuadStackIndex u v) : K.GroupComputes .two (fun x => hf x j) ((6 * tensor + 1) * U) := by
      have hH (r : Fin u × Fin v) :
          K.GroupComputes .two (fun x => quadH (pk x).a₁Two (pk x).a₂ j r) (3 * U) := by
        rcases j with ⟨k, l⟩ | ⟨k, l⟩
        · by_cases h : l = r.2
          · simpa only [quadH, h, ↓reduceIte, pk, def_bracket] using hBracket .two (QuadSimulatorSlot.A₁ k r.1)
          · simpa only [quadH, h, ↓reduceIte] using (K.groupZero .two).budget (by omega : base ≤ 3 * U)
        · by_cases h : k = r.1
          · simpa only [quadH, h, ↓reduceIte, pk, def_bracket] using hBracket .two (QuadSimulatorSlot.A₂ l r.2)
          · simpa only [quadH, h, ↓reduceIte] using (K.groupZero .two).budget (by omega : base ≤ 3 * U)
      refine (K.groupDot (hForm q) hH).budget ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      change tensor * (U + 3 * U + 2 * base) + base ≤ (6 * tensor + 1) * U
      calc
        _ ≤ tensor * (U + 3 * U + 2 * U) + U := by gcongr
        _ = _ := by ring
    let top := fun x => quadMulGroupColumn (prod' x) (hf x)
    let dotCost := (stack * (6 * tensor + 4) + 1) * U
    have hdot {row : (x : α) → QuadStackIndex u v → K.Scalar x}
        (hrow : ∀ j, K.ScalarComputes (fun x => row x j) U) :
        K.GroupComputes .two (fun x => ∑ j, row x j • hf x j) dotCost := by
      refine (K.groupDot hrow hF).budget ?_
      rw [hStackCard]
      change stack * (U + (6 * tensor + 1) * U + 2 * base) + base ≤ _
      calc
        _ ≤ stack * (U + (6 * tensor + 1) * U + 2 * U) + U := by gcongr
        _ = _ := by dsimp only [dotCost]; ring
    let evaluate := fun x => bracketElement F .two κ (K.desc x) (quadValue (y₁ x) (y₂ x) (forms x q))
    have hEval : K.GroupComputes .two evaluate ((6 * tensor + 2) * U) := by
      have hTensor (r : Fin u × Fin v) :
          K.ScalarComputes (fun x => y₁ x r.1 * y₂ x r.2) (3 * U) :=
        (K.scalarMul (hDraw (QuadSimulatorSlot.y₁ r.1)) (hDraw (QuadSimulatorSlot.y₂ r.2))).budget
          (by change U + U + base ≤ _; omega)
      refine (K.bracket .two (K.scalarDot hTensor (hForm q))).budget ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      change tensor * (3 * U + U + 2 * base) + 2 * base ≤ _
      calc
        _ ≤ tensor * (3 * U + U + 2 * U) + 2 * U := by gcongr
        _ = _ := by ring
    let bottom := fun x => (∑ j, y₀ x j • hf x j) - evaluate x + powers x q
    let rowCost := (stack * (6 * tensor + 4) + 6 * tensor + 7) * U
    have hPower : K.GroupComputes .two (fun x => powers x q) U :=
      (readPower q).budget (by dsimp only [U]; omega)
    have hBot : K.GroupComputes .two bottom rowCost := by
      have h := K.groupAdd (K.groupAdd (hdot (fun j => hDraw (QuadSimulatorSlot.y₀ j)))
        (K.groupNeg hEval)) hPower
      apply (h.eq_output (fun x => by simp only [bottom, y₀, sub_eq_add_neg])).budget
      change dotCost + (((6 * tensor + 2) * U) + base) + base + U + base ≤ _
      calc
        _ ≤ dotCost + (((6 * tensor + 2) * U) + U) + U + U + U := by gcongr
        _ = _ := by dsimp only [dotCost, rowCost]; ring
    have hColumn (j : Fin 3) : K.GroupComputes .two
        (fun x => Fin.append (top x) (fun _ : Fin 1 => bottom x) j) rowCost := by
      refine Fin.addCases (m := 2) (n := 1) (fun k => ?_) (fun k => ?_) j
      · simp only [Fin.append_left]
        refine (hdot (fun l => hDraw (QuadSimulatorSlot.product k l))).budget ?_
        dsimp only [rowCost, dotCost]
        exact Nat.mul_le_mul_right _ (by omega)
      · simpa only [Fin.append_right] using hBot
    have hInverse (j : Fin 3) : K.ScalarComputes (fun x => (J x)⁻¹ i j) (71 * U) :=
      (K.matrixInverse hJ i j).budget (by change 34 * U + 37 * base ≤ _; omega)
    refine (K.groupDot hInverse hColumn).budget ?_
    simp only [Fintype.card_fin]
    change 3 * (71 * U + rowCost + 2 * base) + base ≤ 3 * rowCost + 220 * U
    omega
  have hView := K.encodeView (pk := pk) (ct := ct) (keys := keys) hpk hkeys hct
  have hPresent := (QuadComputes.const (src := src) (fun _ : Fin 1 => true)).append hView
  have h := (hSing.mux QuadComputes.zero hPresent).eq_output
    (f' := fun x => encodeQuadSimulatorResult (quadSimulatorOnTape (forms x) (powers x) (tape x)))
    (fun x => by
      simp only [J, quadSimulatorOnTape, decide_eq_true_eq]
      split <;> rfl)
  simpa only [quadSimulatorGates, Nat.add_zero] using h

/-- Uniform circuit construction for the bounded sampler using live fair-word inputs. -/
theorem quadSimulatorBounded_computes {α : Type} {n w : ℕ} {F : def_pairing} {κ u v Q : ℕ}
    {src : α → def_bits n} (K : QuadProcessor F κ src)
    {forms : (x : α) → Fin Q → QuadForm (K.Scalar x) u v}
    {powers : (x : α) → Fin Q → K.Group .two x}
    {raw : α → QuadSimulatorSlot u v → def_bits w} {formCost powerCost rawCost : ℕ}
    (readForm : ∀ q i, K.ScalarComputes (fun x => forms x q i) formCost)
    (readPower : ∀ q, K.GroupComputes .two (fun x => powers x q) powerCost)
    (read : ∀ i, QuadComputes src (fun x => raw x i) rawCost) :
    QuadComputes src (fun x => encodeQuadSimulatorResult (quadSimulatorBounded (forms x) (powers x) (raw x)))
      (quadSimulatorGates F κ u v Q (quadProcessorUnit F κ + formCost + powerCost +
        (rawCost + F.gateBound κ + (F.scalarLength κ + w * (22 * (F.scalarLength κ + 1) + 3))))) :=
  quadSimulatorOnTape_computes K readForm readPower (fun i => K.scalarWord (read i))

end Obfuscation.FE1

end
