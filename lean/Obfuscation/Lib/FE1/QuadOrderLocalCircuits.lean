module

public import Obfuscation.Lib.FE1.QuadSimulatorCircuit
public import Obfuscation.Lib.TrackC.QuadGameViews

/-!
Outside Lean: Mathlib's `Fintype.card_fin`, `Fintype.card_prod`, finite
matrix indexing, and natural arithmetic.
Checks the three local quadratic comparisons using encoded auxiliary residues.
The scalar inputs are wires, so their bounded draws are separately charged.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped Matrix

variable {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}

/-- The three-row challenge has no abort. -/
def quadOrderResponseOnTape (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (row : Fin 3 → P.Scalar κ d)
    (r : QuadResponseTape u v → P.Scalar κ d) : Option (def_bits (quadViewLength P κ u v Q)) :=
  some (quadResponseView out (def_bracket P .one κ d A)
    (bracketElement P .one κ d ∘ row)
    (fun i j => r (.inl (i, j))) (fun i j => r (.inr (.inl (i, j))))
    (fun i j => r (.inr (.inr (.inl (i, j)))))
    (fun i => r (.inr (.inr (.inr (.inl i))))) (fun i => r (.inr (.inr (.inr (.inr i))))))

abbrev quadOrderStackA₀ (r : QuadStackTape u v → P.Scalar κ d) :
    Matrix (Fin 2) (Fin 3) (P.Scalar κ d) := fun i j => r (.inl (i, j))

abbrev quadOrderStackC₀ (r : QuadStackTape u v → P.Scalar κ d) : Fin 3 → P.Scalar κ d :=
  fun j => r (.inr (.inl j))

abbrev quadOrderStackProduct (r : QuadStackTape u v → P.Scalar κ d) :
    Matrix (Fin 2) (QuadStackIndex u v) (P.Scalar κ d) := fun i j => r (.inr (.inr (.inl (i, j))))

abbrev quadOrderStackY₀ (r : QuadStackTape u v → P.Scalar κ d) : QuadStackIndex u v → P.Scalar κ d :=
  fun j => r (.inr (.inr (.inr j)))

/-- The row games share the same conditional singular-stack abort. -/
def quadOrderRowsOnTape (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (r : QuadStackTape u v → P.Scalar κ d)
    (A₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d)) (A₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (y₁ : Fin u → P.Scalar κ d) (y₂ : Fin v → P.Scalar κ d) :
    Option (def_bits (quadViewLength P κ u v Q)) :=
  if (quadSimStack (quadOrderStackA₀ r) (quadOrderStackC₀ r)).det = 0 then none
  else some (quadViewWithStack out (quadOrderStackA₀ r) (quadOrderStackC₀ r) (quadOrderStackProduct r) (quadOrderStackY₀ r) A₁ A₂ y₁ y₂)

/-- Use the bilateral challenge for the first row and sample the second row locally. -/
def quadOrderFirstOnTape (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin u) (P.Scalar κ d)) (row : Fin u → P.Scalar κ d)
    (r : QuadFirstTape u v → P.Scalar κ d) : Option (def_bits (quadViewLength P κ u v Q)) :=
  let A₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d) := fun i j => r (.inr (.inl (i, j)))
  let r₂ : Fin 2 → P.Scalar κ d := fun i => r (.inr (.inr i))
  quadOrderRowsOnTape out (r ∘ Sum.inl) A A₂ (row + out.z₁) (r₂ ᵥ* A₂ + out.z₂)

/-- Use the second-source challenge for the second row and sample a uniform first row. -/
def quadOrderSecondOnTape (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin v) (P.Scalar κ d)) (row : Fin v → P.Scalar κ d)
    (r : QuadSecondTape u v → P.Scalar κ d) : Option (def_bits (quadViewLength P κ u v Q)) :=
  let A₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d) := fun i j => r (.inr (.inl (i, j)))
  let noise : Fin u → P.Scalar κ d := fun i => r (.inr (.inr i))
  quadOrderRowsOnTape out (r ∘ Sum.inl) A₁ A (noise + out.z₁) (row + out.z₂)

variable {α : Type} {n : ℕ} {src : α → def_bits n}

private def stackWiresOnTape (K : QuadProcessor P κ src)
    (r : (x : α) → QuadStackTape u v → K.Scalar x)
    (reads : ∀ i, K.ScalarComputes (fun x => r x i) 0) : QuadStackWires K u v where
  a₀ x := quadOrderStackA₀ (r x)
  c₀ x := quadOrderStackC₀ (r x)
  prod' x := quadOrderStackProduct (r x)
  y₀ x := quadOrderStackY₀ (r x)
  drawA₀ i j := (reads (.inl (i, j))).budget (Nat.zero_le _)
  drawC₀ j := (reads (.inr (.inl j))).budget (Nat.zero_le _)
  drawProd i j := (reads (.inr (.inr (.inl (i, j))))).budget (Nat.zero_le _)
  drawY₀ j := (reads (.inr (.inr (.inr j)))).budget (Nat.zero_le _)

def quadOrderLocalGates (P : def_pairing) (κ u v Q : ℕ) : ℕ :=
  31 * quadProcessorUnit P κ + 5 + quadViewGateBound P κ u v Q

set_option maxRecDepth 2048 in
theorem quadOrderResponseOnTape_computes (K : QuadProcessor P κ src) (aux : QuadPrivateWires K u v Q a)
    {A : (x : α) → Matrix (Fin 2) (Fin 3) (K.Scalar x)} {row : (x : α) → Fin 3 → K.Scalar x}
    {r : (x : α) → QuadResponseTape u v → K.Scalar x}
    (readA : ∀ i j, K.GroupComputes .one (fun x => bracketElement P .one κ (K.desc x) (A x i j)) 0)
    (readRow : ∀ i, K.GroupComputes .one (fun x => bracketElement P .one κ (K.desc x) (row x i)) 0)
    (draws : ∀ i, K.ScalarComputes (fun x => r x i) 0) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    QuadComputes src (fun x => encodeQuadSimulatorResult (quadOrderResponseOnTape (aux.out x) (A x) (row x) (r x)))
      (quadOrderLocalGates P κ u v Q) := by
  let W : QuadResponseWires K u v := {
    a₀ x := def_bracket P .one κ (K.desc x) (A x)
    c₀ x := bracketElement P .one κ (K.desc x) ∘ row x
    a₁ x i j := r x (.inl (i, j))
    a₂ x i j := r x (.inr (.inl (i, j)))
    w₀ x i j := r x (.inr (.inr (.inl (i, j))))
    r₁ x i := r x (.inr (.inr (.inr (.inl i))))
    r₂ x i := r x (.inr (.inr (.inr (.inr i))))
    readA₀ := readA
    readC₀ := readRow
    drawA₁ i j := (draws (.inl (i, j))).budget (Nat.zero_le _)
    drawA₂ i j := (draws (.inr (.inl (i, j)))).budget (Nat.zero_le _)
    drawW₀ i j := (draws (.inr (.inr (.inl (i, j))))).budget (Nat.zero_le _)
    drawR₁ i := (draws (.inr (.inr (.inr (.inl i))))).budget (Nat.zero_le _)
    drawR₂ i := (draws (.inr (.inr (.inr (.inr i))))).budget (Nat.zero_le _) }
  have hs := (QuadComputes.const (src := src) (fun _ : Fin 1 => true)).append
    (quadResponseView_computes K aux W hu hv)
  exact hs.budget (by unfold quadOrderLocalGates; omega)

private theorem stackPresence_computes (K : QuadProcessor P κ src) (W : QuadStackWires K u v) :
    QuadComputes src (fun x (_ : Fin 1) => decide ((quadSimStack (W.a₀ x) (W.c₀ x)).det ≠ 0))
      (31 * quadProcessorUnit P κ + 5) := by
  let U := quadProcessorUnit P κ
  let J := fun x => quadSimStack (W.a₀ x) (W.c₀ x)
  have hJ (i j : Fin 3) : K.ScalarComputes (fun x => J x i j) U := by
    refine Fin.addCases (m := 2) (n := 1) (fun k => ?_) (fun k => ?_) i
    · simpa only [J, quadSimStack, Fin.append_left] using W.drawA₀ k j
    · simpa only [J, quadSimStack, Fin.append_right] using W.drawC₀ j
  have hZero : QuadComputes src (fun x (_ : Fin 1) => decide ((J x).det = 0)) (31 * U) :=
    (K.isZero (K.determinant hJ)).budget (by change 15 * U + 15 * U + U ≤ _; omega)
  have h := hZero.mux QuadComputes.zero (QuadComputes.const (fun _ : Fin 1 => true))
  refine (h.eq_output ?_).budget ?_
  · intro x
    change (if decide ((J x).det = 0) then (fun _ : Fin 1 => false) else fun _ => true) =
      (fun _ => decide ((J x).det ≠ 0))
    by_cases hz : (J x).det = 0 <;> simp [hz]
  · change 31 * U + 0 + 1 + 4 * 1 ≤ 31 * U + 5
    omega

private theorem rowTapeEncode_eq (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (r : QuadStackTape u v → P.Scalar κ d)
    (A₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d)) (A₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (y₁ : Fin u → P.Scalar κ d) (y₂ : Fin v → P.Scalar κ d)
    (tensor : Fin Q → P.Carrier .two κ d)
    (ht : ∀ q, tensor q = bracketElement P .two κ d (quadValue y₁ y₂ (out.forms q))) :
    bitsAppend (fun _ : Fin 1 => decide ((quadSimStack (quadOrderStackA₀ r) (quadOrderStackC₀ r)).det ≠ 0))
      (quadHybridGroupView out (quadOrderStackA₀ r) (quadOrderStackC₀ r) (quadOrderStackProduct r) (quadOrderStackY₀ r)
        (def_bracket P .one κ d A₁) (def_bracket P .two κ d A₁) (def_bracket P .two κ d A₂)
        (bracketElement P .one κ d ∘ y₁) (bracketElement P .two κ d ∘ y₂) tensor) =
      encodeQuadSimulatorResult (quadOrderRowsOnTape out r A₁ A₂ y₁ y₂) := by
  unfold quadOrderRowsOnTape quadHybridGroupView
  dsimp only
  split <;> rename_i hs
  · simp only [hs, ne_eq, not_true_eq_false, decide_false, encodeQuadSimulatorResult]
    funext i
    refine Fin.addCases (m := 1) (n := quadViewLength P κ u v Q) ?_ ?_ i
    · intro j
      exact Fin.append_left (fun _ => false) (quadDummyView P κ u v Q) j
    · intro j
      exact Fin.append_right (fun _ => false) (quadDummyView P κ u v Q) j
  · simp only [hs, ne_eq, not_false_eq_true, decide_true, encodeQuadSimulatorResult,
      quadViewWithStack, quadKeyWithTensor, quadSimKey, ht]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem quadOrderFirstOnTape_computes (K : QuadProcessor P κ src) (aux : QuadPrivateWires K u v Q a)
    {A : (x : α) → Matrix (Fin 2) (Fin u) (K.Scalar x)} {row : (x : α) → Fin u → K.Scalar x}
    {r : (x : α) → QuadFirstTape u v → K.Scalar x}
    (readA : ∀ (s : SourceSide) i j,
      K.GroupComputes s.groupSide (fun x => bracketElement P s.groupSide κ (K.desc x) (A x i j)) 0)
    (readRow : ∀ (s : SourceSide) i,
      K.GroupComputes s.groupSide (fun x => bracketElement P s.groupSide κ (K.desc x) (row x i)) 0)
    (draws : ∀ i, K.ScalarComputes (fun x => r x i) 0) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    QuadComputes src (fun x => encodeQuadSimulatorResult (quadOrderFirstOnTape (aux.out x) (A x) (row x) (r x)))
      (quadOrderLocalGates P κ u v Q) := by
  let U := quadProcessorUnit P κ
  let W := stackWiresOnTape K (fun x => r x ∘ Sum.inl) (fun i => draws (.inl i))
  let A₂ : (x : α) → Matrix (Fin 2) (Fin v) (K.Scalar x) := fun x i j => r x (.inr (.inl (i, j)))
  let r₂ : (x : α) → Fin 2 → K.Scalar x := fun x i => r x (.inr (.inr i))
  let y₂ := fun x => r₂ x ᵥ* A₂ x + (aux.out x).z₂
  let y₁g := fun (s : SourceSide) x i => bracketElement P s.groupSide κ (K.desc x) (row x i) +
    bracketElement P s.groupSide κ (K.desc x) ((aux.out x).z₁ i)
  have ha₁ (s : SourceSide) (i : Fin 2) (j : Fin u) :
      K.GroupComputes s.groupSide
        (fun x => bracketElement P s.groupSide κ (K.desc x) (A x i j)) (3 * U) :=
    (readA s i j).budget (Nat.zero_le _)
  have ha₂ (i : Fin 2) (j : Fin v) : K.ScalarComputes (fun x => A₂ x i j) U :=
    (draws (.inr (.inl (i,j)))).budget (Nat.zero_le _)
  have hr₂ (i : Fin 2) : K.ScalarComputes (fun x => r₂ x i) U :=
    (draws (.inr (.inr i))).budget (Nat.zero_le _)
  have hy₂ (j : Fin v) : K.ScalarComputes (fun x => y₂ x j) (9 * U) :=
    K.scalarEncryptionRow ha₂ hr₂ aux.z₂ j
  have hy₁g (s : SourceSide) (j : Fin u) :
      K.GroupComputes s.groupSide (fun x => y₁g s x j) (3 * U) :=
    (K.groupAdd (readRow s j) (K.bracket s.groupSide (aux.z₁ j))).budget (by omega)
  have ha₂g (i : Fin 2) (j : Fin v) : K.GroupComputes .two
      (fun x => bracketElement P .two κ (K.desc x) (A₂ x i j)) (3 * U) :=
    (K.bracket .two (ha₂ i j)).budget (by omega)
  have hy₂g (j : Fin v) : K.GroupComputes .two
      (fun x => bracketElement P .two κ (K.desc x) (y₂ x j)) (11 * U) :=
    (K.bracket .two (hy₂ j)).budget (by omega)
  let tensor (x : α) (j : Fin Q) := quadValueWithFirstBrackets (y₁g .two x) (y₂ x) ((aux.out x).forms j)
  have hT (j : Fin Q) : K.GroupComputes .two (fun x => tensor x j) ((16 * (u * v) + 1) * U) := by
    refine (K.groupDot (fun i : Fin u × Fin v => K.scalarMul (hy₂ i.2) (aux.form j i))
      (fun i => hy₁g .two i.1)).budget ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    dsimp only [U]
    ring_nf
    omega
  have hm := quadHybridGroupView_computes K aux W hu hv (ha₁ .one) (ha₁ .two) ha₂g
    (fun j => (hy₁g .one j).budget (by omega)) hy₂g hT
  apply ((stackPresence_computes K W).append hm).eq_output
  intro x
  have hShift (side : SourceSide) :
      y₁g side x = bracketElement P side.groupSide κ (K.desc x) ∘ (row x + (aux.out x).z₁) := by
    funext i
    simp only [y₁g, Function.comp_apply, Pi.add_apply, bracketElement, add_smul]
  change bitsAppend (fun _ : Fin 1 => decide ((quadSimStack (W.a₀ x) (W.c₀ x)).det ≠ 0))
    (quadHybridGroupView (aux.out x) (W.a₀ x) (W.c₀ x) (W.prod' x) (W.y₀ x)
      (def_bracket P .one κ (K.desc x) (A x)) (def_bracket P .two κ (K.desc x) (A x))
      (def_bracket P .two κ (K.desc x) (A₂ x)) (y₁g .one x)
      (bracketElement P .two κ (K.desc x) ∘ y₂ x) (tensor x)) = _
  rw [hShift .one]
  exact rowTapeEncode_eq (aux.out x) (r x ∘ Sum.inl) (A x) (A₂ x) (row x + (aux.out x).z₁) (y₂ x) _
    (fun j => by
      dsimp only [tensor]
      rw [hShift .two]
      exact quadValueWithFirstBrackets_correct _ _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem quadOrderSecondOnTape_computes (K : QuadProcessor P κ src) (aux : QuadPrivateWires K u v Q a)
    {A : (x : α) → Matrix (Fin 2) (Fin v) (K.Scalar x)} {row : (x : α) → Fin v → K.Scalar x}
    {r : (x : α) → QuadSecondTape u v → K.Scalar x}
    (readA : ∀ i j, K.GroupComputes .two (fun x => bracketElement P .two κ (K.desc x) (A x i j)) 0)
    (readRow : ∀ i, K.GroupComputes .two (fun x => bracketElement P .two κ (K.desc x) (row x i)) 0)
    (draws : ∀ i, K.ScalarComputes (fun x => r x i) 0) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    QuadComputes src (fun x => encodeQuadSimulatorResult (quadOrderSecondOnTape (aux.out x) (A x) (row x) (r x)))
      (quadOrderLocalGates P κ u v Q) := by
  let U := quadProcessorUnit P κ
  let W := stackWiresOnTape K (fun x => r x ∘ Sum.inl) (fun i => draws (.inl i))
  let A₁ : (x : α) → Matrix (Fin 2) (Fin u) (K.Scalar x) := fun x i j => r x (.inr (.inl (i, j)))
  let y₁ : (x : α) → Fin u → K.Scalar x := fun x i => r x (.inr (.inr i)) + (aux.out x).z₁ i
  let y₂g (x : α) (j : Fin v) := bracketElement P .two κ (K.desc x) (row x j) +
    bracketElement P .two κ (K.desc x) ((aux.out x).z₂ j)
  have ha₁ (s : PairingSide) (i : Fin 2) (j : Fin u) :
      K.GroupComputes s (fun x => bracketElement P s κ (K.desc x) (A₁ x i j)) (3 * U) :=
    (K.bracket s (draws (.inr (.inl (i, j))))).budget (by omega)
  have ha₂ (i : Fin 2) (j : Fin v) : K.GroupComputes .two
      (fun x => bracketElement P .two κ (K.desc x) (A x i j)) (3 * U) :=
    (readA i j).budget (Nat.zero_le _)
  have hy₁ (j : Fin u) : K.ScalarComputes (fun x => y₁ x j) (2 * U) :=
    (K.scalarAdd (draws (.inr (.inr j))) (aux.z₁ j)).budget (by omega)
  have hy₁g (j : Fin u) : K.GroupComputes .one
      (fun x => bracketElement P .one κ (K.desc x) (y₁ x j)) (11 * U) :=
    (K.bracket .one (hy₁ j)).budget (by omega)
  have hy₂g (j : Fin v) : K.GroupComputes .two (fun x => y₂g x j) (3 * U) :=
    (K.groupAdd (readRow j) (K.bracket .two (aux.z₂ j))).budget (by omega)
  let tensor (x : α) (j : Fin Q) := quadValueWithSecondBrackets (y₁ x) (y₂g x) ((aux.out x).forms j)
  have hT (j : Fin Q) : K.GroupComputes .two (fun x => tensor x j) ((16 * (u * v) + 1) * U) := by
    refine (K.groupDot (fun i : Fin u × Fin v => K.scalarMul (hy₁ i.1) (aux.form j i))
      (fun i => hy₂g i.2)).budget ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    dsimp only [U]
    ring_nf
    omega
  have hm := quadHybridGroupView_computes K aux W hu hv (ha₁ .one) (ha₁ .two) ha₂ hy₁g
    (fun j => (hy₂g j).budget (by omega)) hT
  apply ((stackPresence_computes K W).append hm).eq_output
  intro x
  have hShift : y₂g x = bracketElement P .two κ (K.desc x) ∘ (row x + (aux.out x).z₂) := by
    funext i
    simp only [y₂g, Function.comp_apply, Pi.add_apply, bracketElement, add_smul]
  change bitsAppend (fun _ : Fin 1 => decide ((quadSimStack (W.a₀ x) (W.c₀ x)).det ≠ 0))
    (quadHybridGroupView (aux.out x) (W.a₀ x) (W.c₀ x) (W.prod' x) (W.y₀ x)
      (def_bracket P .one κ (K.desc x) (A₁ x)) (def_bracket P .two κ (K.desc x) (A₁ x))
      (def_bracket P .two κ (K.desc x) (A x)) (bracketElement P .one κ (K.desc x) ∘ y₁ x)
      (y₂g x) (tensor x)) = _
  rw [hShift]
  exact rowTapeEncode_eq (aux.out x) (r x ∘ Sum.inl) (A₁ x) (A x) (y₁ x) (row x + (aux.out x).z₂) _
    (fun j => by
      dsimp only [tensor]
      rw [hShift]
      exact quadValueWithSecondBrackets_correct _ _ _)

end Obfuscation.FE1

end
