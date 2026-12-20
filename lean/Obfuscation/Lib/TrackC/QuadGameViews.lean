module

public import Obfuscation.Lib.TrackC.QuadChallengeInputs
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Obfuscation

open scoped Matrix

abbrev QuadResponseTape (u v : ℕ) :=
  (Fin 2 × Fin u) ⊕ ((Fin 2 × Fin v) ⊕ ((Fin 3 × QuadStackIndex u v) ⊕ (Fin 2 ⊕ Fin 2)))

abbrev QuadStackTape (u v : ℕ) :=
  (Fin 2 × Fin 3) ⊕ (Fin 3 ⊕ ((Fin 2 × QuadStackIndex u v) ⊕ QuadStackIndex u v))

abbrev QuadFirstTape (u v : ℕ) := QuadStackTape u v ⊕ ((Fin 2 × Fin v) ⊕ Fin 2)
abbrev QuadSecondTape (u v : ℕ) := QuadStackTape u v ⊕ ((Fin 2 × Fin u) ⊕ Fin u)

/-- The first comparison replaces the encrypted row of the square stack. -/
def quadResponseOutput {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (row : Fin 3 → P.Scalar κ d)
    (r : QuadResponseTape u v → P.Scalar κ d) : def_bits (quadInstanceLength P κ u v Q a) :=
  quadPrefixView out (quadResponseView out (def_bracket P .one κ d A)
    (bracketElement P .one κ d ∘ row)
    (fun i j => r (.inl (i, j))) (fun i j => r (.inr (.inl (i, j))))
    (fun i j => r (.inr (.inr (.inl (i, j)))))
    (fun i => r (.inr (.inr (.inr (.inl i))))) (fun i => r (.inr (.inr (.inr (.inr i))))))

set_option maxHeartbeats 1400000 in
theorem quadResponseOutput_computes {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω)
    (r : QuadResponseTape u v → Fin (2 ^ (2 * P.scalarLength κ))) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    QuadComputes (quadChallengeInput aux ω (encodeMDDHChallenge P κ .one 2 3 1))
      (fun X => quadResponseOutput (aux.output X.val.desc ω) X.val.matrix.transpose
        (fun j => X.val.response j 0)
        (fun i => quadScalarFromCoin (P.order κ X.val.desc) (r i)))
      (quadViewGateBound P κ u v Q) := by
  let encode := encodeMDDHChallenge P κ .one 2 3 1
  let hdesc := quadMddh_description P κ 3 .one
  let K := quadChallengeProcessor aux ω encode _ hdesc
  let F := QuadProcessor.quadPrivateChallengeWires aux ω encode _ hdesc
  let W : QuadResponseWires K u v :=
    { a₀ := fun X => def_bracket P .one κ X.val.desc X.val.matrix.transpose
      c₀ := fun X j => bracketElement P .one κ X.val.desc (X.val.response j 0)
      a₁ := fun X i j => quadScalarFromCoin (P.order κ X.val.desc) (r (.inl (i, j)))
      a₂ := fun X i j => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inl (i, j))))
      w₀ := fun X i j => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inr (.inl (i, j)))))
      r₁ := fun X i => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inr (.inr (.inl i)))))
      r₂ := fun X i => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inr (.inr (.inr i)))))
      readA₀ := quadReadMddhMatrix aux ω .one
      readC₀ := quadReadMddhResponse aux ω .one
      drawA₁ := fun i j => K.scalarCoin (r (.inl (i, j)))
      drawA₂ := fun i j => K.scalarCoin (r (.inr (.inl (i, j))))
      drawW₀ := fun i j => K.scalarCoin (r (.inr (.inr (.inl (i, j)))))
      drawR₁ := fun i => K.scalarCoin (r (.inr (.inr (.inr (.inl i)))))
      drawR₂ := fun i => K.scalarCoin (r (.inr (.inr (.inr (.inr i))))) }
  exact QuadProcessor.prefixOfChallenge aux ω encode _ hdesc (quadResponseView_computes K F W hu hv)

private def quadStackWiresFromTape {P : def_pairing} {κ u v n : ℕ} {α : Type}
    {src : α → def_bits n} (K : QuadProcessor P κ src)
    (r : QuadStackTape u v → Fin (2 ^ (2 * P.scalarLength κ))) : QuadStackWires K u v where
  a₀ x i j := quadScalarFromCoin (P.order κ (K.desc x)) (r (.inl (i, j)))
  c₀ x j := quadScalarFromCoin (P.order κ (K.desc x)) (r (.inr (.inl j)))
  prod' x i j := quadScalarFromCoin (P.order κ (K.desc x)) (r (.inr (.inr (.inl (i, j)))))
  y₀ x j := quadScalarFromCoin (P.order κ (K.desc x)) (r (.inr (.inr (.inr j))))
  drawA₀ i j := K.scalarCoin (r (.inl (i, j)))
  drawC₀ j := K.scalarCoin (r (.inr (.inl j)))
  drawProd i j := K.scalarCoin (r (.inr (.inr (.inl (i, j)))))
  drawY₀ j := K.scalarCoin (r (.inr (.inr (.inr j))))

/-- The four stack arrays designated by their disjoint coordinates in the tape. -/
def quadTapeStackView {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a) (r : QuadStackTape u v → P.Scalar κ d)
    (a₁One : Matrix (Fin 2) (Fin u) (P.Carrier .one κ d))
    (a₁Two : Matrix (Fin 2) (Fin u) (P.Carrier .two κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Carrier .two κ d))
    (y₁ : Fin u → P.Carrier .one κ d) (y₂ : Fin v → P.Carrier .two κ d)
    (tensor : Fin Q → P.Carrier .two κ d) :
    def_bits (quadInstanceLength P κ u v Q a) :=
  quadPrefixView out (quadHybridGroupView out
    (fun i j => r (.inl (i, j))) (fun j => r (.inr (.inl j)))
    (fun i j => r (.inr (.inr (.inl (i, j))))) (fun j => r (.inr (.inr (.inr j))))
    a₁One a₁Two a₂ y₁ y₂ tensor)

/-- In the bilateral comparison the left ciphertext row is given in both sources. -/
def quadFirstOutput {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin u) (P.Scalar κ d)) (row : Fin u → P.Scalar κ d)
    (r : QuadFirstTape u v → P.Scalar κ d) : def_bits (quadInstanceLength P κ u v Q a) :=
  let a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d) := fun i j => r (.inr (.inl (i, j)))
  let r₂ : Fin 2 → P.Scalar κ d := fun i => r (.inr (.inr i))
  let y₂ := r₂ ᵥ* a₂ + out.z₂
  let y₁g (s : PairingSide) (i : Fin u) :=
    bracketElement P s κ d (row i) + bracketElement P s κ d (out.z₁ i)
  quadTapeStackView out (r ∘ Sum.inl) (def_bracket P .one κ d A)
    (def_bracket P .two κ d A) (def_bracket P .two κ d a₂)
    (y₁g .one) (bracketElement P .two κ d ∘ y₂)
    (fun q => quadValueWithFirstBrackets (y₁g .two) y₂ (out.forms q))

/-- In the last comparison the left ciphertext row is already statistically independent. -/
def quadSecondOutput {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin v) (P.Scalar κ d)) (row : Fin v → P.Scalar κ d)
    (r : QuadSecondTape u v → P.Scalar κ d) : def_bits (quadInstanceLength P κ u v Q a) :=
  let a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d) := fun i j => r (.inr (.inl (i, j)))
  let y₁ : Fin u → P.Scalar κ d := fun i => r (.inr (.inr i)) + out.z₁ i
  let y₂g (j : Fin v) := bracketElement P .two κ d (row j) + bracketElement P .two κ d (out.z₂ j)
  quadTapeStackView out (r ∘ Sum.inl) (def_bracket P .one κ d a₁)
    (def_bracket P .two κ d a₁) (def_bracket P .two κ d A)
    (bracketElement P .one κ d ∘ y₁) y₂g
    (fun q => quadValueWithSecondBrackets y₁ y₂g (out.forms q))

private theorem quadTapeStackView_eq {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a) (r : QuadStackTape u v → P.Scalar κ d)
    (a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (y₁ : Fin u → P.Scalar κ d) (y₂ : Fin v → P.Scalar κ d)
    (tensor : Fin Q → P.Carrier .two κ d)
    (h : ∀ q, tensor q = bracketElement P .two κ d (quadValue y₁ y₂ (out.forms q))) :
    quadTapeStackView out r (def_bracket P .one κ d a₁) (def_bracket P .two κ d a₁)
      (def_bracket P .two κ d a₂) (bracketElement P .one κ d ∘ y₁)
      (bracketElement P .two κ d ∘ y₂) tensor =
      let a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d) := fun i j => r (.inl (i, j))
      let c₀ := fun j => r (.inr (.inl j))
      let prod' := fun i j => r (.inr (.inr (.inl (i, j))))
      let y₀ := fun j => r (.inr (.inr (.inr j)))
      quadPrefixView out (if (quadSimStack a₀ c₀).det = 0 then quadDummyView P κ u v Q
        else quadViewWithStack out a₀ c₀ prod' y₀ a₁ a₂ y₁ y₂) := by
  simp only [quadTapeStackView, quadHybridGroupView]
  split
  · rfl
  · simp only [quadViewWithStack, quadKeyWithTensor, quadSimKey, h]

set_option maxHeartbeats 1200000 in
theorem quadFirstOutput_eq {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin u) (P.Scalar κ d)) (row : Fin u → P.Scalar κ d)
    (r : QuadFirstTape u v → P.Scalar κ d) :
    quadFirstOutput out A row r =
      let a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d) := fun i j => r (.inl (.inl (i, j)))
      let c₀ := fun j => r (.inl (.inr (.inl j)))
      let prod' := fun i j => r (.inl (.inr (.inr (.inl (i, j)))))
      let y₀ := fun j => r (.inl (.inr (.inr (.inr j))))
      let a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d) := fun i j => r (.inr (.inl (i, j)))
      let r₂ : Fin 2 → P.Scalar κ d := fun i => r (.inr (.inr i))
      quadPrefixView out (if (quadSimStack a₀ c₀).det = 0 then quadDummyView P κ u v Q
        else quadViewWithStack out a₀ c₀ prod' y₀ A a₂ (row + out.z₁) (r₂ ᵥ* a₂ + out.z₂)) := by
  have hshift (s : PairingSide) : (fun i => bracketElement P s κ d (row i) +
      bracketElement P s κ d (out.z₁ i)) = bracketElement P s κ d ∘ (row + out.z₁) := by
    funext i
    simp only [Function.comp_apply, Pi.add_apply, bracketElement, add_smul]
  simp only [quadFirstOutput, hshift]
  exact quadTapeStackView_eq out (r ∘ Sum.inl) A _ (row + out.z₁) _ _
    (fun q => quadValueWithFirstBrackets_correct _ _ (out.forms q))

set_option maxHeartbeats 1200000 in
theorem quadSecondOutput_eq {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (A : Matrix (Fin 2) (Fin v) (P.Scalar κ d)) (row : Fin v → P.Scalar κ d)
    (r : QuadSecondTape u v → P.Scalar κ d) :
    quadSecondOutput out A row r =
      let a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d) := fun i j => r (.inl (.inl (i, j)))
      let c₀ := fun j => r (.inl (.inr (.inl j)))
      let prod' := fun i j => r (.inl (.inr (.inr (.inl (i, j)))))
      let y₀ := fun j => r (.inl (.inr (.inr (.inr j))))
      let a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d) := fun i j => r (.inr (.inl (i, j)))
      let r₁ : Fin u → P.Scalar κ d := fun i => r (.inr (.inr i))
      quadPrefixView out (if (quadSimStack a₀ c₀).det = 0 then quadDummyView P κ u v Q
        else quadViewWithStack out a₀ c₀ prod' y₀ a₁ A (r₁ + out.z₁) (row + out.z₂)) := by
  have hshift : (fun j => bracketElement P .two κ d (row j) +
      bracketElement P .two κ d (out.z₂ j)) = bracketElement P .two κ d ∘ (row + out.z₂) := by
    funext j
    simp only [Function.comp_apply, Pi.add_apply, bracketElement, add_smul]
  simp only [quadSecondOutput, hshift]
  exact quadTapeStackView_eq out (r ∘ Sum.inl) _ A _ (row + out.z₂) _
    (fun q => quadValueWithSecondBrackets_correct _ _ (out.forms q))

set_option maxHeartbeats 1800000 in
theorem quadFirstOutput_computes {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω)
    (r : QuadFirstTape u v → Fin (2 ^ (2 * P.scalarLength κ))) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    QuadComputes (quadChallengeInput aux ω (encodeBilateralRowChallenge P κ u))
      (fun X => quadFirstOutput (aux.output X.val.desc ω) X.val.matrix.transpose
        (fun j => X.val.response j 0)
        (fun i => quadScalarFromCoin (P.order κ X.val.desc) (r i)))
      (quadViewGateBound P κ u v Q) := by
  let U := quadProcessorUnit P κ
  let encode := encodeBilateralRowChallenge P κ u
  let hdesc := quadBilateral_description P κ u
  let K := quadChallengeProcessor aux ω encode _ hdesc
  let F := QuadProcessor.quadPrivateChallengeWires aux ω encode _ hdesc
  let W := quadStackWiresFromTape K (r ∘ Sum.inl)
  let a₂ : (X : QuadSupportedChallenge P κ u) → Matrix (Fin 2) (Fin v) (K.Scalar X) :=
    fun X i j => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inl (i, j))))
  let r₂ : (X : QuadSupportedChallenge P κ u) → Fin 2 → K.Scalar X :=
    fun X i => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inr i)))
  let y₂ := fun X => r₂ X ᵥ* a₂ X + (F.out X).z₂
  let y₁g := fun (s : SourceSide) (X : QuadSupportedChallenge P κ u) (i : Fin u) =>
    bracketElement P s.groupSide κ X.val.desc (X.val.response i 0) +
      bracketElement P s.groupSide κ X.val.desc ((F.out X).z₁ i)
  have ha₁ (s : SourceSide) (i : Fin 2) (j : Fin u) :
      K.GroupComputes s.groupSide
        (fun X => bracketElement P s.groupSide κ X.val.desc (X.val.matrix j i)) (3 * U) :=
    (quadReadBilateralMatrix aux ω s i j).budget (Nat.zero_le _)
  have ha₂ (i : Fin 2) (j : Fin v) : K.ScalarComputes (fun X => a₂ X i j) U :=
    K.scalarCoin (r (.inr (.inl (i, j))))
  have hr₂ (i : Fin 2) : K.ScalarComputes (fun X => r₂ X i) U :=
    K.scalarCoin (r (.inr (.inr i)))
  have hy₂ (j : Fin v) : K.ScalarComputes (fun X => y₂ X j) (9 * U) :=
    K.scalarEncryptionRow ha₂ hr₂ F.z₂ j
  have hy₁g (s : SourceSide) (j : Fin u) : K.GroupComputes s.groupSide (fun X => y₁g s X j) (3 * U) := by
    have hold : K.GroupComputes s.groupSide
        (fun X => bracketElement P s.groupSide κ X.val.desc (X.val.response j 0)) 0 :=
      quadReadBilateralResponse aux ω s j
    exact (K.groupAdd hold (K.bracket s.groupSide (F.z₁ j))).budget (by omega)
  have ha₂g (i : Fin 2) (j : Fin v) : K.GroupComputes .two
      (fun X => bracketElement P .two κ X.val.desc (a₂ X i j)) (3 * U) :=
    (K.bracket .two (ha₂ i j)).budget (by omega)
  have hy₂g (j : Fin v) : K.GroupComputes .two
      (fun X => bracketElement P .two κ X.val.desc (y₂ X j)) (11 * U) :=
    (K.bracket .two (hy₂ j)).budget (by omega)
  have hT (q : Fin Q) : K.GroupComputes .two
      (fun X => quadValueWithFirstBrackets (y₁g .two X) (y₂ X) ((F.out X).forms q))
      ((16 * (u * v) + 1) * U) := by
    refine (K.groupDot (fun i : Fin u × Fin v => K.scalarMul (hy₂ i.2) (F.form q i))
      (fun i => hy₁g .two i.1)).budget ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    dsimp only [U]
    ring_nf
    omega
  have hm := quadHybridGroupView_computes K F W hu hv (ha₁ .one) (ha₁ .two) ha₂g
    (fun j => (hy₁g .one j).budget (by omega)) hy₂g hT
  exact QuadProcessor.prefixOfChallenge aux ω encode _ hdesc hm

set_option maxHeartbeats 1800000 in
theorem quadSecondOutput_computes {P : def_pairing} {κ u v Q a c_aux : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω)
    (r : QuadSecondTape u v → Fin (2 ^ (2 * P.scalarLength κ))) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    QuadComputes (quadChallengeInput aux ω (encodeMDDHChallenge P κ .two 2 v 1))
      (fun X => quadSecondOutput (aux.output X.val.desc ω) X.val.matrix.transpose
        (fun j => X.val.response j 0)
        (fun i => quadScalarFromCoin (P.order κ X.val.desc) (r i)))
      (quadViewGateBound P κ u v Q) := by
  let U := quadProcessorUnit P κ
  let encode := encodeMDDHChallenge P κ .two 2 v 1
  let hdesc := quadMddh_description P κ v .two
  let K := quadChallengeProcessor aux ω encode _ hdesc
  let F := QuadProcessor.quadPrivateChallengeWires aux ω encode _ hdesc
  let W := quadStackWiresFromTape K (r ∘ Sum.inl)
  let a₁ : (X : QuadSupportedChallenge P κ v) → Matrix (Fin 2) (Fin u) (K.Scalar X) :=
    fun X i j => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inl (i, j))))
  let y₁ : (X : QuadSupportedChallenge P κ v) → Fin u → K.Scalar X :=
    fun X i => quadScalarFromCoin (P.order κ X.val.desc) (r (.inr (.inr i))) +
      (aux.output X.val.desc ω).z₁ i
  let y₂g := fun (X : QuadSupportedChallenge P κ v) (j : Fin v) =>
    bracketElement P .two κ X.val.desc (X.val.response j 0) +
      bracketElement P .two κ X.val.desc ((F.out X).z₂ j)
  have ha₁ (s : PairingSide) (i : Fin 2) (j : Fin u) :
      K.GroupComputes s (fun X => bracketElement P s κ X.val.desc (a₁ X i j)) (3 * U) :=
    (K.bracket s (K.scalarCoin (r (.inr (.inl (i, j)))))).budget (by omega)
  have ha₂ (i : Fin 2) (j : Fin v) : K.GroupComputes .two
      (fun X => bracketElement P .two κ X.val.desc (X.val.matrix j i)) (3 * U) :=
    (quadReadMddhMatrix aux ω .two i j).budget (Nat.zero_le _)
  have hy₁ (j : Fin u) : K.ScalarComputes (fun X => y₁ X j) (2 * U) :=
    (K.scalarAdd (K.scalarCoin (r (.inr (.inr j)))) (F.z₁ j)).budget (by omega)
  have hy₁g (j : Fin u) : K.GroupComputes .one
      (fun X => bracketElement P .one κ X.val.desc (y₁ X j)) (11 * U) :=
    (K.bracket .one (hy₁ j)).budget (by omega)
  have hy₂g (j : Fin v) : K.GroupComputes .two (fun X => y₂g X j) (3 * U) := by
    have hold : K.GroupComputes .two
        (fun X => bracketElement P .two κ X.val.desc (X.val.response j 0)) 0 :=
      quadReadMddhResponse aux ω .two j
    exact (K.groupAdd hold (K.bracket .two (F.z₂ j))).budget (by omega)
  have hT (q : Fin Q) : K.GroupComputes .two
      (fun X => quadValueWithSecondBrackets (y₁ X) (y₂g X) ((F.out X).forms q))
      ((16 * (u * v) + 1) * U) := by
    refine (K.groupDot (fun i : Fin u × Fin v => K.scalarMul (hy₁ i.1) (F.form q i))
      (fun i => hy₂g i.2)).budget ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    dsimp only [U]
    ring_nf
    omega
  have hm := quadHybridGroupView_computes K F W hu hv (ha₁ .one) (ha₁ .two) ha₂ hy₁g
    (fun j => (hy₂g j).budget (by omega)) hT
  exact QuadProcessor.prefixOfChallenge aux ω encode _ hdesc hm

end Obfuscation

end
