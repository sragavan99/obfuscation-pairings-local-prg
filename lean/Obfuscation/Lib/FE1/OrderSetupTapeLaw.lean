module

public import Obfuscation.Defs.FE1.OrderSampling
public import Obfuscation.Lib.FE1.OrderTapePacking

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Uniform`
(`uniformOfFintype_map_equiv`, `uniformOfFintype_prod`), and Mathlib's
`Fin.appendEquiv`, `Equiv.curry`, `Equiv.arrowCongr` and `finProdFinEquiv`.

Checks that the exact setup tail packs independent quadratic setup tapes,
with the declared field words in their native positions.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o : ℕ}

abbrev SetupDraws (S : SetupPlan C I o) :=
  (t : Fin C.levels) → Fin (S.quadScalarCount t) → C.pairing.Scalar (C.groupIndex I) (S.groups t)

abbrev SetupDrawTail (S : SetupPlan C I o) (draws : SetupDraws S) : List Bool :=
  (List.ofFn fun t => packedScalarWords (C.scalarTapeWidth I) (draws t)).flatten

theorem exactSetupTail_packed (S : SetupPlan C I o) :
    S.exactSetupTail = (PMF.pi (fun t : Fin C.levels =>
       PMF.uniformOfFintype (Fin (S.quadScalarCount t) → C.pairing.Scalar (C.groupIndex I) (S.groups t)))).map
      (SetupDrawTail S) := by
  unfold SetupPlan.exactSetupTail
  simp only [exactScalarWords_packed, mapM_finRange_independent, PMF.map_comp]
  rfl

private abbrev quadSetupBox (R : Type) (u v : ℕ) :=
  ((Matrix (Fin 2) (Fin 3) R × Matrix (Fin 2) (Fin u) R) × Matrix (Fin 2) (Fin v) R) ×
    Matrix (Fin 3) (QuadStackIndex u v) R

private def matrixFromWords (R : Type) (rows columns : ℕ) :
    (Fin (rows * columns) → R) ≃ Matrix (Fin rows) (Fin columns) R :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl R)).trans (Equiv.curry (Fin rows) (Fin columns) R)

private theorem matrixFromWords_apply {R : Type} {rows columns : ℕ}
    (words : Fin (rows * columns) → R) (i : Fin rows) (j : Fin columns) :
    matrixFromWords R rows columns words i j = words (finProdFinEquiv (i, j)) := rfl

private def splitQuadSetup (R : Type) (u v : ℕ) :
    (Fin (6 + 2 * u + 2 * v + 3 * (2 * v + 2 * u)) → R) ≃ quadSetupBox R u v :=
  let A₀ := matrixFromWords R 2 3
  let A₁ := matrixFromWords R 2 u
  let A₂ := matrixFromWords R 2 v
  let W₀ := (matrixFromWords R 3 (2 * v + 2 * u)).trans
    (Equiv.arrowCongr (Equiv.refl (Fin 3)) (Equiv.arrowCongr (quadStackIndexEquiv u v).symm (Equiv.refl R)))
  let first := (Fin.appendEquiv (α := R) 6 (2 * u)).symm.trans (A₀.prodCongr A₁)
  let second := (Fin.appendEquiv (α := R) (6 + 2 * u) (2 * v)).symm.trans (first.prodCongr A₂)
  (Fin.appendEquiv (α := R) (6 + 2 * u + 2 * v) (3 * (2 * v + 2 * u))).symm.trans (second.prodCongr W₀)

private def quadSetupBox_tape {R : Type} {u v : ℕ} (box : quadSetupBox R u v) :
    QuadSetupTape R u v :=
  ⟨box.1.1.1, box.1.1.2, box.1.2, box.2⟩

private theorem readSetupDraws (S : SetupPlan C I o) (draws : SetupDraws S) (t : Fin C.levels)
    (fit : C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I)
    (j : Fin (S.quadScalarCount t)) :
    (modPDraw (tapeWord (C.scalarTapeWidth I) (S.levelTapeStart t + j.val * C.scalarTapeWidth I)
      (SetupDrawTail S draws)) : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = draws t j := by
  unfold SetupPlan.levelTapeStart SetupPlan.levelTapeWidth SetupDrawTail
  have length (s : Fin C.levels) :
      (packedScalarWords (C.scalarTapeWidth I) (draws s)).length = S.quadScalarCount s * C.scalarTapeWidth I :=
    packedScalarWords_length _ _
  simp_rw [← length]
  rw [tapeWord_flatten_at (fun s => packedScalarWords (C.scalarTapeWidth I) (draws s)) t (by
    rw [length]
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)),
    tapeWord_packedScalarWords, modPDraw_pairingNatWord fit]

private theorem setupTape_packedScalars (S : SetupPlan C I o) (draws : SetupDraws S) (t : Fin C.levels)
    (fit : C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    S.setupTape t (SetupDrawTail S draws) =
      quadSetupBox_tape (splitQuadSetup _ (S.plan.firstWidth t) (S.plan.secondWidth t) (draws t)) := by
  let u := S.plan.firstWidth t
  let v := S.plan.secondWidth t
  let j₀ (i : Fin 2) (j : Fin 3) := Fin.castAdd (3 * (2 * v + 2 * u))
    (Fin.castAdd (2 * v) (Fin.castAdd (2 * u) (finProdFinEquiv (i, j))))
  let j₁ (i : Fin 2) (j : Fin u) := Fin.castAdd (3 * (2 * v + 2 * u))
    (Fin.castAdd (2 * v) (Fin.natAdd 6 (finProdFinEquiv (i, j))))
  let j₂ (i : Fin 2) (j : Fin v) := Fin.castAdd (3 * (2 * v + 2 * u))
    (Fin.natAdd (6 + 2 * u) (finProdFinEquiv (i, j)))
  let jW (i : Fin 3) (j : QuadStackIndex u v) :=
    Fin.natAdd (6 + 2 * u + 2 * v) (finProdFinEquiv (i, quadStackIndexEquiv u v j))
  unfold quadSetupBox_tape
  change S.setupTape t (SetupDrawTail S draws) =
    ⟨fun i j => draws t (j₀ i j), fun i j => draws t (j₁ i j),
        fun i j => draws t (j₂ i j), fun i j => draws t (jW i j)⟩
  dsimp only [SetupPlan.setupTape]
  apply (QuadSetupTape.mk.injEq ..).mpr
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j
  · simpa only [j₀, Fin.val_castAdd, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using
      readSetupDraws S draws t fit (j₀ i j)
  · simpa only [j₁, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val,
      Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using readSetupDraws S draws t fit (j₁ i j)
  · simpa only [j₂, Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val,
      Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using readSetupDraws S draws t fit (j₂ i j)
  · have addr : (jW i j).val = 6 + 2 * u + 2 * v + i.val * (2 * v + 2 * u) +
        (quadStackIndexEquiv u v j).val := by
      simp only [jW, Fin.val_natAdd, finProdFinEquiv_apply_val]
      ac_rfl
    have h := readSetupDraws S draws t fit (jW i j)
    rw [addr] at h
    exact h

private theorem quadSetupDraws_law (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (u v : ℕ) :
    (PMF.uniformOfFintype (Fin (6 + 2 * u + 2 * v + 3 * (2 * v + 2 * u)) → F.Scalar κ d)).map
      (quadSetupBox_tape ∘ splitQuadSetup (F.Scalar κ d) u v) = quadSetupTapeLaw F κ d u v := by
  let R := F.Scalar κ d
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  change (PMF.uniformOfFintype (((Matrix (Fin 2) (Fin 3) R × Matrix (Fin 2) (Fin u) R) ×
      Matrix (Fin 2) (Fin v) R) × Matrix (Fin 3) (QuadStackIndex u v) R)).map
      quadSetupBox_tape = _
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp_rw [PMF.map_comp, Function.comp_def]
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, quadSetupTapeLaw, quadSetupBox_tape]
  rfl

/-- Read one level's quadratic setup from its independent scalar draws. -/
def setupTapeOfDraws (S : SetupPlan C I o) (t : Fin C.levels)
    (draw : Fin (S.quadScalarCount t) → C.pairing.Scalar (C.groupIndex I) (S.groups t)) :
    QuadSetupTape (C.pairing.Scalar (C.groupIndex I) (S.groups t)) (S.plan.firstWidth t) (S.plan.secondWidth t) :=
  quadSetupBox_tape (splitQuadSetup _ (S.plan.firstWidth t) (S.plan.secondWidth t) draw)

theorem setupTape_readDraws (S : SetupPlan C I o) (draws : SetupDraws S) (t : Fin C.levels)
    (fit : C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    S.setupTape t (SetupDrawTail S draws) = setupTapeOfDraws S t (draws t) :=
  setupTape_packedScalars S draws t fit

theorem uniform_setupTapeOfDraws (S : SetupPlan C I o) (t : Fin C.levels) :
    (PMF.uniformOfFintype _).map (setupTapeOfDraws S t) =
      quadSetupTapeLaw C.pairing (C.groupIndex I) (S.groups t) (S.plan.firstWidth t) (S.plan.secondWidth t) :=
  quadSetupDraws_law C.pairing (C.groupIndex I) (S.groups t) _ _

private theorem quadSetupTape_finite (R : Type) [Finite R] (u v : ℕ) :
    Finite (QuadSetupTape R u v) :=
  Finite.of_injective (fun s : QuadSetupTape R u v => (((s.a₀, s.a₁), s.a₂), s.w₀))
    (fun x y h => by cases x; cases y; cases h; rfl)

/-- The setup algorithm reads one independent quadratic field tape per level. -/
def exactSetupTapes (S : SetupPlan C I o) : PMF
    ((t : Fin C.levels) → QuadSetupTape (C.pairing.Scalar (C.groupIndex I) (S.groups t))
      (S.plan.firstWidth t) (S.plan.secondWidth t)) :=
  letI : ∀ t : Fin C.levels, Finite (QuadSetupTape (C.pairing.Scalar (C.groupIndex I) (S.groups t))
      (S.plan.firstWidth t) (S.plan.secondWidth t)) := fun _ => quadSetupTape_finite _ _ _
  PMF.pi fun t => quadSetupTapeLaw C.pairing (C.groupIndex I) (S.groups t) (S.plan.firstWidth t) (S.plan.secondWidth t)

theorem exactSetupTail_tapeLaw (S : SetupPlan C I o)
    (fit : ∀ t, C.pairing.order (C.groupIndex I) (S.groups t) ≤ 2 ^ C.scalarTapeWidth I) :
    S.exactSetupTail.map (fun tail t => S.setupTape t tail) = exactSetupTapes S := by
  let : ∀ t : Fin C.levels, Finite (QuadSetupTape (C.pairing.Scalar (C.groupIndex I) (S.groups t))
      (S.plan.firstWidth t) (S.plan.secondWidth t)) := fun _ => quadSetupTape_finite _ _ _
  rw [exactSetupTail_packed, PMF.map_comp]
  have read (draws : SetupDraws S) : (fun t => S.setupTape t (SetupDrawTail S draws)) =
      fun t => (quadSetupBox_tape ∘ splitQuadSetup _ (S.plan.firstWidth t) (S.plan.secondWidth t)) (draws t) :=
    funext fun t => setupTape_packedScalars S draws t (fit t)
  change (PMF.pi _).map (fun draws => fun t => S.setupTape t (SetupDrawTail S draws)) = _
  rw [funext read]
  calc
    _ = PMF.pi (fun t : Fin C.levels => (PMF.uniformOfFintype
        (Fin (S.quadScalarCount t) → C.pairing.Scalar (C.groupIndex I) (S.groups t))).map
          (quadSetupBox_tape ∘ splitQuadSetup _ (S.plan.firstWidth t) (S.plan.secondWidth t))) :=
      (PMF.pi_map _ _).symm
    _ = exactSetupTapes S := by
      unfold exactSetupTapes
      apply congrArg PMF.pi
      exact funext fun t => quadSetupDraws_law C.pairing (C.groupIndex I) (S.groups t)
        (S.plan.firstWidth t) (S.plan.secondWidth t)

end Obfuscation.FE1

end
