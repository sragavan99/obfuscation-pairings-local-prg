module

public import Obfuscation.Defs.QuadSimulation
public import Obfuscation.Defs.FE1.RootDecode
public import Obfuscation.Lib.TrackC.BilateralSerialization
public import Obfuscation.Lib.TrackC.BilateralWidthLaw
public import Obfuscation.Proofs.lem_bilateral_width
public import Obfuscation.Sanity.AsymmetricPairing
import CslibFrontier.Probability.PMF.Pointwise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public noncomputable section

namespace Obfuscation.Sanity

open scoped NNReal

private abbrev P := threeElementPairing

private theorem quadToyPair (a b : ZMod 3) : P.pairing 0 () a b = a * b := by
  have eq := pair_bracketElement P 0 () a b
  change P.pairing 0 () (a * 1) (b * 1) = (a * b) * 1 at eq
  simpa only [mul_one] using eq

-- The boundary of the two stack blocks and the row order within the second block.
example : (quadStackIndexEquiv 2 3 (.inl (1, 2))).val = 5 ∧
    (quadStackIndexEquiv 2 3 (.inr (0, 0))).val = 6 ∧
    (quadStackIndexEquiv 2 3 (.inr (1, 0))).val = 8 := by decide

-- A mismatched identity coordinate in a Kronecker block contributes exactly zero.
example : quadH (fun _ _ => (2 : ZMod 3)) (fun _ _ => 1)
    (.inl ((1 : Fin 2), (1 : Fin 2))) ((0 : Fin 1), (0 : Fin 2)) = 0 := by decide

-- A singular stack must give precisely the designated constant view.
example : quadSimGivenStack P 0 3 4 1 () (fun _ => 0) (fun _ => 2) 0 0 =
    PMF.pure (quadDummyView P 0 3 4 1) := by
  have stack : quadSimStack (0 : Matrix (Fin 2) (Fin 3) (P.Scalar 0 ())) 0 = 0 := by
    funext i j
    fin_cases i <;> rfl
  simp [quadSimGivenStack, stack]

private abbrev rootGroup : FE1.EncodedGroup P 0 := ⟨P.encodeDesc 0 ()⟩

private def firstRootEmission : FE1.Emission 0 0 0 0 1 :=
  (0, (0, 0), .inl (((0, 0), 0), (0, 0, 0)))

private def rootFixture (emission : ZMod 3) (column : ℕ) : rootGroup.Word .target :=
  P.encode .target 0 () (bracketElement P .target 0 ()
    (if column = 0 then emission else if column = 2518560 then 2 else 0))

private theorem rootZeroWord :
    rootGroup.zero .target = P.encode .target 0 () (bracketElement P .target 0 () 0) := by
  change evalCircuit (P.operations 0 .target).zero (P.encodeDesc 0 ()) = _
  simpa only [bracketElement, zero_smul] using (P.operations 0 .target).zeroCorrect ()

/-- At the one-cell root the first emitted column is one and the first aggregate
has the target encoding of two. -/
example :
    FE1.rootEmittedView 0 0 0 0 1 rootGroup (rootFixture 1) (0, 0) firstRootEmission.1
      firstRootEmission.2.1 firstRootEmission.2.2 = 1 ∧
    FE1.rootAggregateWord 0 0 0 0 1 rootGroup (rootFixture 1) (0, 0) 0 =
      P.encode .target 0 () (bracketElement P .target 0 () 2) := by
  have oneWord : rootGroup.generator .target = P.encode .target 0 () (bracketElement P .target 0 () 1) := by
    change evalCircuit (P.operations 0 .target).generator (P.encodeDesc 0 ()) = _
    simpa only [bracketElement, one_smul] using (P.operations 0 .target).generatorCorrect ()
  have different : P.encode .target 0 () (bracketElement P .target 0 () 1) ≠
      P.encode .target 0 () (bracketElement P .target 0 () 0) := by
    intro eq
    exact one_ne_zero (bracketElement_injective P .target 0 ()
      ((P.format 0).encode_injective .target () eq))
  constructor
  · change Sharing.bitValue (rootGroup.readBit (rootFixture 1 0)) = 1
    simp [rootFixture, FE1.EncodedGroup.readBit, rootZeroWord, oneWord, different, Sharing.bitValue]
  · change rootFixture 1 2518560 = _
    simp [rootFixture]

/-- The same root column decodes to zero when it holds the encoded identity. -/
example :
    FE1.rootEmittedView 0 0 0 0 1 rootGroup (rootFixture 0) (0, 0) firstRootEmission.1
      firstRootEmission.2.1 firstRootEmission.2.2 = 0 := by
  change Sharing.bitValue (rootGroup.readBit (rootFixture 0 0)) = 0
  simp [rootFixture, FE1.EncodedGroup.readBit, rootZeroWord, Sharing.bitValue]

private theorem quadToyOrder : quadMinOrder P 0 = 3 := by
  classical
  unfold quadMinOrder
  obtain ⟨d, _, hd⟩ := @Nat.find_spec _ (fun _ => Classical.propDecidable _) (show ∃ q, ∃ d ∈ (P.setup 0).support, P.order 0 d = q from by
    obtain ⟨d, hd⟩ := (P.setup 0).support_nonempty
    exact ⟨P.order 0 d, d, hd, rfl⟩)
  exact hd.symm

-- At order three, the singular charge is a half and the two width charges are one each.
example : quadInstanceGap P 0 0 0 0 = (5 : ℝ≥0) / 2 := by
  have denom : (3 : ℝ≥0) - 1 = 2 := tsub_eq_of_eq_add (by norm_num)
  norm_num [quadInstanceGap, quadSingularSlack, quadWidthSlack, quadToyOrder, denom]

private def quadToySetup : QuadSetupTape (P.Scalar 0 ()) 1 1 :=
  ⟨0, fun i _ => if i = 0 then 1 else 0, fun i _ => if i = 0 then 1 else 0, 0⟩

-- The subtraction is visible over order three even on a rank-zero setup tape.
example :
    let scheme := def_quad_scheme P 0 1 1
    let msk := scheme.setupOnTape () quadToySetup
    let f : QuadForm (P.Scalar 0 ()) 1 1 := fun _ => 1
    let ct := scheme.encryptOnTape msk.publicKey (fun _ => 1) (fun _ => 2) ⟨0, ![1, 0], ![1, 0]⟩
    scheme.decrypt msk.publicKey f (scheme.key msk f) ct = bracketElement P .target 0 () 2 := by
  simp [def_quad_scheme, quadPublicKey, quadEncodedHF, quadMulGroupColumn, quadGroupRowProduct,
    quadH, def_bracket, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_three, Fin.sum_univ_two, quadToySetup, bracketElement]
  have g₁ : P.generator .one 0 () = (1 : ZMod 3) := rfl
  have g₂ : P.generator .two 0 () = (1 : ZMod 3) := rfl
  have gT : P.generator .target 0 () = (1 : ZMod 3) := rfl
  rw [g₁, g₂, gT, quadToyPair, quadToyPair]
  decide

-- With identity stack and zero form, only the supplied simulator power survives.
example : quadSimKey (1 : Matrix (Fin 3) (Fin 3) (P.Scalar 0 ()))
    (quadPublicKey P 0 () quadToySetup) 0 0 0 0 0 (bracketElement P .two 0 () 2) 2 =
      bracketElement P .two 0 () 2 := by
  change quadSimKey _ _ _ _ _ _ _ _ (Fin.natAdd 2 (0 : Fin 1)) = _
  simp [quadSimKey, quadMulGroupColumn, Matrix.one_apply, quadValue, quadTensor, dotProduct,
    bracketElement]
  change Fin.append _ _ (Fin.natAdd 2 (0 : Fin 1)) = _
  rw [Fin.append_right]

private def quadStackSetup : QuadSetupTape (P.Scalar 0 ()) 1 1 :=
  ⟨!![1, 1, 0; 0, 1, 1], !![1; 2], !![2; 1],
    fun i j => (!![1, 0, 2, 2; 2, 1, 0, 0; 0, 2, 1, 0]) i (quadStackIndexEquiv 1 1 j)⟩

private def quadStackRow : Fin 3 → P.Scalar 0 () := ![1, 1, 1]

private def quadToyStack : Matrix (Fin 3) (Fin 3) (P.Scalar 0 ()) :=
  quadSimStack quadStackSetup.a₀ quadStackRow

private theorem quadToyStack_det : quadToyStack.det = 1 := by
  rw [Matrix.det_fin_three]
  decide

private theorem quadToyStack_inv : quadToyStack⁻¹ = !![0, 2, 1; 1, 1, 2; 2, 0, 1] := by
  rw [Matrix.inv_def, quadToyStack_det, Ring.inverse_one, one_smul, Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

-- Equation (14) on a nonsingular stack, with nonzero data and a nondiagonal inverse.
example :
    let s := quadStackSetup
    let scheme := def_quad_scheme P 0 1 1
    let msk := scheme.setupOnTape () s
    let f : QuadForm (P.Scalar 0 ()) 1 1 := fun _ => 1
    let z₁ : Fin 1 → P.Scalar 0 () := ![1]
    let z₂ : Fin 1 → P.Scalar 0 () := ![1]
    let r₁ : Fin 2 → P.Scalar 0 () := ![2, 1]
    let r₂ : Fin 2 → P.Scalar 0 () := ![1, 1]
    let y₁ := Matrix.vecMul r₁ s.a₁ + z₁
    let y₂ := Matrix.vecMul r₂ s.a₂ + z₂
    let ξ₀ : QuadStackIndex 1 1 → P.Scalar 0 () := fun
      | .inl (j, k) => r₁ j * z₂ k
      | .inr (j, k) => r₂ k * y₁ j
    let y₀ := Matrix.vecMul quadStackRow s.w₀ + ξ₀
    let h := bracketElement P .two 0 () (quadValue z₁ z₂ f)
    quadSimKey quadToyStack msk.publicKey (s.a₀ * s.w₀) y₀ y₁ y₂ f h = scheme.key msk f := by
  dsimp only
  funext i
  unfold quadSimKey
  rw [quadToyStack_inv]
  fin_cases i <;> decide

-- The arbitrary simulator power determines decryption for independently chosen view fields.
example :
    let a₀ := quadStackSetup.a₀
    let a₁ := quadStackSetup.a₁
    let a₂ := quadStackSetup.a₂
    let prod' : Matrix (Fin 2) (QuadStackIndex 1 1) (P.Scalar 0 ()) :=
      fun i j => (!![1, 0, 2, 0; 2, 1, 0, 1]) i (quadStackIndexEquiv 1 1 j)
    let y₀ : QuadStackIndex 1 1 → P.Scalar 0 () :=
      fun i => (![0, 1, 2, 1]) (quadStackIndexEquiv 1 1 i)
    let y₁ : Fin 1 → P.Scalar 0 () := ![2]
    let y₂ : Fin 1 → P.Scalar 0 () := ![2]
    let f : QuadForm (P.Scalar 0 ()) 1 1 := fun _ => 1
    let h := bracketElement P .two 0 () 2
    let pk : QuadPublicKey P 0 () 1 1 :=
      ⟨def_bracket P .one 0 () a₀, def_bracket P .one 0 () prod',
        def_bracket P .one 0 () a₁, def_bracket P .two 0 () a₁, def_bracket P .two 0 () a₂⟩
    let ct : QuadCiphertext P 0 () 1 1 :=
      ⟨bracketElement P .one 0 () ∘ quadStackRow, bracketElement P .one 0 () ∘ y₁,
        bracketElement P .one 0 () ∘ y₀, bracketElement P .two 0 () ∘ y₂⟩
    (def_quad_scheme P 0 1 1).decrypt pk f (quadSimKey quadToyStack pk prod' y₀ y₁ y₂ f h) ct =
      P.pairing 0 () (P.generator .one 0 ()) h := by
  dsimp only
  unfold quadSimKey
  rw [quadToyStack_inv]
  simp only [def_quad_scheme, quadToyPair]
  decide

-- Both response fields carry the same row, using different group encodings.
example :
    let X : MDDHChallenge P 0 2 3 1 := ⟨(), !![0, 1; 2, 1; 1, 0], !![1; 0; 2]⟩
    let fields := bitsRight (n := P.descriptionLength 0) (encodeBilateralRowChallenge P 0 3 X)
    let oneWidth := groupMatrixLength P 0 .one 2 3 + groupMatrixLength P 0 .one 1 3
    let twoWidth := groupMatrixLength P 0 .two 2 3 + groupMatrixLength P 0 .two 1 3
    let oneRow := bitsRight (n := groupMatrixLength P 0 .one 2 3) (bitsLeft (m := twoWidth) fields)
    let twoRow := bitsRight (n := groupMatrixLength P 0 .two 2 3) (bitsRight (n := oneWidth) fields)
    oneRow = encodeGroupMatrix P 0 .one () !![1, 0, 2] ∧
      twoRow = encodeGroupMatrix P 0 .two () !![1, 0, 2] := by
  dsimp only
  constructor <;> funext i <;> fin_cases i <;> decide

private def quadZeroRowAtom : def_bits (bilateralRowLength P 0 1) :=
  encodeBilateralRowChallenge P 0 1 ⟨(), 0, 0⟩

private theorem quadZeroRowAtom_mass (real : Bool) :
    bilateralRowLaw P 0 1 real quadZeroRowAtom =
      uniformMDDHBase P 0 2 1 () 0 *
        mddhResponse (0 : Matrix (Fin 1) (Fin 2) (P.Scalar 0 ())) 1 real 0 := by
  simp only [bilateralRowLaw, mddhSample, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [PMF.pure_bind]
  apply Cslib.Probability.PMF.bind_map_apply_eq_of_unique _ rfl
  intro M _ R _ h
  -- The first source's two fields already determine both transposed matrices.
  have split {n m : ℕ} {a a' : def_bits n} {b b' : def_bits m}
      (eq : bitsAppend a b = bitsAppend a' b') : a = a' ∧ b = b' :=
    Prod.mk.inj ((Fin.appendEquiv n m).injective eq)
  unfold quadZeroRowAtom encodeBilateralRowChallenge at h
  obtain ⟨matrixEq, rowEq⟩ := split (split (split h).2).1
  constructor <;> apply Matrix.transpose_injective <;> apply def_bracket_injective P .one 0 () <;>
    apply encodeGroupMatrix_injective P 0 .one () <;> assumption

-- At order three and width one, a zero matrix forces a zero row only in the real game.
example : bilateralRowLaw P 0 1 true quadZeroRowAtom = 1 / 9 ∧
    bilateralRowLaw P 0 1 false quadZeroRowAtom = 1 / 27 := by
  have matrices : Fintype.card (Matrix (Fin 1) (Fin 2) (P.Scalar 0 ())) = 9 := by decide
  have rows : Fintype.card (Matrix (Fin 1) (Fin 1) (P.Scalar 0 ())) = 3 := by decide
  have realResponse : mddhResponse (0 : Matrix (Fin 1) (Fin 2) (P.Scalar 0 ())) 1 true =
      PMF.pure 0 := by
    simp only [mddhResponse, ↓reduceIte, Matrix.zero_mul]
    exact PMF.map_const _ _
  constructor
  · rw [quadZeroRowAtom_mass, realResponse]
    simp [uniformMDDHBase, matrices, one_div]
  · rw [quadZeroRowAtom_mass]
    norm_num [uniformMDDHBase, mddhResponse, matrices, rows, one_div, ← ENNReal.mul_inv]

private def widthThreeToy : MDDHChallenge P 0 2 3 1 :=
  ⟨(), !![0, 1; 2, 1; 1, 0], !![1; 0; 2]⟩

-- Width one transports the common matrix and response by the same multiplier.
example :
    let X := widthTransport widthThreeToy !![1, 1, 0]
    X.matrix = !![2, 2] ∧ X.response = !![1] ∧
    ∀ s : SourceSide,
      encodeBilateralChallenge P 0 2 1 1 X ∘ columnSourceIndex P 0 1 s =
        encodeMDDHChallenge P 0 s 2 1 1 X := by
  dsimp only
  exact ⟨by decide, by decide, fun s => columnSourceIndex_eval P 0 1 s _⟩

-- A distinct second multiplier row gives a different response in width two.
example :
    let X := widthTransport widthThreeToy !![0, 1, 1; 1, 0, 1]
    X.matrix = !![0, 1; 1, 1] ∧ X.response = !![2; 0] ∧
    ∀ s : SourceSide,
      encodeBilateralChallenge P 0 2 2 1 X ∘ columnSourceIndex P 0 2 s =
        encodeMDDHChallenge P 0 s 2 2 1 X := by
  dsimp only
  exact ⟨by decide, by decide, fun s => columnSourceIndex_eval P 0 2 s _⟩

-- The concrete width-three bound applies at both narrow widths and either source.
example (t : ℕ) (eps : ℝ≥0) (s : SourceSide)
    (h₁ : Statements.asm_bilateral_row P 0 3
      (t + c_bilateral_width P 0 1 + c_bilateral_projection P 0 3) eps)
    (h₂ : Statements.asm_bilateral_row P 0 3
      (t + c_bilateral_width P 0 2 + c_bilateral_projection P 0 3) eps) :
    Statements.asm_mddh P 0 s 2 1 1 t (eps + quadWidthSlack P 0) ∧
      Statements.asm_mddh P 0 s 2 2 1 t (eps + quadWidthSlack P 0) :=
  ⟨asm_bilateral_row_width_project P 0 1 t eps s h₁, asm_bilateral_row_width_project P 0 2 t eps s h₂⟩

end Obfuscation.Sanity

end
