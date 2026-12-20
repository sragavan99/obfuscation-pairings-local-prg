module

public import Obfuscation.Lib.TrackC.QuadChallengeCircuits
public import Obfuscation.Lib.TrackC.QuadReductionCircuits
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Obfuscation

theorem quadMddh_description (P : def_pairing) (κ w : ℕ) (s : SourceSide)
    (X : MDDHChallenge P κ 2 w 1) :
    (fun i => encodeMDDHChallenge P κ s 2 w 1 X (Fin.castAdd _ i)) = P.encodeDesc κ X.desc := by
  funext i
  simp [encodeMDDHChallenge]

theorem quadBilateral_description (P : def_pairing) (κ w : ℕ)
    (X : MDDHChallenge P κ 2 w 1) :
    (fun i => encodeBilateralRowChallenge P κ w X (Fin.castAdd _ i)) = P.encodeDesc κ X.desc := by
  funext i
  simp [encodeBilateralRowChallenge]

/-- The challenge and auxiliary output share the same public description. -/
def quadChallengeProcessor {P : def_pairing} {κ u v Q a c_aux w n : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω)
    (encode : MDDHChallenge P κ 2 w 1 → def_bits n)
    (wires : Fin (P.descriptionLength κ) → Fin n)
    (hdesc : ∀ X, (fun i => encode X (wires i)) = P.encodeDesc κ X.desc) :
    QuadProcessor P κ (quadChallengeInput aux ω encode) where
  desc X := X.val.desc
  readDesc := (QuadComputes.project ((Fin.castAdd _) ∘ wires)).eq_output fun X => by
    simpa only [quadChallengeInput, Function.comp_apply, bitsAppend, Fin.append_left] using hdesc X.val

namespace QuadProcessor

variable {P : def_pairing} {κ u v Q a c_aux w n : ℕ} {Ω : Type}
  (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω)
  (encode : MDDHChallenge P κ 2 w 1 → def_bits n)
  (wires : Fin (P.descriptionLength κ) → Fin n)
  (hdesc : ∀ X, (fun i => encode X (wires i)) = P.encodeDesc κ X.desc)

theorem readAux :
    QuadComputes (quadChallengeInput aux ω encode)
      (fun X => quadEncodeAuxData (aux.output X.val.desc ω)) 0 :=
  (QuadComputes.project (Fin.natAdd n)).eq_output fun X => by
    funext i
    simp [quadChallengeInput]

/-- All numeric auxiliary coefficients are directly available as input wires. -/
def quadPrivateChallengeWires : QuadPrivateWires (quadChallengeProcessor aux ω encode wires hdesc) u v Q a where
  out X := aux.output X.val.desc ω
  z₁ i := by
    refine ((readAux aux ω encode).select (fun j => Fin.natAdd a
      (Fin.castAdd _ (finProdFinEquiv (i, j))))).eq_output ?_
    intro X
    funext j
    simp [quadEncodeAuxData, quadEncodeVector, quadChallengeProcessor]
  z₂ i := by
    refine ((readAux aux ω encode).select (fun j => Fin.natAdd a
      (Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (i, j)))))).eq_output ?_
    intro X
    funext j
    simp [quadEncodeAuxData, quadEncodeVector, quadChallengeProcessor]
  form q i := by
    refine ((readAux aux ω encode).select (fun j => Fin.natAdd a (Fin.natAdd _ (Fin.natAdd _
      (finProdFinEquiv (finProdFinEquiv (q, finProdFinEquiv i), j)))))).eq_output ?_
    intro X
    funext j
    simp only [quadEncodeAuxData, quadEncodeForms, quadEncodeVector, quadChallengeProcessor,
      bitsAppend, Fin.append_right, Equiv.symm_apply_apply]

include wires hdesc in
theorem prefixOfChallenge {view : QuadSupportedChallenge P κ w → def_bits (quadViewLength P κ u v Q)}
    {g : ℕ} (hv : QuadComputes (quadChallengeInput aux ω encode) view g) :
    QuadComputes (quadChallengeInput aux ω encode)
      (fun X => quadPrefixView (aux.output X.val.desc ω) (view X)) g := by
  refine (quadChallengeProcessor aux ω encode wires hdesc).encodePrefix
    (out := fun X => aux.output X.val.desc ω) ?_ ?_ hv
  · exact ((readAux aux ω encode).select (Fin.castAdd _)).eq_output fun X => by
      funext i
      simp [quadEncodeAuxData]
  · exact ((readAux aux ω encode).select (fun i => Fin.natAdd a
      (Fin.natAdd _ (Fin.natAdd _ i)))).eq_output fun X => by
      funext i
      simp [quadEncodeAuxData, quadChallengeProcessor]

end QuadProcessor

private theorem quadReadRaw {P : def_pairing} {κ u v Q a c_aux w n : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω)
    (encode : MDDHChallenge P κ 2 w 1 → def_bits n) :
    QuadComputes (quadChallengeInput aux ω encode) (fun X => encode X.val) 0 :=
  (QuadComputes.project (Fin.castAdd _)).eq_output fun X => by
    funext i
    simp [quadChallengeInput]

private def quadMatrixBit {r c b : ℕ} (i : Fin r) (j : Fin c) (k : Fin b) : Fin (r * c * b) :=
  finProdFinEquiv (finProdFinEquiv (i, j), k)

theorem quadReadMddhMatrix {P : def_pairing} {κ u v Q a c_aux w : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω) (s : SourceSide) (i : Fin 2) (j : Fin w) :
    QuadComputes (quadChallengeInput aux ω (encodeMDDHChallenge P κ s 2 w 1))
      (fun X => P.encode s.groupSide κ X.val.desc
        (bracketElement P s.groupSide κ X.val.desc (X.val.matrix j i))) 0 := by
  refine ((quadReadRaw aux ω _).select (fun k =>
    Fin.natAdd _ (Fin.castAdd _ (quadMatrixBit j i k)))).eq_output ?_
  intro X
  funext k
  simp [encodeMDDHChallenge, encodeGroupMatrix, def_bracket, quadMatrixBit]

theorem quadReadMddhResponse {P : def_pairing} {κ u v Q a c_aux w : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω) (s : SourceSide) (j : Fin w) :
    QuadComputes (quadChallengeInput aux ω (encodeMDDHChallenge P κ s 2 w 1))
      (fun X => P.encode s.groupSide κ X.val.desc
        (bracketElement P s.groupSide κ X.val.desc (X.val.response j 0))) 0 := by
  refine ((quadReadRaw aux ω _).select (fun k =>
    Fin.natAdd _ (Fin.natAdd _ (quadMatrixBit j (0 : Fin 1) k)))).eq_output ?_
  intro X
  funext k
  simp [encodeMDDHChallenge, encodeGroupMatrix, def_bracket, quadMatrixBit]

theorem quadReadBilateralMatrix {P : def_pairing} {κ u v Q a c_aux w : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω) (s : SourceSide) (i : Fin 2) (j : Fin w) :
    QuadComputes (quadChallengeInput aux ω (encodeBilateralRowChallenge P κ w))
      (fun X => P.encode s.groupSide κ X.val.desc
        (bracketElement P s.groupSide κ X.val.desc (X.val.matrix j i))) 0 := by
  cases s
  · refine ((quadReadRaw aux ω _).select (fun (k : Fin (P.elementLength .one κ)) => Fin.natAdd _
      (Fin.castAdd _ (Fin.castAdd _ (quadMatrixBit i j k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeBilateralRowChallenge, bitsAppend, quadMatrixBit, SourceSide.groupSide]
    rw [Fin.append_right, Fin.append_left, Fin.append_left]
    simp only [encodeGroupMatrix, def_bracket, Matrix.transpose_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · refine ((quadReadRaw aux ω _).select (fun (k : Fin (P.elementLength .two κ)) => Fin.natAdd _
      (Fin.natAdd _ (Fin.castAdd _ (quadMatrixBit i j k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeBilateralRowChallenge, bitsAppend, quadMatrixBit, SourceSide.groupSide]
    rw [Fin.append_right, Fin.append_right, Fin.append_left]
    simp only [encodeGroupMatrix, def_bracket, Matrix.transpose_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem quadReadBilateralResponse {P : def_pairing} {κ u v Q a c_aux w : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω) (s : SourceSide) (j : Fin w) :
    QuadComputes (quadChallengeInput aux ω (encodeBilateralRowChallenge P κ w))
      (fun X => P.encode s.groupSide κ X.val.desc
        (bracketElement P s.groupSide κ X.val.desc (X.val.response j 0))) 0 := by
  cases s
  · refine ((quadReadRaw aux ω _).select (fun (k : Fin (P.elementLength .one κ)) => Fin.natAdd _
      (Fin.castAdd _ (Fin.natAdd _ (quadMatrixBit (0 : Fin 1) j k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeBilateralRowChallenge, bitsAppend, quadMatrixBit, SourceSide.groupSide]
    rw [Fin.append_right, Fin.append_left, Fin.append_right]
    simp only [encodeGroupMatrix, def_bracket, Matrix.transpose_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · refine ((quadReadRaw aux ω _).select (fun (k : Fin (P.elementLength .two κ)) => Fin.natAdd _
      (Fin.natAdd _ (Fin.natAdd _ (quadMatrixBit (0 : Fin 1) j k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeBilateralRowChallenge, bitsAppend, quadMatrixBit, SourceSide.groupSide]
    rw [Fin.append_right, Fin.append_right, Fin.append_right]
    simp only [encodeGroupMatrix, def_bracket, Matrix.transpose_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem quadMddhLength_le_bilateral (P : def_pairing) (κ w : ℕ) (s : SourceSide) :
    mddhLength P κ s 2 w 1 ≤ bilateralRowLength P κ w := by
  cases s <;>
    simp only [mddhLength, bilateralRowLength, groupMatrixLength, SourceSide.groupSide] <;>
    ring_nf <;> omega

theorem quadBilateralLength_mono (P : def_pairing) (κ : ℕ) {r s : ℕ} (h : r ≤ s) :
    bilateralRowLength P κ r ≤ bilateralRowLength P κ s := by
  simp only [bilateralRowLength, groupMatrixLength]
  gcongr

theorem quadViewGateBound_le {P : def_pairing} {κ u v Q n : ℕ}
    (hn : n ≤ bilateralRowLength P κ (max 3 (max u v))) :
    n + 3 * (quadViewGateBound P κ u v Q + 1) ≤ c_quad P κ u v Q := by
  have h : 1 ≤ (Q + 1) * (u + v + 1) ^ 3 * quadProcessorUnit P κ := by
    have h' : 0 < quadProcessorUnit P κ := by
      unfold quadProcessorUnit
      positivity
    exact Nat.succ_le_of_lt (by positivity)
  have hdef : quadViewGateBound P κ u v Q = 200 *
    ((Q + 1) * (u + v + 1) ^ 3 * quadProcessorUnit P κ) := by
      unfold quadViewGateBound
      ring
  rw [hdef]
  unfold c_quad
  have he : 1024 * (Q + 1) * (u + v + 1) ^ 3 *
      (P.gateBound κ + 1024 * (P.scalarLength κ + 1) ^ 4) =
      1024 * ((Q + 1) * (u + v + 1) ^ 3 * quadProcessorUnit P κ) := by
    unfold quadProcessorUnit
    ring
  rw [he]
  omega

end Obfuscation

end
