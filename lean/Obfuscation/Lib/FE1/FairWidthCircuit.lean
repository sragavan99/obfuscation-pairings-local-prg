module

public import Obfuscation.Lib.FE1.QuadOrderLocalInput
public import Obfuscation.Lib.TrackC.BilateralWidthLaw
public import Obfuscation.Lib.TrackC.BilateralSerialization

/-!
Outside Lean: Mathlib's `Matrix.mul_apply`, `Finset.sum_smul`,
`Fintype.card_fin`, and cslib's circuit laws for mapping input and output
wires. Checks a fair-tape width-lift circuit on the column challenge, using
the same bounded mod-p multiplier in both sources.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits

variable {F : def_pairing} {κ w ell cols : ℕ}

abbrev FairWidthTape (w ell : ℕ) := Fin w × Fin 3 → def_bits ell

def fairWidthMatrix (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (tape : FairWidthTape w ell) :
    Matrix (Fin w) (Fin 3) (F.Scalar κ d) :=
  fun i j => modPDraw (tape (i, j))

def fairWidthEntryGates (F : def_pairing) (κ ell : ℕ) : ℕ :=
  3 * (quadOrderTapeGateCost F κ ell + 2 * quadProcessorUnit F κ) + quadProcessorUnit F κ

def fairWidthCircuitSize (F : def_pairing) (κ w ell : ℕ) (source : Option SourceSide) : ℕ :=
  widthChallengeLength F κ 3 source + 2 * widthChallengeLength F κ w source +
    3 * (6 * w * fairWidthEntryGates F κ ell + 2)

private def widthProcessor (s : SourceSide) :
    QuadProcessor F κ (encodeMDDHChallenge F κ s 2 3 1) where
  desc X := X.desc
  readDesc := (QuadComputes.project (Fin.castAdd _)).eq_output fun X => by
    funext j
    exact Fin.append_left (F.encodeDesc κ X.desc) _ j

private def widthMatrixBit {rows cols el : ℕ} (i : Fin rows) (j : Fin cols) (b : Fin el) :
    Fin (rows * cols * el) :=
  finProdFinEquiv (finProdFinEquiv (i, j), b)

private theorem widthBaseWire (s : SourceSide) (i : Fin 3) (j : Fin 2) :
    (widthProcessor (F := F) (κ := κ) s).GroupComputes s.groupSide
      (fun X => bracketElement F s.groupSide κ X.desc (X.matrix i j)) 0 := by
  refine (QuadComputes.project (fun b => Fin.natAdd _ (Fin.castAdd _ (widthMatrixBit i j b)))).eq_output ?_
  intro X
  funext b
  simp only [widthProcessor, encodeMDDHChallenge, bitsAppend, Fin.append_right, Fin.append_left, encodeGroupMatrix,
    widthMatrixBit, Equiv.symm_apply_apply, def_bracket]

private theorem widthResponseWire (s : SourceSide) (i : Fin 3) (j : Fin 1) :
    (widthProcessor (F := F) (κ := κ) s).GroupComputes s.groupSide
      (fun X => bracketElement F s.groupSide κ X.desc (X.response i j)) 0 := by
  refine (QuadComputes.project (fun b => Fin.natAdd _ (Fin.natAdd _ (widthMatrixBit i j b)))).eq_output ?_
  intro X
  funext b
  simp only [widthProcessor, encodeMDDHChallenge, bitsAppend, Fin.append_right, encodeGroupMatrix,
    widthMatrixBit, Equiv.symm_apply_apply, def_bracket]

private theorem fairWidthMatrix_computes {α : Type} {n : ℕ} {src : α → def_bits n}
    (K : QuadProcessor F κ src) (s : PairingSide) (tape : FairWidthTape w ell)
    (mat : (x : α) → Matrix (Fin 3) (Fin cols) (K.Scalar x))
    (entry : ∀ i j, K.GroupComputes s (fun x => bracketElement F s κ (K.desc x) (mat x i j)) 0) :
    QuadComputes src (fun x => encodeGroupMatrix F κ s (K.desc x)
      (def_bracket F s κ (K.desc x) (fairWidthMatrix F κ (K.desc x) tape * mat x)))
      ((w * cols) * fairWidthEntryGates F κ ell) := by
  let out (ij : Fin w × Fin cols) (x : α) :=
    bracketElement F s κ (K.desc x) ((fairWidthMatrix F κ (K.desc x) tape * mat x) ij.1 ij.2)
  have hRow (i : Fin w) (j : Fin cols) : K.GroupComputes s (out (i, j)) (fairWidthEntryGates F κ ell) := by
    have hTape (k : Fin 3) : K.ScalarComputes (fun x => fairWidthMatrix F κ (K.desc x) tape i k)
        (quadOrderTapeGateCost F κ ell) := K.scalarWord (QuadComputes.const (tape (i, k)))
    have hSum := K.groupSum (fun k => K.groupSmul (hTape k) (entry k j))
    refine (hSum.eq_output ?_).budget ?_
    · intro x
      congr 1
      simp only [out, Matrix.mul_apply, bracketElement, smul_smul, Finset.sum_smul]
    · simp only [Nat.add_zero, Fintype.card_fin, fairWidthEntryGates, Nat.add_assoc, two_mul, le_refl]
  have h := QuadComputes.family_uniform
    (fun i x => F.encode s κ (K.desc x) (out (finProdFinEquiv.symm i) x))
    (finProdFinEquiv.symm : Fin (w * cols * F.elementLength s κ) → Fin (w * cols) × Fin (F.elementLength s κ))
    (fun i => hRow (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  simpa only [Fintype.card_fin] using h.eq_output (fun x => by
    funext i
    rfl)

private theorem singleWidth_exists (source : SourceSide) (tape : FairWidthTape w ell) :
    ∃ A : def_circuit (mddhLength F κ source 2 3 1) (mddhLength F κ source 2 w 1),
      A.size ≤ 3 * w * fairWidthEntryGates F κ ell + 1 ∧
      ∀ X, evalCircuit A (encodeMDDHChallenge F κ source 2 3 1 X) =
        encodeMDDHChallenge F κ source 2 w 1 (widthTransport X (fairWidthMatrix F κ X.desc tape)) := by
  let K := widthProcessor (F := F) (κ := κ) source
  have hBase := fairWidthMatrix_computes K source.groupSide tape (fun X => X.matrix) (widthBaseWire source)
  have hResponse := fairWidthMatrix_computes K source.groupSide tape (fun X => X.response) (widthResponseWire source)
  obtain ⟨A, hA, hEval⟩ := (K.readDesc.append (hBase.append hResponse)).exists_circuit
  refine ⟨A, hA.trans_eq ?_, hEval⟩
  simp only [Nat.zero_add, Nat.mul_one]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Both branches emit the widened challenge, using the same read description. -/
theorem fairWidthCircuit_exists (source : Option SourceSide) (tape : FairWidthTape w ell) :
    ∃ A : def_circuit (widthChallengeLength F κ 3 source) (widthChallengeLength F κ w source),
      circuitSize A ≤ fairWidthCircuitSize F κ w ell source ∧
      ∀ X : MDDHChallenge F κ 2 3 1,
        evalCircuit A (encodeOrderWidthChallenge source X) =
          encodeOrderWidthChallenge source (widthTransport X (fairWidthMatrix F κ X.desc tape)) := by
  cases source with
  | some s =>
    obtain ⟨A, hA, hEval⟩ := singleWidth_exists (F := F) (κ := κ) s tape
    refine ⟨A, circuitSize_le_of_gateCount A (hA.trans ?_), hEval⟩
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3 ≤ 6))) (by decide)
  | none =>
    obtain ⟨A, hA, hEvalA⟩ := singleWidth_exists (F := F) (κ := κ) .one tape
    obtain ⟨B, hB, hEvalB⟩ := singleWidth_exists (F := F) (κ := κ) .two tape
    let A' := A.mapInputs (columnSourceIndex F κ 3 .one)
    let B' := B.mapInputs (columnSourceIndex F κ 3 .two)
    let M := (A'.append B').comapOutputs (joinColumnIndex F κ w)
    refine ⟨M, circuitSize_le_of_gateCount M ?_, fun X => ?_⟩
    · have hSz : M.size = A.size + B.size := by simp [M, A', B']
      rw [hSz]
      exact (Nat.add_le_add hA hB).trans_eq (by ring)
    · change evalCircuit M (encodeBilateralChallenge F κ 2 3 1 X) = _
      simp only [M, A', B', evalCircuit, Circuit.eval_comapOutputs, Circuit.eval_append,
        Circuit.eval_mapInputs, columnSourceIndex_eval]
      change bitsAppend (evalCircuit A (encodeMDDHChallenge F κ .one 2 3 1 X))
        (evalCircuit B (encodeMDDHChallenge F κ .two 2 3 1 X)) ∘ joinColumnIndex F κ w = _
      rw [hEvalA, hEvalB]
      exact joinColumnIndex_eval _ _ _ _

end Obfuscation.FE1

end
