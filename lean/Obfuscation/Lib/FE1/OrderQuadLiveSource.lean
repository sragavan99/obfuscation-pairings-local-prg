module

public import Obfuscation.Lib.FE1.OrderQuadFairValues
public import Obfuscation.Lib.FE1.OrderQuadAuxSizes
import Obfuscation.Lib.FE1.OrderRootInput
import Obfuscation.Lib.FE1.SelectiveScalarWord

/-!
Checks the description projection, fixed advice, and the bracketed root matrix
for the native quadratic auxiliary circuits.
Outside Lean: Lean's `Function.update_self` and `Function.update_of_ne`, and
Mathlib's `finProdFinEquiv`, `Fintype.card_prod`, and `Fintype.card_fin`, and
cslib-frontier's `BitString.toNat_equivBitVec_eq_equivFin`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Sharing ExpGarbling

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

/-- Insert the challenge description at the active level. -/
abbrev withActiveGroup (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) : SetupPlan C I o :=
  { S with groups := Function.update S.groups t d }

/-- The quadratic auxiliary circuit receives every description on input wires. -/
def nativeQuadSource (t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I)) :
    def_bits (C.levels * C.pairing.descriptionLength (C.groupIndex I)) :=
  quadEncodeVector (C.pairing.encodeDesc (C.groupIndex I)) (S.withActiveGroup t d).groups

/-- Each description is read by its public level coordinate. -/
def nativeQuadProcessor (t j : Fin C.levels) :
    QuadProcessor C.pairing (C.groupIndex I) (S.nativeQuadSource t) where
  desc d := (S.withActiveGroup t d).groups j
  readDesc := (QuadComputes.project fun i => finProdFinEquiv (j, i)).eq_output fun d => by
    funext i
    simp only [nativeQuadSource, quadEncodeVector, Equiv.symm_apply_apply]

/-- The full vector of descriptions can be compiled from the one challenged word. -/
theorem nativeQuadSource_computes (t : Fin C.levels) :
    QuadComputes (C.pairing.encodeDesc (C.groupIndex I)) (S.nativeQuadSource t)
      (C.levels * C.pairing.descriptionLength (C.groupIndex I)) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let inputs := F.encodeDesc κ
  let words (j : Fin C.levels) (d : F.Desc κ) := F.encodeDesc κ ((S.withActiveGroup t d).groups j)
  have h (j : Fin C.levels) : QuadComputes inputs (words j) (F.descriptionLength κ) := by
    by_cases hj : j = t
    · subst j
      exact ((QuadComputes.project (src := inputs) id).eq_output (f' := words t) (fun d => by
        simp only [words, Function.update_self, id_eq, inputs])).budget (Nat.zero_le _)
    · exact (QuadComputes.const (src := inputs) (F.encodeDesc κ (S.groups j))).eq_output fun d => by
        simp only [words, Function.update_of_ne hj]
  simpa only [Fintype.card_fin] using (QuadComputes.family_uniform words finProdFinEquiv.symm h).eq_output
    (f' := S.nativeQuadSource t) (fun _ => rfl)

variable (t : Fin C.levels) (msg : def_bits I.messageWidth)
variable (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
variable (coin : S.OrderQuadFairCoins)

/-- The fair native state with the one live description. -/
abbrev nativeQuadHonest (d : C.pairing.Desc (C.groupIndex I)) :
    OrderHonestState (S.withActiveGroup t d) :=
  (S.withActiveGroup t d).honestStateOnFairDraws msg fit coin

theorem nativeQuadTail (d : C.pairing.Desc (C.groupIndex I)) :
    (S.nativeQuadHonest t msg fit coin d).setupTail = (S.honestStateOnFairDraws msg fit coin).setupTail := by
  simp only [nativeQuadHonest, honestStateOnFairDraws, honestStateFromPrefix]

theorem nativeQuadTape (d : C.pairing.Desc (C.groupIndex I)) :
    (S.nativeQuadHonest t msg fit coin d).encryption.tape = (S.honestStateOnFairDraws msg fit coin).encryption.tape := by
  simp only [nativeQuadHonest, honestStateOnFairDraws, honestStateFromPrefix]

private theorem nativeQuadShares (d : C.pairing.Desc (C.groupIndex I)) :
    (S.nativeQuadHonest t msg fit coin d).encryption.inputShares =
      (S.honestStateOnFairDraws msg fit coin).encryption.inputShares := by
  simp only [nativeQuadHonest, honestStateOnFairDraws, honestStateFromPrefix]

/-- Coin tape is fixed before the challenge and only the fields that interpret it change. -/
theorem nativeQuadReadPointer (p : BitPointer) :
    QuadComputes (S.nativeQuadSource t)
      (fun d (_ : Fin 1) => (S.nativeQuadHonest t msg fit coin d).encryption.readPointer p) S.nativeQuadReadCost := by
  let base := S.honestStateOnFairDraws msg fit coin
  let K := S.nativeQuadProcessor t
  let H := S.nativeQuadHonest t msg fit coin
  let plans := S.withActiveGroup t
  let look := base.encryption.selectorAt
  have hLook (d : C.pairing.Desc (C.groupIndex I)) (node : ℕ) : (H d).encryption.selectorAt node = look node := by
    have hInstructions : (H d).encryption.pk.instructions = S.plan.instructions :=
      congrArg PublicKey.instructions (H d).publicKey_eq
    have hBase : base.encryption.pk.instructions = S.plan.instructions :=
      congrArg PublicKey.instructions base.publicKey_eq
    unfold look EncryptionState.selectorAt
    rw [hInstructions, hBase]
  have hTape (d : C.pairing.Desc (C.groupIndex I)) : (H d).encryption.tape = base.encryption.tape := by
    simp only [H, base, honestStateOnFairDraws, honestStateFromPrefix]
  have hSeed (d : C.pairing.Desc (C.groupIndex I)) : (H d).encryption.seeds = base.encryption.seeds := by
    simp only [H, base, honestStateOnFairDraws, honestStateFromPrefix, issue]
  have hGroup (d : C.pairing.Desc (C.groupIndex I)) (j : Fin C.levels) :
      (K j).desc d = (plans d).groups j := rfl
  exact OrderHonestState.nativePointer_computes (src := S.nativeQuadSource t) plans H K look base.encryption.tape
    hGroup hLook hTape base.encryption.seeds hSeed p

/-- The incoming advice for any level through the active one is fixed by the earlier source. -/
def nativeQuadAdvice (j : Fin C.levels) (node : SelectionInstructions) :
    SelectorHonestAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node :=
  (InstructionList.previousLevel j).elim
    ((S.honestStateOnFairDraws msg fit coin).selectorHonestAdvice j j node)
    (fun old => (S.honestStateOnFairDraws msg fit coin).selectorHonestAdvice old j node)

theorem nativeQuadAdvice_eq (j : Fin C.levels) (hj : j ≤ t)
    (d : C.pairing.Desc (C.groupIndex I)) (old : Fin C.levels) (previous : InstructionList.previousLevel j = some old)
    (node : SelectionInstructions) :
    (S.nativeQuadHonest t msg fit coin d).selectorHonestAdvice old j node = S.nativeQuadAdvice msg fit coin j node := by
  have hBefore : old < t := (show old < j from by
    change old.val < j.val
    rw [← InstructionList.previousLevel_succ previous]
    exact Nat.lt_succ_self _).trans_le hj
  rw [(S.nativeQuadHonest t msg fit coin d).selectorHonestAdvice_onRaw old j node,
    S.nativeQuadTail t msg fit coin d, S.nativeQuadTape t msg fit coin d]
  simp only [nativeQuadAdvice, previous, Option.elim_some, OrderHonestState.selectorHonestAdvice_onRaw]
  change S.orderHonestAdviceAt old (Function.update S.groups t d old) _ _ node = _
  rw [Function.update_of_ne (ne_of_lt hBefore)]

set_option maxHeartbeats 700000 in
/-- The two native input lists through the active level are bounded computations. -/
theorem nativeQuadInputs (j : Fin C.levels) (hj : j ≤ t) (correct : S.plan.InstructionsCorrect) :
    let H := S.nativeQuadHonest t msg fit coin
    let K := S.nativeQuadProcessor t j
    let cap := OrderHonestState.quadInputEntryGates S j S.nativeQuadReadCost
    (∀ i : Fin (S.plan.firstWidth j), K.ScalarComputes (fun d => ((H d).quadData j).z₁ i) cap) ∧
      ∀ i : Fin (S.plan.secondWidth j), K.ScalarComputes (fun d => ((H d).quadData j).z₂ i) cap := by
  let K := S.nativeQuadProcessor t
  let H := S.nativeQuadHonest t msg fit coin
  let tape := S.nativeQuadReadPointer t msg fit coin
  let advice := S.nativeQuadAdvice msg fit coin j
  have hAdvice (d : C.pairing.Desc (C.groupIndex I)) (old : Fin C.levels)
      (previous : InstructionList.previousLevel j = some old)
      (node : SelectionInstructions) (_ : node ∈ (S.plan.instructions.levels old).selectors) :=
    S.nativeQuadAdvice_eq t msg fit coin j hj d old previous node
  exact ⟨OrderHonestState.quadLeft_computes S K H j tape
      (S.honestStateOnFairDraws msg fit coin).encryption.inputShares (S.nativeQuadShares t msg fit coin)
      advice hAdvice correct,
    OrderHonestState.quadRight_computes S K H j tape advice hAdvice correct⟩

set_option maxHeartbeats 700000 in
/-- Bracket the fixed raw root matrix under the live root description. -/
theorem nativeQuadMatrix :
    QuadComputes (S.nativeQuadSource t) (fun d => (S.nativeQuadHonest t msg fit coin d).encryption.powerB)
      (2 * wB (C.scalarTapeWidth I) * (quadOrderTapeGateCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I) +
        2 * quadProcessorUnit C.pairing (C.groupIndex I))) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  let H := S.nativeQuadHonest t msg fit coin
  let K := S.nativeQuadProcessor t ⟨0, S.hk⟩
  let cap := quadOrderTapeGateCost F κ ell + 2 * quadProcessorUnit F κ
  let raw := (S.honestStateOnFairDraws msg fit coin).encryption.rawB
  let words (p : Fin 2 × Fin (wB ell)) : C.pairing.Desc (C.groupIndex I) → def_bits (F.elementLength .two κ) :=
    fun d => F.encode .two κ (K.desc d) (bracketElement F .two κ (K.desc d) (matrixB raw p.1 p.2))
  have h (p : Fin 2 × Fin (wB ell)) : QuadComputes (S.nativeQuadSource t) (words p) cap := by
    let read : def_bits ell := fun k => raw (rawBBitIndex p.1 p.2 k)
    refine (K.bracket .two (K.scalarWord (QuadComputes.const read))).eq_output ?_
    intro d
    simp only [words, modPDraw, matrixB, wordValue, wordVector, read,
      Cslib.BitString.toNat_equivBitVec_eq_equivFin]
    rfl
  have hw := QuadComputes.family_uniform words
    (fun j : Fin (groupMatrixLength F κ .two 2 (wB ell)) =>
      (finProdFinEquiv.symm (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2)) h
  simpa only [Fintype.card_prod, Fintype.card_fin] using hw.eq_output
    (f' := fun d => (H d).encryption.powerB) fun d => by
    have hRaw : (H d).encryption.rawB = raw := by
      simp only [H, raw, honestStateOnFairDraws, honestStateFromPrefix]
    rw [(H d).powerB_eq_sentB, hRaw]
    rfl

end Obfuscation.FE1.SetupPlan
