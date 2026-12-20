module

public import Obfuscation.Lib.FE1.PublicWorkProduct
public import Obfuscation.Lib.FE1.PublicWorkBatch
import Obfuscation.Statements.def_instruction_list
import Obfuscation.Lib.FE1.PublicWorkSizes

/-!
Outside Lean: Lean's `Fin.addCases`, array and list indexing,
and Mathlib's finite sums and `ZMod.val_zero`.
Checks the base product jobs for one public instruction level, root
input-share multiplication, and use of previously produced selector
entries as the other scalar list coordinates.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits

variable {C : Configuration} {I : Instance}

def zeroProduct : BitProduct := ⟨false, []⟩

private theorem zeroProduct_value (read : BitPointer → Bool) : zeroProduct.value read = false := rfl

private theorem scalarWord_zero_apply {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)
    (b : Fin (F.scalarLength κ)) : scalarWord (0 : G.Scalar) b = false := by
  simp [scalarWord, pairingNatWord]

def baseFirstJobs (pk : PublicKey C I) (t : Fin C.levels) : ℕ :=
  if t.val = 0 then pk.instructions.firstWidth (C := C) (I := I) t else (pk.instructions.levels t).first.size

def baseSecondJobs (pk : PublicKey C I) (t : Fin C.levels) : ℕ :=
  (pk.instructions.levels t).second.size

abbrev baseJobCount (pk : PublicKey C I) (t : Fin C.levels) : ℕ :=
  baseFirstJobs pk t + baseSecondJobs pk t

structure ProductInput (C : Configuration) (I : Instance) (n : ℕ) where
  off : Fin n
  on : Fin n
  pointer : BitPointer → PointerWire n
  share : Fin (C.shares I) → Fin (C.extendedWidth I) → Fin n

def rootFactor {n : ℕ} (A : ProductInput C I n) (block : ℕ) : Fin n :=
  if block = 0 then A.on
  else (rootInputPointer (C.shares I) (C.extendedWidth I) block).elim A.off (fun p => A.share p.1 p.2)

def firstJobData (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (A : ProductInput C I n) (j : ℕ) : BitProduct × Fin n :=
  let base := (pk.instructions.levels t).first
  if t.val = 0 then
    let width := max 3 base.size
    (base[j % width]?.getD zeroProduct, rootFactor A (j / width))
  else (base[j]?.getD zeroProduct, A.on)

def secondJobData (pk : PublicKey C I) (t : Fin C.levels) (j : ℕ) : BitProduct :=
  ((pk.instructions.levels t).second[j]?.join).getD zeroProduct

def productJobAt (Q : ProductCircuits) (R : ScalarFamily)
    (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (A : ProductInput C I n) (j : Fin (baseJobCount pk t)) :
    Step n (C.pairing.scalarLength (C.groupIndex I)) :=
  Fin.addCases (fun i =>
    let data := firstJobData pk t A i.val
    scalarProductJob Q R (pk.quad t).group A.off A.on data.2 A.pointer data.1)
    (fun i => scalarProductJob Q R (pk.quad t).group A.off A.on A.on A.pointer (secondJobData pk t i.val)) j

def levelProducts (Q : ProductCircuits) (R : ScalarFamily) (pk : PublicKey C I)
    (t : Fin C.levels) {input n : ℕ} (A : ProductInput C I n) (N : Network input n) :
    Network input (Network.batchWidth n (C.pairing.scalarLength (C.groupIndex I)) (baseJobCount pk t)) :=
  N.batch _ (productJobAt Q R pk t A)

abbrev ScalarRefs (C : Configuration) (I : Instance) (n : ℕ) :=
  Fin (C.pairing.scalarLength (C.groupIndex I)) → Fin n

def firstScalarRefs (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (off : Fin n) (extras : List (ScalarRefs C I n))
    (j : Fin (pk.instructions.firstWidth (C := C) (I := I) t)) :
    ScalarRefs C I (Network.batchWidth n (C.pairing.scalarLength (C.groupIndex I)) (baseJobCount pk t)) :=
  if h : j.val < baseFirstJobs pk t then
    Network.batchOutputWire (Fin.castAdd (baseSecondJobs pk t) ⟨j.val, h⟩)
  else
    fun b => Network.batchInputWire ((extras.getD (j.val - (pk.instructions.levels t).first.size)
      (fun _ => off)) b)

def secondScalarRefs (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (off : Fin n) (extras : List (ScalarRefs C I n))
    (j : Fin (pk.instructions.secondWidth (C := C) (I := I) t)) :
    ScalarRefs C I (Network.batchWidth n (C.pairing.scalarLength (C.groupIndex I)) (baseJobCount pk t)) :=
  if h : j.val < baseSecondJobs pk t then
    Network.batchOutputWire (Fin.natAdd (baseFirstJobs pk t) ⟨j.val, h⟩)
  else
    fun b => Network.batchInputWire ((extras.getD (j.val - (pk.instructions.levels t).second.size)
      (fun _ => off)) b)

/-- All the parameters read by the base product jobs have a register witness. -/
structure ProductInput.Reads {n : ℕ} (A : ProductInput C I n)
    (r : def_bits n) (E : EncryptionState C I) : Prop where
  off : r A.off = false
  on : r A.on = true
  pointer (p : BitPointer) : (r (A.pointer p).1 == (A.pointer p).2) = E.readPointer p
  share (s : Fin (C.shares I)) (i : Fin (C.extendedWidth I)) :
    r (A.share s i) = decide (E.inputShares s i = 1)

theorem eval_rootFactor {n : ℕ} (A : ProductInput C I n) (r : def_bits n)
    (E : EncryptionState C I) (h : A.Reads r E) (block : ℕ) :
    r (rootFactor A block) =
      if block = 0 then true else (rootInputPointer (C.shares I) (C.extendedWidth I) block).elim false
        (fun p => decide (E.inputShares p.1 p.2 = 1)) := by
  unfold rootFactor
  split
  · exact h.on
  · cases rootInputPointer (C.shares I) (C.extendedWidth I) block with
    | none => exact h.off
    | some p => exact h.share p.1 p.2

private theorem incoming_root_empty (E : EncryptionState C I) (t : Fin C.levels) (ht : t.val = 0) :
    E.incoming t = ([], []) := by
  simp [EncryptionState.incoming, InstructionList.previousLevel, ht]

private theorem firstList_base (E : EncryptionState C I) (t : Fin C.levels) {n : ℕ}
    (A : ProductInput C I n) (r : def_bits n) (hRead : A.Reads r E)
    (j : Fin (E.pk.instructions.firstWidth (C := C) (I := I) t)) (hj : j.val < baseFirstJobs E.pk t) :
    let data := firstJobData E.pk t A j.val
    (if r data.2 && data.1.value E.readPointer then (1 : (E.pk.quad t).group.Scalar) else 0) =
      E.firstList t (E.incoming t).1.toArray j := by
  by_cases ht : t.val = 0
  · simp only [firstJobData, ht, ite_true, eval_rootFactor A r E hRead,
      EncryptionState.firstList, incoming_root_empty E t ht]
    have atPos :
        (if (((E.pk.instructions.levels t).first[j.val % max 3 (E.pk.instructions.levels t).first.size]?).getD
          zeroProduct).value E.readPointer then (1 : (E.pk.quad t).group.Scalar) else 0) =
        (match (E.pk.instructions.levels t).first[j.val % max 3 (E.pk.instructions.levels t).first.size]? with
        | some p => if p.value E.readPointer then 1 else 0
        | none => 0) := by
      cases (E.pk.instructions.levels t).first[j.val % max 3 (E.pk.instructions.levels t).first.size]? <;>
        simp only [Option.getD_none, Option.getD_some, zeroProduct_value, Bool.false_eq_true, ite_false]
    split
    · rw [Bool.true_and]
      exact atPos
    · cases hp : rootInputPointer (C.shares I) (C.extendedWidth I)
          (j.val / max 3 (E.pk.instructions.levels t).first.size) with
      | none => simp
      | some p =>
        by_cases h : E.inputShares p.1 p.2 = 1
        · simp only [Option.elim_some, h, decide_true, Bool.true_and, ite_true]
          exact atPos
        · simp [h]
  · have hSize : j.val < (E.pk.instructions.levels t).first.size := by simpa only [baseFirstJobs, ht, ite_false] using hj
    simp only [firstJobData, ht, ite_false, hRead.on, Bool.true_and, EncryptionState.firstList,
      Array.getElem?_eq_getElem hSize, Option.getD_some]

private theorem secondList_base (E : EncryptionState C I) (t : Fin C.levels)
    (j : Fin (E.pk.instructions.secondWidth (C := C) (I := I) t)) (hj : j.val < baseSecondJobs E.pk t) :
    (if (secondJobData E.pk t j.val).value E.readPointer then (1 : (E.pk.quad t).group.Scalar) else 0) =
      (E.secondList t (E.incoming t).2.toArray j).getD 0 := by
  have hSize : j.val < (E.pk.instructions.levels t).second.size := hj
  simp only [secondJobData, EncryptionState.secondList, Array.getElem?_eq_getElem hSize, Option.join_some]
  cases (E.pk.instructions.levels t).second[j.val] <;> simp [zeroProduct_value]

private theorem read_firstExtras (E : EncryptionState C I) (t : Fin C.levels)
    (j : Fin (E.pk.instructions.firstWidth (C := C) (I := I) t))
    (hj : ¬j.val < baseFirstJobs E.pk t) :
    E.firstList t (E.incoming t).1.toArray j =
      (E.incoming t).1[j.val - (E.pk.instructions.levels t).first.size]?.getD 0 := by
  have hnonroot : ¬ t.val = 0 := fun h => hj (by simpa only [baseFirstJobs, h, ite_true] using j.isLt)
  have hSize : ¬j.val < (E.pk.instructions.levels t).first.size := by
    simpa only [baseFirstJobs, hnonroot, ite_false] using hj
  simp only [EncryptionState.firstList, hnonroot, ite_false, Array.getElem?_eq_none (Nat.le_of_not_gt hSize),
    List.getElem?_toArray]

private theorem read_secondExtras (E : EncryptionState C I) (t : Fin C.levels)
    (j : Fin (E.pk.instructions.secondWidth (C := C) (I := I) t))
    (hj : ¬j.val < baseSecondJobs E.pk t) :
    (E.secondList t (E.incoming t).2.toArray j).getD 0 =
      (E.incoming t).2[j.val - (E.pk.instructions.levels t).second.size]?.getD 0 := by
  have hSize : ¬j.val < (E.pk.instructions.levels t).second.size := hj
  simp only [EncryptionState.secondList, Array.getElem?_eq_none (Nat.le_of_not_gt hSize),
    List.getElem?_toArray, Option.getD_some]

theorem registers_firstScalarRefs (Q : ProductCircuits) (R : ScalarFamily)
    (E : EncryptionState C I) (t : Fin C.levels) {input n : ℕ} (A : ProductInput C I n)
    (N : Network input n) (x : def_bits input) (h : A.Reads (N.registers x) E)
    (hR : ∀ y : def_bits 1, evalCircuit (R (powerBParameters (E.pk.quad t).group 1)) y =
      pairingNatWord _ ((BitString.equivFin 1 y).val % (E.pk.quad t).group.order))
    (extras : List (ScalarRefs C I n)) (hExtra : ∀ i b,
      N.registers x ((extras.getD i (fun _ => A.off)) b) =
        scalarWord ((E.incoming t).1[i]?.getD 0) b)
    (j : Fin (E.pk.instructions.firstWidth (C := C) (I := I) t))
    (b : Fin (C.pairing.scalarLength (C.groupIndex I))) :
    (levelProducts Q R E.pk t A N).registers x (firstScalarRefs E.pk t A.off extras j b) =
      scalarWord (E.firstList t (E.incoming t).1.toArray j) b := by
  unfold firstScalarRefs levelProducts
  split
  · rename_i hj
    rw [Network.registers_batchOutput]
    change (productJobAt Q R E.pk t A (Fin.castAdd (baseSecondJobs E.pk t) ⟨j.val, hj⟩)).evaluate _ b = _
    simp only [productJobAt, Fin.addCases_left]
    rw [eval_scalarProductJob Q R _ _ _ _ _ _ _ h.off h.on E.readPointer (fun p _ => h.pointer p) hR]
    rw [firstList_base E t A _ h j hj]
  · rename_i hj
    rw [Network.registers_batchInput, hExtra, read_firstExtras E t j hj]

theorem registers_secondScalarRefs (Q : ProductCircuits) (R : ScalarFamily)
    (E : EncryptionState C I) (t : Fin C.levels) {input n : ℕ} (A : ProductInput C I n)
    (N : Network input n) (x : def_bits input) (h : A.Reads (N.registers x) E)
    (hR : ∀ y : def_bits 1, evalCircuit (R (powerBParameters (E.pk.quad t).group 1)) y =
      pairingNatWord _ ((BitString.equivFin 1 y).val % (E.pk.quad t).group.order))
    (extras : List (ScalarRefs C I n)) (hExtra : ∀ i b,
      N.registers x ((extras.getD i (fun _ => A.off)) b) =
        scalarWord ((E.incoming t).2[i]?.getD 0) b)
    (j : Fin (E.pk.instructions.secondWidth (C := C) (I := I) t))
    (b : Fin (C.pairing.scalarLength (C.groupIndex I))) :
    (levelProducts Q R E.pk t A N).registers x (secondScalarRefs E.pk t A.off extras j b) =
      scalarWord ((E.secondList t (E.incoming t).2.toArray j).getD 0) b := by
  unfold secondScalarRefs levelProducts
  split
  · rename_i hj
    rw [Network.registers_batchOutput]
    change (productJobAt Q R E.pk t A (Fin.natAdd (baseFirstJobs E.pk t) ⟨j.val, hj⟩)).evaluate _ b = _
    simp only [productJobAt, Fin.addCases_right]
    rw [eval_scalarProductJob Q R _ _ _ _ _ _ _ h.off h.on E.readPointer (fun p _ => h.pointer p) hR,
      h.on, Bool.true_and]
    rw [secondList_base E t j hj]
  · rename_i hj
    rw [Network.registers_batchInput, hExtra, read_secondExtras E t j hj]

end Obfuscation.FE1.PublicWorkNetwork

end
