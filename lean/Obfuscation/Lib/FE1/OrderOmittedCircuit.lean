module

public import Obfuscation.Lib.FE1.OrderOmittedProducts
public import Obfuscation.Lib.FE1.OrderPointerCircuit
import Obfuscation.Lib.FE1.OrderRootColumns
import Obfuscation.Lib.FE1.InstructionCandidates

/-!
Checks field circuits for Boolean products and native dense private sums.
Outside Lean: Mathlib's `Int.cast_sum`, `Int.cast_one`, and `Int.cast_zero` and Lean's conditional branch laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {α : Type} {n κ : ℕ} {F : def_pairing} {src : α → def_bits n}

namespace SelectorPointerCircuit

/-- Conjunction followed by a field-valued Boolean selection. -/
def bitProductScalarCost (F : def_pairing) (κ degree readCost : ℕ) : ℕ :=
  degree * (readCost + 4) + 1 + quadProcessorUnit F κ + 4 * F.scalarLength κ

/-- Compute the field value of a product using live pointer bits. -/
theorem bitProductScalar (K : QuadProcessor F κ src) (p : BitProduct) (read : α → PointerRead)
    {readCost degree : ℕ} (hDegree : p.pointers.length ≤ degree)
    (hRead : ∀ q ∈ p.pointers, QuadComputes src (fun x (_ : Fin 1) => read x q) readCost) :
    K.ScalarComputes (fun x => selectorBitValue (p.value (read x)))
      (bitProductScalarCost F κ degree readCost) := by
  have hb := bitProduct p read readCost hRead
  have hm := hb.mux K.scalarOne K.scalarZero
  apply (hm.eq_output ?_).budget
  · simp only [bitProductScalarCost, Nat.add_zero]
    gcongr
  · intro x
    cases hb : p.value (read x) <;> simp [selectorBitValue, hb]

end SelectorPointerCircuit

namespace ProbeSum

/-- Gate allowance for summing the declared number of products in the scalar field. -/
def scalarCost (F : def_pairing) (κ terms degree readCost : ℕ) : ℕ :=
  terms * (SelectorPointerCircuit.bitProductScalarCost F κ degree readCost + quadProcessorUnit F κ)

/-- The finite sum of individually bounded Boolean products computes a native integer modulo the live order. -/
theorem scalarComputes (K : QuadProcessor F κ src) {candidates : List BitPointer}
    {terms degree readCost : ℕ} {f : PointerRead → ℤ} (h : ProbeSum candidates terms degree f)
    (read : α → PointerRead)
    (hRead : ∀ q ∈ candidates, QuadComputes src (fun x (_ : Fin 1) => read x q) readCost) :
    K.ScalarComputes (fun x => (f (read x) : K.Scalar x)) (scalarCost F κ terms degree readCost) := by
  obtain ⟨ι, inst, hι, p, hMem, hDegree, hValue⟩ := h
  let := inst
  have hTerm (i : ι) : K.ScalarComputes (fun x => selectorBitValue ((p i).value (read x)))
      (SelectorPointerCircuit.bitProductScalarCost F κ degree readCost) :=
    SelectorPointerCircuit.bitProductScalar K (p i) read (hDegree i) fun q hq => hRead q (hMem i q hq)
  apply ((K.scalarSum hTerm).budget (Nat.mul_le_mul_right _ hι)).eq_output
  intro x
  congr 1
  change (∑ i, selectorBitValue ((p i).value (read x))) = (f (read x) : K.Scalar x)
  rw [hValue, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases (p i).value (read x) <;> simp [selectorBitValue]

end ProbeSum

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- A fixed public recipe can be computed in a field whose description is read from the challenge. -/
theorem privateSums_computes (K : QuadProcessor C.pairing (C.groupIndex I) src)
    (plan : PublicPlan C I) (plans : α → SetupPlan C I o)
    (states : (x : α) → OrderHonestState (plans x))
    (hPlan : ∀ x, (plans x).plan = plan) (t : Fin C.levels) (i : ℕ)
    (index : (x : α) → Fin ((plans x).plan.secondWidth t)) (hIndex : ∀ x, (index x).val = i)
    {terms readCost : ℕ} (positive : 1 ≤ terms)
    (size : ∀ ν : Step C.levels, plan.descent.schedule.r (C.matrixSide I) ν ≤ terms)
    (hRead : ∀ q, QuadComputes src (fun x (_ : Fin 1) => (states x).encryption.readPointer q) readCost) :
    K.ScalarComputes (fun x => ((states x).privateSums t (index x) : K.Scalar x))
      (ProbeSum.scalarCost C.pairing (C.groupIndex I) terms (4 * (C.levels + 1) ^ 2) readCost) := by
  let D := plan.descent
  let literals : RootLiterals C.levels (C.matrixSide I) (C.nativeLength I)
      (rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
        (C.formulaBound I) C.generator.arity) := rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  let seeds := seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)
  have hLiterals : ∀ r q a j, literals r q a j ∈ seeds :=
    fun r q a j => rootLiterals_mem_seedPointers (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I) C.generator.arity (C.nativeLength I) r q a j
  let evaluate (x : α) (A : C.Plan I) (j : ℕ) : ℤ :=
    let read := (states x).encryption.readPointer
    let arrays := rootArrays (arity := C.generator.arity) (states x).encryption.seeds
    let forest := A.numericalForest (A.probeWeights read) arrays
    if h : j < A.rawSecondCount t.val then A.numericalSecond arrays forest t.val true ⟨j, h⟩ else 0
  have hValue (x : α) : (states x).privateSums t (index x) = evaluate x D i := by
    change evaluate x (plans x).plan.descent (index x).val = evaluate x D i
    rw [hIndex x]
    exact congrArg (fun A => evaluate x A i) (congrArg PublicPlan.descent (hPlan x))
  by_cases hi : i < D.rawSecondCount t.val
  · have hs := D.numericalSecond_probeSum literals seeds hLiterals t.val ⟨i, hi⟩ terms positive size
    refine (hs.scalarComputes K (fun x => (states x).encryption.readPointer) (fun q _ => hRead q)).eq_output ?_
    intro x
    congr 1
    dsimp only
    rw [hValue x]
    simp only [evaluate, dite_eq_left hi]
    have hArrays : DescentPlan.probeArrays literals (states x).encryption.readPointer =
        rootArrays (states x).encryption.seeds := (states x).rootProbeArrays
    rw [hArrays]
  · refine (K.scalarZero.budget (Nat.zero_le _)).eq_output ?_
    intro x
    congr 1
    dsimp only
    rw [hValue x]
    simp only [evaluate, dite_eq_right hi, Int.cast_zero]

end OrderHonestState

end Obfuscation.FE1
