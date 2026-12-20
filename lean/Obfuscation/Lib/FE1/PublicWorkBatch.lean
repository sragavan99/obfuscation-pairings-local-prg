module

public import Obfuscation.Lib.FE1.PublicWorkNetwork
import Mathlib.Algebra.BigOperators.Fin

/-!
Outside Lean: Mathlib's `Fin.sum_univ_castSucc`, Lean's `Fin.append_left`,
`Fin.append_right`, and `List.ofFn_succ'`.
This file checks a batch of independent local jobs reading previously named
registers and retaining each output for later phases. It identifies the raw
steps and charges each local circuit's gates and incoming wires once.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Circuits

namespace Network

/-- Register width after appending a batch of output blocks of the same width. -/
def batchWidth (n o : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => batchWidth n o k + o

theorem batchWidth_eq (n o k : ℕ) : batchWidth n o k = n + k * o := by
  induction k with
  | zero => simp [batchWidth]
  | succ k ih => simp only [batchWidth, ih, Nat.succ_mul, Nat.add_assoc]

theorem le_batchWidth (n o k : ℕ) : n ≤ batchWidth n o k := by
  rw [batchWidth_eq]
  exact Nat.le_add_right _ _

/-- Embed an existing register at the beginning of a batch. -/
def batchInputWire {n o k : ℕ} (i : Fin n) : Fin (batchWidth n o k) :=
  i.castLE (le_batchWidth n o k)

/-- Select bit `j` of the output of job `i` in a batch. -/
def batchOutputWire {n o k : ℕ} (i : Fin k) (j : Fin o) : Fin (batchWidth n o k) :=
  ⟨n + i.val * o + j.val, by
    rw [batchWidth_eq]
    have ho : (i.val + 1) * o ≤ k * o := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.succ_mul] at ho
    omega⟩

@[simp] theorem val_batchInputWire {n o k : ℕ} (i : Fin n) : (batchInputWire (o := o) (k := k) i).val = i.val := rfl

@[simp] theorem val_batchOutputWire {n o k : ℕ} (i : Fin k) (j : Fin o) :
    (batchOutputWire (n := n) i j).val = n + i.val * o + j.val := rfl

namespace Step

/-- A widened register context preserves the referenced indices of a local job. -/
def widen {n m o : ℕ} (h : n ≤ m) (S : Step n o) : Step m o :=
  ⟨S.inputs, fun i => (S.wires i).castLE h, S.circuit⟩

@[simp] theorem raw_widen {n m o : ℕ} (h : n ≤ m) (S : Step n o) : (widen h S).raw = S.raw := rfl

end Step

variable {inputs n o : ℕ} (N : Network inputs n)

/-- Append all the jobs in `Fin` order. Their inputs refer to the starting registers. -/
def batch : (k : ℕ) → (Fin k → Step n o) → Network inputs (batchWidth n o k)
  | 0, _ => N
  | k + 1, jobs => .extend (batch k (fun i => jobs i.castSucc))
    (Step.widen (le_batchWidth n o k) (jobs (Fin.last k)))

theorem registers_batchInput (k : ℕ) (jobs : Fin k → Step n o) (x : def_bits inputs) (i : Fin n) :
    (N.batch k jobs).registers x (batchInputWire (o := o) (k := k) i) = N.registers x i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : batchInputWire (o := o) (k := k + 1) i =
        Fin.castAdd o (batchInputWire (o := o) (k := k) i) := Fin.ext rfl
    rw [eq]
    simp only [batch, registers, bitsAppend, Fin.append_left]
    exact ih _

theorem registers_batchOutput (k : ℕ) (jobs : Fin k → Step n o) (x : def_bits inputs)
    (i : Fin k) (j : Fin o) : (N.batch k jobs).registers x (batchOutputWire i j) =
      evalCircuit (jobs i).circuit (N.registers x ∘ (jobs i).wires) j := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have eq : batchOutputWire (n := n) (Fin.last k) j = Fin.natAdd (batchWidth n o k) j := by
        apply Fin.ext
        rw [val_batchOutputWire, Fin.val_natAdd, Fin.val_last, batchWidth_eq]
      rw [eq]
      simp only [batch, registers, bitsAppend, Fin.append_right, Step.widen]
      apply congrFun (congrArg (evalCircuit (jobs (Fin.last k)).circuit) ?_) j
      funext t
      exact N.registers_batchInput k (fun i => jobs i.castSucc) x ((jobs (Fin.last k)).wires t)
    · have eq : batchOutputWire (n := n) i.castSucc j = Fin.castAdd o (batchOutputWire (n := n) i j) := Fin.ext rfl
      rw [eq]
      simp only [batch, registers, bitsAppend, Fin.append_left]
      exact ih _ i

theorem gateCost_batch (k : ℕ) (jobs : Fin k → Step n o) :
    (N.batch k jobs).gateCost = N.gateCost + ∑ i, circuitGateCost (jobs i).circuit := by
  induction k with
  | zero => simp only [batch, Fin.sum_univ_zero, Nat.add_zero]
            rfl
  | succ k ih =>
    simp only [batch, gateCost, Step.widen, ih, Fin.sum_univ_castSucc, Nat.add_assoc]

theorem rawSteps_batch (k : ℕ) (jobs : Fin k → Step n o) :
    (N.batch k jobs).rawSteps = N.rawSteps ++ List.ofFn (fun i => (jobs i).raw) := by
  induction k with
  | zero =>
    simp only [batch, List.ofFn_zero, List.append_nil]
    rfl
  | succ k ih =>
    change (N.batch k (fun i => jobs i.castSucc)).rawSteps ++
      [(Step.widen (le_batchWidth n o k) (jobs (Fin.last k))).raw] = _
    rw [ih, Step.raw_widen, List.ofFn_succ', List.append_assoc, List.concat_eq_append]

end Network

end Obfuscation.FE1.PublicWorkNetwork

end
