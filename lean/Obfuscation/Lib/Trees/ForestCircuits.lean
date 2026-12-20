module

public import Obfuscation.Defs.Trees.TapeTree
public import Obfuscation.Lib.Size.Combinators
public import Mathlib.Algebra.Ring.GeomSum

/-!
Outside Lean: CslibFrontier.Computability.Circuit.Replication (`Circuit.parallelFamily`,
`Circuit.eval_parallelFamily_apply`, `Circuit.cost_program_parallelFamily`), CslibFrontier.Foundations.Data.BitString.Block
(`BitString.blocksEquiv`, `BitString.block_blocksEquiv_symm`), and Mathlib.Algebra.Ring.GeomSum
(`Nat.geomSum_eq`).
This file checks the internal-node count and circuit assembly.
-/

@[expose] public noncomputable section

namespace Obfuscation.Trees

open Cslib Cslib.Circuits

@[simp] theorem internalCount_zero (r : ℕ) : internalCount r 0 = 0 := by
  simp [internalCount]

theorem internalCount_succ (r h : ℕ) : internalCount r (h + 1) = 1 + r * internalCount r h := by
  simp only [internalCount, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ',
    Finset.mul_sum]

theorem internalCount_eq_div {r : ℕ} (hr : 2 ≤ r) (h : ℕ) :
    internalCount r h = (r ^ h - 1) / (r - 1) := by
  rw [internalCount, Fin.sum_univ_eq_sum_range]
  exact Nat.geomSum_eq hr h

theorem leafWidth_succ (r h q : ℕ) : leafWidth r (h + 1) q = r * leafWidth r h q := by
  simp [leafWidth, pow_succ', Nat.mul_assoc]

theorem forestWidth_succ (k r h q : ℕ) :
    k * leafWidth r (h + 1) q = (k * r) * leafWidth r h q := by
  rw [leafWidth_succ, Nat.mul_assoc]

theorem forestCount_succ (k r h : ℕ) :
    k * internalCount r (h + 1) = k + (k * r) * internalCount r h := by
  rw [internalCount_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]

/-- The input indices for a copy of the node circuit which shares the public field. -/
def sharedBlockInput (w : ℕ) {k q : ℕ} (i : Fin k) : Fin (w + q) → Fin (w + k * q) :=
  Fin.addCases (Fin.castAdd _) (fun j => Fin.natAdd w (finProdFinEquiv (i, j)))

theorem append_comp_sharedBlockInput {w k q : ℕ} (x : def_bits w) (roots : def_bits (k * q))
    (i : Fin k) : bitsAppend x roots ∘ sharedBlockInput w i = bitsAppend x (BitString.block roots i) := by
  funext p
  refine Fin.addCases (fun j => ?_) (fun j => ?_) p
  · simp [sharedBlockInput, Function.comp_apply, Fin.append_left]
  · simp [sharedBlockInput, Function.comp_apply, Fin.append_right]

/-- Bundle circuits which read the same inputs, sharing only their input wires. -/
def bundleCircuits {n s k : ℕ} (C : Fin k → def_circuit n s) : def_circuit n (k * s) :=
  (Circuit.parallelFamily C).mapInputs fun address => (finProdFinEquiv.symm address).2

theorem gateCost_bundleCircuits {n s k : ℕ} (C : Fin k → def_circuit n s) :
    circuitGateCost (bundleCircuits C) = ∑ j, circuitGateCost (C j) := by
  unfold bundleCircuits
  rw [circuitGateCost_mapInputs]
  simp only [circuitGateCost_eq_program_cost, Circuit.cost_program_parallelFamily]

theorem eval_bundleCircuits {n s k : ℕ} (C : Fin k → def_circuit n s) (x : def_bits n) :
    evalCircuit (bundleCircuits C) x = BitString.blocksEquiv.symm fun j => evalCircuit (C j) x := by
  apply BitString.blocksEquiv.injective
  funext i
  simp only [BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm]
  funext j
  simp only [BitString.block_apply, bundleCircuits, Circuit.eval_mapInputs, Circuit.eval_parallelFamily_apply]
  congr 1
  funext t
  simp only [BitString.block_apply, Function.comp_apply, Equiv.symm_apply_apply]

/-- A layer of circuits with a shared initial field. -/
def sharedLayer {w q s : ℕ} (C : def_circuit (w + q) s) (k : ℕ) :
    def_circuit (w + k * q) (k * s) :=
  bundleCircuits fun j : Fin k => C.mapInputs (sharedBlockInput w j)

theorem gateCost_sharedLayer {w q s : ℕ} (C : def_circuit (w + q) s) (k : ℕ) :
    circuitGateCost (sharedLayer C k) = k * circuitGateCost C := by
  simp [sharedLayer, gateCost_bundleCircuits]

theorem eval_sharedLayer {w q s k : ℕ} (C : def_circuit (w + q) s)
    (x : def_bits w) (roots : def_bits (k * q)) :
    evalCircuit (sharedLayer C k) (bitsAppend x roots) =
      BitString.blocksEquiv.symm (fun j => evalCircuit C (bitsAppend x (BitString.block roots j))) := by
  simp only [sharedLayer, eval_bundleCircuits, Circuit.eval_mapInputs, append_comp_sharedBlockInput]

/-- The circuit for a full tree, retaining the common public field across every level. -/
def treeExpansionCircuit {w r q : ℕ} (run : def_circuit (w + q) (r * q)) :
    (height : ℕ) → def_circuit (w + q) (leafWidth r height q)
  | 0 => Circuit.wiring Boolean.signature (fun j => Fin.natAdd w (Fin.cast (by simp [leafWidth]) j))
  | h + 1 =>
      let initial := (Circuit.wiring Boolean.signature (Fin.castAdd q : Fin w → Fin (w + q))).append run
      ((sharedLayer (treeExpansionCircuit run h) r).comp initial).comapOutputs
        (Fin.cast (leafWidth_succ r h q))

theorem gateCost_treeExpansionCircuit {w r q : ℕ} (run : def_circuit (w + q) (r * q)) (h : ℕ) :
    circuitGateCost (treeExpansionCircuit run h) = internalCount r h * circuitGateCost run := by
  induction h with
  | zero => simp [treeExpansionCircuit]
  | succ h ih =>
    simp only [treeExpansionCircuit, circuitGateCost_comapOutputs, circuitGateCost_comp,
      circuitGateCost_append, circuitGateCost_wiring, Nat.zero_add, gateCost_sharedLayer, ih,
      internalCount_succ]
    ring

theorem eval_treeExpansionCircuit {w r q : ℕ} (run : def_circuit (w + q) (r * q))
    (pub : def_bits w) (step : def_bits q → def_bits (r * q))
    (correct : ∀ tape, evalCircuit run (bitsAppend pub tape) = step tape)
    (h : ℕ) (root : def_bits q) :
    evalCircuit (treeExpansionCircuit run h) (bitsAppend pub root) =
      expand (fun tape => BitString.block (step tape)) h root := by
  induction h generalizing root with
  | zero =>
    funext j
    simp [treeExpansionCircuit, expand, Function.comp_apply, Fin.append_right]
  | succ h ih =>
    have hpub : evalCircuit (Circuit.wiring Boolean.signature (Fin.castAdd q)) (bitsAppend pub root) = pub := by
      funext j
      exact Fin.append_left pub root j
    simp only [treeExpansionCircuit, Circuit.eval_comapOutputs, Circuit.eval_comp, Circuit.eval_append,
      hpub, correct, eval_sharedLayer, ih]
    rfl

/-- Run the same tree circuit once for each root, sharing the compiled public field. -/
def forestExpansionCircuit {w r q : ℕ} (run : def_circuit (w + q) (r * q)) (h k : ℕ) :
    def_circuit (w + k * q) (k * leafWidth r h q) :=
  sharedLayer (treeExpansionCircuit run h) k

def forestStream {r q : ℕ} (step : def_bits q → def_bits (r * q)) (h k : ℕ)
    (roots : def_bits (k * q)) : def_bits (k * leafWidth r h q) :=
  BitString.blocksEquiv.symm (fun i => expand (fun tape => BitString.block (step tape)) h
    (BitString.block roots i))

theorem gateCost_forestExpansionCircuit {w r q : ℕ} (run : def_circuit (w + q) (r * q)) (h k : ℕ) :
    circuitGateCost (forestExpansionCircuit run h k) =
      (k * internalCount r h) * circuitGateCost run := by
  simp [forestExpansionCircuit, gateCost_sharedLayer, gateCost_treeExpansionCircuit, Nat.mul_assoc]

theorem eval_forestExpansionCircuit {w r q : ℕ} (run : def_circuit (w + q) (r * q))
    (pub : def_bits w) (step : def_bits q → def_bits (r * q))
    (correct : ∀ tape, evalCircuit run (bitsAppend pub tape) = step tape)
    (h k : ℕ) (roots : def_bits (k * q)) :
    evalCircuit (forestExpansionCircuit run h k) (bitsAppend pub roots) = forestStream step h k roots := by
  simp [forestExpansionCircuit, forestStream, eval_sharedLayer, eval_treeExpansionCircuit, correct]

@[simp] theorem forestStream_zero {r q : ℕ} (step : def_bits q → def_bits (r * q)) (k : ℕ)
    (roots : def_bits (k * q)) :
    forestStream step 0 k roots = roots ∘ Fin.cast (by simp [leafWidth]) := by
  funext i
  simp only [forestStream, BitString.blocksEquiv_symm_apply, expand, BitString.block_apply,
    Function.comp_apply]
  apply congrArg roots
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val, Fin.val_cast]
  have hi := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  change (finProdFinEquiv.symm i).2.val + leafWidth r 0 q * (finProdFinEquiv.symm i).1.val = i.val at hi
  simpa [leafWidth] using hi

theorem forestStream_succ {r q : ℕ} (step : def_bits q → def_bits (r * q)) (h k : ℕ)
    (roots : def_bits (k * q)) :
    forestStream step (h + 1) k roots =
      forestStream step h (k * r)
        (BitString.blocksEquiv.symm (fun j => step (BitString.block roots j)) ∘
          Fin.cast (Nat.mul_assoc k r q)) ∘ Fin.cast (forestWidth_succ k r h q) := by
  funext index
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective index
  obtain ⟨⟨child, u⟩, hu⟩ := finProdFinEquiv.surjective (Fin.cast (leafWidth_succ r h q) b)
  have hout : Fin.cast (forestWidth_succ k r h q) (finProdFinEquiv (j, b)) =
      finProdFinEquiv (finProdFinEquiv (j, child), u) := by
    have hb := congrArg Fin.val hu
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val, Fin.val_cast] at hb ⊢
    calc
      b.val + leafWidth r (h + 1) q * j.val = b.val + (r * leafWidth r h q) * j.val :=
        congrArg (fun n => b.val + n * j.val) (leafWidth_succ r h q)
      _ = _ := by rw [← hb]; ring
  have hin (v : Fin q) :
      Fin.cast (Nat.mul_assoc k r q) (finProdFinEquiv (finProdFinEquiv (j, child), v)) =
        finProdFinEquiv (j, finProdFinEquiv (child, v)) := by
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val, Fin.val_cast]
    ring
  have hroot : BitString.block
      (BitString.blocksEquiv.symm (fun j => step (BitString.block roots j)) ∘
        Fin.cast (Nat.mul_assoc k r q)) (finProdFinEquiv (j, child)) =
      BitString.block (step (BitString.block roots j)) child := by
    funext v
    simp only [BitString.block_apply, Function.comp_apply, hin,
      BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  simp only [forestStream, BitString.blocksEquiv_symm_apply, expand, Function.comp_apply,
    Equiv.symm_apply_apply, hout, ← hu, hroot]

end Obfuscation.Trees

end
