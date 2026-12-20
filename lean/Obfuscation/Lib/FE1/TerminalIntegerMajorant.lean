module

public import Obfuscation.Lib.FE1.TerminalIntegerCircuit
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Outside Lean: Mathlib's polynomial evaluation, finite sums and natural
power monotonicity. Checks one polynomial bound for the signed word and
its live finite-field interpretation, with constants shared by a fixed
finite family of coefficient machines.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Encoding Turing.MultiTapeTM Polynomial ExpGarbling

def terminalIntegerGateMajorant {R : Type*} [Semiring R] (c d : ℕ) (advice input width : R) : R :=
  (1 + width) * ((c : R) * (4 * (2 * advice + 1 + width) + 2 * (1 + width) + input + 4) ^ d + 2)

theorem eval_terminalIntegerGateMajorant (c d Y : ℕ) (advice input width : Polynomial ℕ) :
    (terminalIntegerGateMajorant c d advice input width).eval Y =
      terminalIntegerGateMajorant c d (advice.eval Y) (input.eval Y) (width.eval Y) := by
  simp only [terminalIntegerGateMajorant, eval_add, eval_mul, eval_pow, eval_natCast, eval_ofNat, eval_one, Nat.cast_id]

theorem terminalIntegerGateMajorant_mono {c c' d d' a a' n n' w w' : ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (ha : a ≤ a') (hn : n ≤ n') (hw : w ≤ w') :
    TerminalIntegerGateCost c d a n w ≤ terminalIntegerGateMajorant c' d' a' n' w' := by
  simp only [TerminalIntegerGateCost, terminalIntegerGateMajorant, Nat.cast_id]
  gcongr
  omega

def terminalIntegerScalarMajorant {R : Type*} [Semiring R] (c d : ℕ) (advice input width group : R) : R :=
  let gate := terminalIntegerGateMajorant c d advice input width
  let draw := group + (group + width * (22 * (group + 1) + 3))
  let unit := group + 1024 * (group + 1) ^ 4
  gate + 2 * (gate + draw) + unit + 4 * group

theorem eval_terminalIntegerScalarMajorant (c d Y : ℕ) (advice input width group : Polynomial ℕ) :
    (terminalIntegerScalarMajorant c d advice input width group).eval Y =
      terminalIntegerScalarMajorant c d (advice.eval Y) (input.eval Y) (width.eval Y) (group.eval Y) := by
  simp only [terminalIntegerScalarMajorant, eval_terminalIntegerGateMajorant, eval_add, eval_mul, eval_pow,
    eval_ofNat, eval_one]

theorem terminalIntegerScalarCost_le_majorant (F : def_pairing) {κ c c' d d' a a' n n' w w' b cost : ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (ha : a ≤ a') (hn : n ≤ n') (hw : w ≤ w')
    (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b)
    (hCost : cost ≤ TerminalIntegerGateCost c d a n w) :
    liveOrderFormScalarCost F κ w cost cost ≤ terminalIntegerScalarMajorant c' d' a' n' w' b := by
  have major := hCost.trans (terminalIntegerGateMajorant_mono hc hd ha hn hw)
  dsimp only [liveOrderFormScalarCost, rootWordDrawCost, quadProcessorUnit, terminalIntegerScalarMajorant]
  gcongr

theorem exists_uniform_terminalIntegerCircuits {ι A : Type} [Fintype ι] {enc : A ↪ List Bool}
    {run : ι → A × List Bool → ℤ}
    (hRun : ∀ i, ComputableInPolyTime (run i) (encProd enc Turing.MultiTapeTM.encBits) encIntBin) :
    ∃ c d : ℕ, ∀ (i : ι) (advice : A) (n w : ℕ), ∃ circ : def_circuit n (1 + w),
      circ.size ≤ TerminalIntegerGateCost c d (enc advice).length n w ∧
      ∀ x, evalCircuit circ x = terminalIntegerWord w (run i (advice, List.ofFn x)) := by
  choose c d bounds using fun i => exists_terminalIntegerCircuits (hRun i)
  classical
  refine ⟨∑ i, c i, ∑ i, d i, fun i advice n w => ?_⟩
  obtain ⟨D, hD, hRun⟩ := bounds i advice n w
  have hc : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  have hd : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  exact ⟨D, hD.trans (terminalIntegerGateMajorant_mono hc hd le_rfl le_rfl le_rfl), hRun⟩

end Obfuscation.FE1

end
