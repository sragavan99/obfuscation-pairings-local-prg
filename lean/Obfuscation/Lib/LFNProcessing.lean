module

public import Obfuscation.Defs.LFN.Processing
public import Obfuscation.Lib.CircuitSize

@[expose] public section

namespace Obfuscation

open Cslib.Circuits

/-- A fixed mask negates exactly the indicated label inputs. -/
theorem eval_lfnFixedNoiseLabels {w m : ℕ} (z : def_bits m) (x : def_bits (w + m)) :
    evalCircuit (lfnFixedNoiseLabels z) x = lfnXor (bitsRight x) z := by
  simp only [evalCircuit, lfnFixedNoiseLabels, Circuit.eval_pi]
  funext j
  cases hz : z j
  · simp [hz, lfnXor, bitsRight]
  · simp only [hz, ↓reduceIte, lfnXor, Bool.xor_true]
    rfl

/-- Each selected label bit costs one negation gate and its incoming wire. -/
theorem circuitGateCost_lfnFixedNoiseLabels_le {w m : ℕ} (z : def_bits m) :
    circuitGateCost (lfnFixedNoiseLabels (w := w) z) ≤ 2 * m := by
  rw [lfnFixedNoiseLabels, circuitGateCost_pi]
  calc
    _ ≤ ∑ _ : Fin m, 2 := Finset.sum_le_sum fun _ _ => by
      split
      · change 2 ≤ 2
        rfl
      · change 0 ≤ 2
        decide
    _ = 2 * m := by simp [Nat.mul_comm]

/-- Fixed noise leaves the entire public field unchanged. -/
theorem eval_lfnFixedNoiseCircuit {w m : ℕ} (z b : def_bits m) (F : def_bits w) :
    evalCircuit (lfnFixedNoiseCircuit z) (bitsAppend F b) =
      bitsAppend F (lfnXor b z) := by
  simp only [lfnFixedNoiseCircuit, evalCircuit, Circuit.eval_append, Circuit.eval_wiring,
    eval_lfnFixedNoiseLabels]
  congr 1
  · funext i
    exact Fin.append_left F b i
  · congr 1
    funext j
    exact Fin.append_right F b j

/-- Pushing a mixture forward preserves both component weights. -/
theorem lfnMixture_map {α β : Type*} (mu : unitInterval) (G B : PMF α) (f : α → β) :
    (lfnMixture mu G B).map f = lfnMixture mu (G.map f) (B.map f) := by
  simp only [lfnMixture, Cslib.GameTheory.VonNeumannMorgenstern.mix_eq_coin_bind, PMF.map_bind]
  congr 1
  funext b
  cases b <;> rfl

/-- A fixed XOR mask preserves the uniform label law. -/
theorem uniformBits_map_lfnXor {m : ℕ} (z : def_bits m) :
    (uniformBits m).map (fun b => lfnXor b z) = uniformBits m := by
  have hinv : Function.Involutive (fun b : def_bits m => lfnXor b z) := by
    intro b
    funext j
    exact (Bool.xor_assoc (b j) (z j) (z j)).trans (by simp)
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv hinv.toPerm

end Obfuscation

end
