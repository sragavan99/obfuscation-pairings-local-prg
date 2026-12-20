module

public import Obfuscation.Statements.lem_prf_from_prg
import Obfuscation.Lib.FE1.PRFEvaluation
import Obfuscation.Lib.FE1.PRFSecurity
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Crypto.Primitives.PuncturablePRF

/-!
Checks the common evaluator, punctured correctness and concrete GGM gap of lem:prf-from-prg.
Outside Lean: CslibFrontier.Crypto.Primitives.PuncturablePRF (ggmEvalPunc_of_ne,
puncturedPoint_ggmPuncture), and Mathlib.Algebra.Polynomial.Eval.Defs
(the evaluation laws for sums, powers, constants and the variable).
-/

@[expose] public noncomputable section

namespace Obfuscation

open Cslib Cslib.Crypto FE1 Theorem SPRG
open scoped NNReal

theorem lem_prf_from_prg : Statements.lem_prf_from_prg := by
  intro B e valid cost
  obtain ⟨circuits⟩ := exists_tapePrefixCircuits B valid e
  obtain ⟨rawBound, hRawBound⟩ := rawIndexedGenerator_sizeBound circuits valid.2.2.2.1
  let steps : XorDoublingFamily B e := fun m h => (rawIndexedGenerator B e circuits m h).step
  have realizes : RealizesXorDoubling B e steps := by
    intro m h hm _hh
    dsimp only
    intro _hq fit indices support seed
    have fits := (B.atLength m).tapeFits_of_seedCosts (valid.2.2.1 m hm).2.2 cost
    exact rawIndexedGenerator_eval circuits hm fit fits indices support seed
  let stepBound : Polynomial ℕ := 100 * (rawBound + 1)
  let reserve : Polynomial ℕ := 100 * (rawBound + Polynomial.X) ^ 2
  refine ⟨steps, stepBound, reserve, realizes, ?_⟩
  intro m h hm hh
  dsimp only
  intro hq fit i R _hi _hR
  let D := B.atLength m
  let k := h * tapeLength m e
  let G := rawIndexedGenerator B e circuits m h
  have hk : 2 ≤ k := two_le_tapeSeed hm hh fit
  have hG : circuitSize G.step ≤ rawBound.eval (m + h + 1) := hRawBound m h hh
  refine ⟨expansionNodes_le k R, ⟨prfEvaluationCircuit G i R, ?_, ?_⟩, ?_, ?_⟩
  · refine (size_prfEvaluationCircuit G (by omega) i R).trans (Nat.mul_le_mul_left _ ?_)
    simpa only [stepBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_one] using Nat.mul_le_mul_left 100 (Nat.add_le_add_right hG 1)
  · exact eval_prfEvaluationCircuit G (by omega)
  · intro key hole x plain ne
    let step := Compiler.fixPrefix (steps m h) key.indices
    let punctured := treePuncture step key.root hole
    have hPoint : punctured.puncturedPoint = hole := puncturedPoint_ggmPuncture ..
    have hKey : (⟨hole, punctured.copath⟩ : PuncturedKey k i) = punctured :=
      PuncturedKey.ext hPoint.symm rfl
    have hEval : treeEvalPunc step ⟨hole, punctured.copath⟩ x = some (def_tree step key.root x) := by
      rw [hKey]
      exact ggmEvalPunc_of_ne (prgGenerator step) key.root ne
    simp only [prfEval, prfPuncture, plain, Bool.false_eq_true, ite_false, ite_true]
    dsimp only [step, punctured] at hEval
    rw [hEval]
  · intro t eps secure hole
    let n := m + h + i + R + 1
    let N := rawBound.eval n + n
    have hN : 0 < N := by unfold N n; omega
    have hG' : circuitSize G.step ≤ N :=
      hG.trans (((evalNatPolynomial_monotone rawBound) (show m + h + 1 ≤ n by unfold n; omega)).trans
        (Nat.le_add_right _ _))
    have hi : i ≤ N := by unfold N n; omega
    have hR : R ≤ N := by unfold N n; omega
    have hSecure : XorSecure (h := h) D hq fit (t + 100 * (N * N)) eps := by
      simpa only [reserve, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_pow, pow_two, N, n] using secure
    exact xorSecure_prfView D hq fit G.sampleWiring G.step (rawIndexedGenerator_law circuits)
      (realizes m h hm hh hq fit) hk eps hN hG' hi hR hSecure hole

end Obfuscation

end
