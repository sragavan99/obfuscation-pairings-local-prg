module

public import Obfuscation.Lib.TrackC.QuadCircuitCalculus
public import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap

/-!
Outside Lean: cslib-frontier's `PPoly.exists_of_polyTime`,
`complexity_substitute_le`, `ComputableInPolyTime.listGetDWithInput`,
`encProd` and `BitString.ofList`; cslib's
`exists_computes_size_eq_complexity` and `Circuit.pi`.
Checks a polynomial-size fixed-width circuit for a polynomial-time
terminal word algorithm supplied with a bounded advice word.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Turing.MultiTapeTM

private theorem outputBit_polyTime {A : Type} {enc : A ↪ List Bool}
    {run : A × List Bool → List Bool}
    (hRun : ComputableInPolyTime run (encProd enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits) :
    ComputableInPolyTime
      (fun p : (A × ℕ) × List Bool => (run (p.1.1, p.2)).getD p.1.2 false)
      (encProd (encProd enc encUnary) Turing.MultiTapeTM.encBits) encBool := by
  let hPar := ComputableInPolyTime.fst (encProd enc encUnary) Turing.MultiTapeTM.encBits
  let hInput := ComputableInPolyTime.snd (encProd enc encUnary) Turing.MultiTapeTM.encBits
  have hOutput := hRun.comp (hPar.fst'.prod hInput)
  exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.bitsToList.comp hOutput)
    hPar.snd' false

/-- Fixing advice in the bit algorithm uses the same polynomial at every input and output width. -/
theorem exists_terminalMachineCircuits {A : Type} {enc : A ↪ List Bool} {run : A × List Bool → List Bool}
    (hRun : ComputableInPolyTime run (encProd enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBits) :
    ∃ c d : ℕ, ∀ (advice : A) (n m : ℕ), ∃ circ : def_circuit n m,
      circ.size ≤ m * (c * (4 * (enc advice).length + 2 * m + n + 4) ^ d + 2) ∧
      ∀ x, evalCircuit circ x = BitString.ofList m (run (advice, List.ofFn x)) := by
  obtain ⟨L, hPoly, hLang⟩ := PPoly.exists_of_polyTime (outputBit_polyTime hRun)
  obtain ⟨c, d, hBound⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.mp hPoly)
  refine ⟨c, d, fun advice n m => ?_⟩
  have hBit (i : Fin m) : ∃ circ : def_circuit n 1,
      circ.size ≤ c * (4 * (enc advice).length + 2 * m + n + 4) ^ d + 2 ∧
      ∀ x, evalCircuit circ x 0 = (run (advice, List.ofFn x)).getD i.val false := by
    let extra := delimit (encProd enc encUnary (advice, i.val))
    let hard : def_bits extra.length := fun j => extra[j]
    have hHard : List.ofFn hard = extra := List.ofFn_getElem
    let v : BooleanFunction n := fun x => (run (advice, List.ofFn x)).getD i.val false
    have hEval : v = fun x => L.slice (extra.length + n) (substitute (prependInputs hard) x) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [Language.slice_eq_true_iff, substitute_prependInputs, List.ofFn_fin_append, hHard]
      change (run (advice, List.ofFn x)).getD i.val false = true ↔
        encProd (encProd enc encUnary) Turing.MultiTapeTM.encBits ((advice, i.val), List.ofFn x) ∈ L
      exact hLang ((advice, i.val), List.ofFn x)
    have hShort : extra.length + n + 1 ≤ 4 * (enc advice).length + 2 * m + n + 4 := by
      simp only [extra, length_delimit, length_encProd, encUnary_apply, List.length_replicate]
      have := i.isLt
      omega
    obtain ⟨circ, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single v)
    refine ⟨circ, ?_, ?_⟩
    · rw [hs, hEval]
      apply (complexity_substitute_le _ _).trans
      exact Nat.add_le_add_right ((hBound _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hShort _))) _
    · exact fun x => congrFun (hc x) 0
  choose circ hc hEval using hBit
  refine ⟨Circuit.pi circ, ?_, ?_⟩
  · rw [Circuit.size_pi]
    exact (Finset.sum_le_sum (fun i _ => hc i)).trans_eq (by simp only [Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  · intro x
    funext i
    simp only [evalCircuit, Circuit.eval_pi]
    exact hEval i x

end Obfuscation.FE1

end
