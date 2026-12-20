module

public import Obfuscation.Defs.SPRG.Hypothesis
public import Obfuscation.Lib.CompilerProof.UniformCircuitCode
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.code_wiring_eq_map`), cslib-frontier `ComputableInPolyTime` closure rules
(`const`, `comp`, `of_eq`, `cons'`, `of_enc_eq`), and
`Mathlib.Analysis.SpecialFunctions.Log.Base` (`Real.le_logb_iff_rpow_le`).

The uniform identity seed sampler uses an empty public string and exactly m
coins. Its circuit size is 3m and is within the e₀=3 budget at every positive m.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib.Circuits Turing.MultiTapeTM

/-- The empty public field and the unmodified private tape. -/
def copySeed (m : ℕ) : def_algo (framedWidth 0) m :=
  ⟨m, .wiring Boolean.signature (Fin.natAdd (framedWidth 0))⟩

@[simp] theorem copySeed_run (m : ℕ) (p : def_bits (framedWidth 0))
    (r : def_bits m) : (copySeed m).run p r = r := by
  funext j
  exact Fin.append_right p r j

private theorem copySeed_code (m : ℕ) : (copySeed m).circuit.code = Compiler.wiresCode 0 m :=
  Circuit.code_wiring_eq_map (fun _ => rfl)

theorem copySeed_size (m : ℕ) : circuitSize (copySeed m).circuit = 3 * m := by
  unfold circuitSize
  rw [copySeed_code]
  simp [copySeed, framedWidth, Compiler.wiresCode]
  omega

theorem copySeed_printer :
    ComputableInPolyTime (fun m : ℕ => samplerWord (copySeed m)) encUnary encBits := by
  open ComputableInPolyTime in
  have hc := Compiler.computable_projectCodeWord.comp
    (Compiler.computable_wiresCode (const 0) (id' (encIn := encUnary)))
  have hu : ComputableInPolyTime (fun m : ℕ => encUnary m) encUnary encBits :=
    of_eq (fun _ => rfl)
  have h :=
    cons' (const (encUnary (framedWidth 0)))
      (cons' hu (cons' hc (const ([] : List (List Bool)))))
  refine h.of_enc_eq ?_
  intro m
  change encList encBits [encUnary (framedWidth 0), encUnary m,
    Circuit.encCode circuitGateEncoding (copySeed m).circuit.code] = _
  rw [copySeed_code]
  rfl

theorem copySeed_log_bound (m : ℕ) (hm : 0 < m) :
    (3 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 2) ^ 3 := by
  have hsquare : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hpow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2)]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : (3 / 2 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 2) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 (by linarith)
  calc
    (3 : ℝ) ≤ (3 / 2 : ℝ) ^ 3 := by norm_num
    _ ≤ Real.logb 2 ((m : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog _

end Obfuscation.SPRG

end
