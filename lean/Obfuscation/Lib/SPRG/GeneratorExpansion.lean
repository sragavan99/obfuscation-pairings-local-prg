module

public import Obfuscation.Defs.Theorem.GeneratorSupply
public import Obfuscation.Lib.CompilerExpansion
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Obfuscation.Lib.LFNProcessing
import Obfuscation.Proofs.lem_post

/-!
Outside Lean: `CslibFrontier.Crypto.Primitives.PuncturablePRF` (`ggmEvalPunc_of_ne`),
`CslibFrontier.Foundations.Data.BitString.List` (`BitString.ofList`),
`CslibFrontier.Crypto.Game` (`Game.advantage_triangle`, `Game.advantage_comm`),
`Cslib.Computability.Circuit.Basic` (`Circuit.eval_mapInputs`, `Circuit.eval_comapOutputs`),
`Cslib.Computability.Circuit.Composition` (`Circuit.eval_append`, `Circuit.eval_comp`),
`Mathlib.Data.List.OfFn` (`List.ofFn_congr`, `List.ofFn_fin_append`),
`Mathlib.Data.Nat.Log` (`Nat.le_pow_clog`, `Nat.pow_lt_of_lt_clog`), and
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_bind`, `PMF.map_comp`).
This file checks the expansion and one-time encryption clauses of
`rem:prg-from-hypothesis`. The expansion hybrid retains its public wiring at every node.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Compiler Cslib Cslib.Circuits Cslib.Crypto
open scoped NNReal

theorem expansionNodes_le (k length : ℕ) : expansionNodes k length ≤ 2 * ((length + k - 1) / k) - 1 := by
  let n := (length + k - 1) / k
  change 2 ^ Nat.clog 2 n - 1 ≤ 2 * n - 1
  cases h : Nat.clog 2 n with
  | zero => simp
  | succ d =>
    have hpow : 2 ^ d < n := Nat.pow_lt_of_lt_clog (h ▸ Nat.lt_succ_self d)
    rw [pow_succ]
    omega

theorem expansionNodes_le_two_mul {k : ℕ} (hk : 0 < k) (length : ℕ) :
    expansionNodes k length ≤ 2 * length := by
  have hdiv : (length + k - 1) / k ≤ length := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    rw [Nat.succ_mul]
    have := Nat.le_mul_of_pos_right length hk
    omega
  have h := expansionNodes_le k length
  omega

theorem two_le_tapeSeed {m h e : ℕ} {stretch : ℝ} (hm : 0 < m) (hh : 0 < h)
    (fit : 2 * (h * SPRG.tapeLength m e) ≤ SPRG.outputLength m stretch) :
    2 ≤ h * SPRG.tapeLength m e := by
  have hlog : 0 < SPRG.logLength m := Nat.clog_pos (by decide) (by omega)
  have hmQ : m ≤ SPRG.tapeLength m e := Nat.le_mul_of_pos_right m (pow_pos hlog _)
  have hqK : SPRG.tapeLength m e ≤ h * SPRG.tapeLength m e := Nat.le_mul_of_pos_left _ hh
  by_contra! hk
  have hmOne : m = 1 := by omega
  subst m
  have hout : SPRG.outputLength 1 stretch = 1 := by simp [SPRG.outputLength]
  omega

/-- The Boolean condition holds on the four pad and message bit combinations. -/
theorem treeExpand_xor_cancel {k length : ℕ} (step : def_prg k) (root : def_bits k)
    (message : def_bits length) (j : Fin length) :
    (message + treeExpand step root length) j ^^ treeExpand step root length j = message j := by
  change ((message j ^^ treeExpand step root length j) ^^
    decide (treeExpand step root length j = message j)) = true
  cases message j <;> cases treeExpand step root length j <;> decide

theorem treeExpand_puncture_correct {k i : ℕ} (step : def_prg k) (root : def_bits k)
    (length : ℕ) (hole x : def_bits i) (hne : x ≠ hole) :
    (treeEvalPunc step (treePuncture step root hole) x).map
      (fun leaf => treeExpand step leaf length) = some (treeExpand step (def_tree step root x) length) := by
  have hLeaf : treeEvalPunc step (treePuncture step root hole) x = some (def_tree step root x) :=
    ggmEvalPunc_of_ne (prgGenerator step) root hne
  rw [hLeaf]
  rfl

theorem expandHeight_eq_treeExpansionDepth {k : ℕ} (hk : 0 < k) (out : ℕ) :
    expandHeight k out = treeExpansionDepth k out := by
  unfold expandHeight treeExpansionDepth
  congr 2
  omega

private theorem eval_expandFull_list {k : ℕ} (step : def_prg k) (height : ℕ) (seed : def_bits k) :
    List.ofFn (evalCircuit (expandFull step height) seed) = treeLeaves step seed height := by
  induction height generalizing seed with
  | zero =>
    simp only [expandFull, treeLeaves, Circuit.eval_comapOutputs, eval_id]
    exact List.ofFn_congr (by simp) _
  | succ d ih =>
    have left : (fun (j : Fin k) => evalCircuit step seed ⟨j.val, by have := j.isLt; omega⟩) =
        BitString.block (evalCircuit step seed) 0 := by
      funext j
      apply congrArg (evalCircuit step seed)
      exact Fin.ext (by simp [finProdFinEquiv_apply_val])
    have right : (fun (j : Fin k) => evalCircuit step seed ⟨k + j.val, by have := j.isLt; omega⟩) =
        BitString.block (evalCircuit step seed) 1 := by
      funext j
      apply congrArg (evalCircuit step seed)
      exact Fin.ext (by simp [finProdFinEquiv_apply_val, Nat.add_comm])
    simp only [expandFull, treeLeaves, Circuit.eval_comapOutputs, Circuit.eval_comp,
      Circuit.eval_append, Circuit.eval_mapInputs, Function.comp_def, left, right]
    conv_lhs => rw [List.ofFn_congr (show (2 ^ (d + 1) * k : ℕ) = 2 ^ d * k + 2 ^ d * k by
      rw [pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.two_mul, Nat.add_mul])]
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq, List.ofFn_fin_append, ih]

theorem expand_eq_treeExpand {k : ℕ} (G : def_gen k) (hk : 0 < k) (W : def_bits G.wiringWidth)
    (out : ℕ) (seed : def_bits k) :
    expand G W out seed = treeExpand (Generator.fixedStep G W) seed out := by
  have ceil : out ≤ (out + (k - 1)) / k * k := by
    have hdiv := Nat.mod_add_div (out + (k - 1)) k
    have hmod := Nat.mod_lt (out + (k - 1)) hk
    rw [Nat.mul_comm k] at hdiv
    omega
  have fit : out ≤ 2 ^ expandHeight k out * k :=
    ceil.trans (Nat.mul_le_mul_right k (Nat.le_pow_clog (by decide) _))
  unfold expand expandCircuit
  rw [eval_comp, eval_resizeCircuit, treeExpand,
    ← expandHeight_eq_treeExpansionDepth hk, ← eval_expandFull_list]
  funext j
  have hj := j.isLt.trans_le fit
  simp [resize, BitString.ofList, List.getD_eq_getElem?_getD, hj]

/-- The whole tree circuit receives one public wiring and a single secret seed. -/
def sharedExpansionCircuit {k : ℕ} (G : def_gen k) (out : ℕ) :
    def_circuit (G.wiringWidth + k) out :=
  (resizeCircuit _ out).comp (sharedExpandFull G (expandHeight k out))

theorem eval_sharedExpansionCircuit {k : ℕ} (G : def_gen k) (out : ℕ)
    (W : def_bits G.wiringWidth) (seed : def_bits k) :
    evalCircuit (sharedExpansionCircuit G out) (bitsAppend W seed) = expand G W out seed := by
  simp only [sharedExpansionCircuit, expand, expandCircuit, Circuit.eval_comp, eval_resizeCircuit,
    eval_sharedExpandFull_eq_expandFull]
  funext j
  simp only [resize]
  split <;> rename_i hj
  · rw [dite_eq_left (hj.trans_eq (fullTreeWidth_eq k (expandHeight k out)))]
    rfl
  · rw [dite_eq_right (fun hj' => hj (hj'.trans_eq (fullTreeWidth_eq k (expandHeight k out)).symm))]

theorem cost_sharedExpansionCircuit {k : ℕ} (G : def_gen k) (hk : 0 < k) (out : ℕ) :
    circuitGateCost (sharedExpansionCircuit G out) ≤ expansionNodes k out * circuitGateCost G.step + 1 := by
  rw [sharedExpansionCircuit, circuitGateCost_comp, circuitGateCost_sharedExpandFull,
    expandHeight_eq_treeExpansionDepth hk]
  exact Nat.add_le_add_left (gateCost_resizeCircuit_le _ _) _

/-- Reveal one wiring draw and then a word whose law may depend on that draw. -/
def wiringView {k out : ℕ} (G : def_gen k) (law : def_bits G.wiringWidth → BitLaw out) :
    BitLaw (G.wiringWidth + out) :=
  (G.sampleWiring.law Fin.elim0).bind fun W => (law W).map (bitsAppend W)

theorem wiringView_eq_drawCoins {k out : ℕ} (G : def_gen k) (law : def_bits G.wiringWidth → BitLaw out) :
    wiringView G law = (uniformBits G.sampleWiring.coins).bind fun r =>
      let W := G.sampleWiring.run Fin.elim0 r
      (law W).map (bitsAppend W) := by
  simp only [wiringView, def_algo.law, PMF.bind_map, Function.comp_def]

theorem def_gen_secure_mono {k : ℕ} {G : def_gen k} {t t' : ℕ} {eps : ℝ≥0}
    (h : t' ≤ t) (secure : def_gen_secure G t eps) : def_gen_secure G t' eps :=
  fun D hD => secure D (hD.trans h)

def sharedExpansionCharge {k : ℕ} (G : def_gen k) (out : ℕ) : ℕ :=
  G.wiringWidth + 2 * k + 2 + expansionNodes k out * (circuitSize G.step + k)

theorem sharedExpansion_indist {k : ℕ} (G : def_gen k) (hk : 2 ≤ k) (out t : ℕ) (eps : ℝ≥0)
    (secure : def_gen_secure G (t + sharedExpansionCharge G out) eps) :
    def_indist t ((expansionNodes k out : ℝ≥0) * eps)
      (wiringView G fun W => (uniformBits k).map (expand G W out))
      (wiringView G fun _ => uniformBits out) := by
  intro D hD
  have hdepth := expandHeight_eq_treeExpansionDepth (show 0 < k by omega) out
  have ht : circuitGateCost D ≤ t := (circuitGateCost_le_circuitSize D).trans hD
  have hstep := circuitGateCost_le_circuitSize G.step
  have hcost := Nat.mul_le_mul_left (expansionNodes k out) (Nat.add_le_add_right hstep k)
  have secure' := def_gen_secure_mono (G := G) (eps := eps)
    (t' := G.wiringWidth + 2 * k + 2 + circuitGateCost D +
      (2 ^ expandHeight k out - 1) * (circuitGateCost G.step + k)) (by
        rw [hdepth, ← expansionNodes, sharedExpansionCharge]
        omega) secure
  simpa only [wiringView_eq_drawCoins, hdepth, expansionNodes] using
    compiler_public_wiring_expansion_adv G hk out eps D secure'

/-- The ciphertext omits the independently sampled public wiring. -/
def sharedCiphertext {k length : ℕ} (G : def_gen k) (msg : def_bits length) : BitLaw length :=
  (G.sampleWiring.law Fin.elim0).bind fun W =>
    (uniformBits k).map fun root => msg + expand G W length root

def sharedCiphertextCharge {k : ℕ} (G : def_gen k) (length : ℕ) : ℕ :=
  sharedExpansionCharge G length + G.wiringWidth + 19 * length

theorem sharedCiphertext_indist {k length t : ℕ} (G : def_gen k) (hk : 2 ≤ k) (eps : ℝ≥0)
    (secure : def_gen_secure G (t + sharedCiphertextCharge G length) eps)
    (x y : def_bits length) :
    def_indist t (2 * expansionNodes k length * eps) (sharedCiphertext G x) (sharedCiphertext G y) := by
  have hOne (msg : def_bits length) :
      def_indist t ((expansionNodes k length : ℝ≥0) * eps) (sharedCiphertext G msg) (uniformBits length) := by
    let padXor : def_circuit (G.wiringWidth + length) length :=
      (xorCircuit length).comp ((literal msg).append (Circuit.wiring Boolean.signature (Fin.natAdd _)))
    have hEval (W : def_bits G.wiringWidth) (word : def_bits length) :
        evalCircuit padXor (bitsAppend W word) = msg + word := by
      simp only [padXor, Circuit.eval_comp, Circuit.eval_append, eval_literal,
        Circuit.eval_wiring, Function.comp_def, bitsAppend, Fin.append_right]
      exact eval_xorCircuit_append msg word
    have hCost : circuitSize padXor ≤ G.wiringWidth + 19 * length := by
      have := gateCost_xorCircuit_le length
      simp only [padXor, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp,
        circuitGateCost_append, gateCost_literal, circuitGateCost_wiring]
      omega
    have hSec : def_gen_secure G (t + (G.wiringWidth + 19 * length) + sharedExpansionCharge G length) eps :=
      def_gen_secure_mono (by unfold sharedCiphertextCharge; omega) secure
    have h := lem_post padXor hCost (sharedExpansion_indist G hk length _ eps hSec)
    have hUniform : (uniformBits length).map (fun word => msg + word) = uniformBits length := by
      simpa only [lfnXor_eq_add, add_comm msg] using uniformBits_map_lfnXor msg
    simpa only [wiringView, sharedCiphertext, PMF.map_bind, PMF.map_comp, Function.comp_def,
      hEval, hUniform, PMF.bind_const] using h
  intro D hD
  have hX := hOne x D hD
  have hY : def_adv D (uniformBits length) (sharedCiphertext G y) ≤
      (expansionNodes k length : ℝ≥0) * eps :=
    (Game.advantage_comm _ _).trans_le (hOne y D hD)
  have h := (Game.advantage_triangle (testGame D (sharedCiphertext G x))
    (testGame D (uniformBits length)) (testGame D (sharedCiphertext G y))).trans (add_le_add hX hY)
  exact h.trans_eq (by ring)

end Obfuscation.Theorem

end
