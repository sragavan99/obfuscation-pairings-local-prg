module

public import Obfuscation.Defs.Compiler
public import Obfuscation.Lib.CircuitSize
public import Obfuscation.Lib.CompilerExpansionCircuits

@[expose] public section

namespace Obfuscation
namespace Compiler

open Cslib.Circuits

private theorem gateCost_le_three_gateCount {n o : ℕ} (C : def_circuit n o) :
    circuitGateCost C ≤ 3 * C.size := by
  have h := circuitSize_le_of_gateCount C (g := C.size) le_rfl
  rw [circuitSize_eq_ports_add_gateCost] at h
  omega

@[simp] theorem gateCost_inputs {n m : ℕ} (offset : ℕ) (fit : offset + m ≤ n) :
    circuitGateCost (inputs offset fit) = 0 := rfl

@[simp] theorem gateCost_literal {n o : ℕ} (word : def_bits o) :
    circuitGateCost (literal (n := n) word) = o := by
  simp [literal]

private theorem gateCost_id (n : ℕ) :
    circuitGateCost (Circuit.id Boolean.signature n) = 0 := rfl

theorem gateCost_resizeCircuit_le (n o : ℕ) : circuitGateCost (resizeCircuit n o) ≤ 1 := by
  unfold resizeCircuit
  split <;> simp

theorem gateCost_muxCircuit_le (w : ℕ) :
    circuitGateCost (Boolean.muxCircuit w) ≤ 9 * w + 3 := by
  have h := gateCost_le_three_gateCount (Boolean.muxCircuit w)
  rw [Boolean.size_muxCircuit] at h
  omega

theorem gateCost_xorCircuit_le (w : ℕ) :
    circuitGateCost (xorCircuit w) ≤ 15 * w := by
  rw [xorCircuit, circuitGateCost_pi]
  have h (j : Fin w) :
      circuitGateCost
        (((Formula.input (σ := Boolean.signature) (Fin.castAdd w j)).xor
          (Formula.input (Fin.natAdd w j))).toCircuit) ≤ 15 := by
    simpa using
      gateCost_le_three_gateCount
        (((Formula.input (σ := Boolean.signature) (Fin.castAdd w j)).xor
          (Formula.input (Fin.natAdd w j))).toCircuit)
  simpa [Nat.mul_comm w 15] using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h j)

theorem expand_nodes_le_output {k out : ℕ} (hk : 2 ≤ k) :
    2 ^ expandHeight k out - 1 ≤ out := by
  let m := (out + (k - 1)) / k
  let h := Nat.clog 2 m
  change 2 ^ h - 1 ≤ out
  by_cases hh : h = 0
  · simp [hh]
  have hsmall : 2 ^ (h - 1) < m := Nat.pow_pred_clog_lt_self 2 (by
    by_contra! hm
    have hz : h ≤ 0 := Nat.clog_le_of_le_pow (by simpa using hm)
    omega)
  have hpow : 2 ^ h = 2 ^ (h - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ h by omega), pow_succ]
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k)).1
    (show 2 ^ (h - 1) + 1 ≤ (out + (k - 1)) / k from hsmall)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hh' := Nat.mul_le_mul_left (2 ^ (h - 1)) hk
  omega

private theorem gateCost_fixedStep_le {k : ℕ} (G : Generator k)
    (wiring : def_bits G.wiringWidth) :
    circuitGateCost (G.fixedStep wiring) ≤ circuitSize G.step := by
  simp only [Generator.fixedStep, fixPrefix, circuitGateCost_comp, circuitGateCost_append,
    gateCost_literal, gateCost_id, circuitSize_eq_ports_add_gateCost]
  omega

private theorem gateCost_expandFull {k : ℕ} (step : def_circuit k (2 * k)) (height : ℕ) :
    circuitGateCost (expandFull step height) = (2 ^ height - 1) * circuitGateCost step := by
  induction height with
  | zero => simp [expandFull]
  | succ h ih =>
    simp only [expandFull, circuitGateCost_comapOutputs, circuitGateCost_comp,
      circuitGateCost_append, circuitGateCost_mapInputs, ih, treeNodes_succ, Nat.add_mul,
      Nat.one_mul, Nat.two_mul]
    omega

theorem gateCost_expandCircuit_le {k : ℕ} (G : Generator k) (kge : 2 ≤ k)
    (wiring : def_bits G.wiringWidth) (out : ℕ) :
    circuitGateCost (expandCircuit G wiring out) ≤ out * circuitSize G.step + 1 := by
  rw [expandCircuit, circuitGateCost_comp, gateCost_expandFull]
  exact Nat.add_le_add
    (Nat.mul_le_mul (expand_nodes_le_output kge) (gateCost_fixedStep_le G wiring))
    (gateCost_resizeCircuit_le _ _)

theorem wrapper_size_le {k P i o : ℕ} (G : Generator k) (kge : 2 ≤ k)
    (univ : def_circuit (P + i) o) (slots : Bool → ProgramSlot G.wiringWidth P) :
    circuitSize (wrapper G univ slots) ≤
      circuitSize univ + k + 1 + 2 * (P * circuitSize G.step) + 41 * P + 5 := by
  have hl := gateCost_expandCircuit_le G kge (slots false).wiring P
  have hr := gateCost_expandCircuit_le G kge (slots true).wiring P
  have hm := gateCost_muxCircuit_le P
  have hx := gateCost_xorCircuit_le P
  rw [circuitSize_eq_ports_add_gateCost (wrapper G univ slots), circuitSize_eq_ports_add_gateCost univ]
  simp only [wrapper, select, circuitGateCost_comp,
    circuitGateCost_append, gateCost_inputs, gateCost_literal, Nat.add_zero, Nat.zero_add]
  omega

private theorem gateCost_formula_input {n : ℕ} (j : Fin n) :
    circuitGateCost (Formula.input (σ := Boolean.signature) j).toCircuit = 0 := rfl

private theorem gateCost_stepCircuit_le {k i : ℕ} (G : Generator k)
    (key : TapeKey k G.wiringWidth i) (j : Fin i) :
    circuitGateCost (key.stepCircuit G j) ≤ circuitSize G.step + 19 * k + 24 := by
  let inputBit : Formula Boolean.signature (i + (k + 1)) := .input ⟨j.val, by omega⟩
  let flag : Formula Boolean.signature (i + (k + 1)) := .input ⟨i + k, by omega⟩
  let differs := if key.hole j then inputBit.not else inputBit
  have hf := gateCost_le_three_gateCount (flag.and differs).toCircuit
  have hg := gateCost_le_three_gateCount (flag.and differs.not).toCircuit
  have hf' : circuitGateCost (flag.and differs).toCircuit ≤ 6 := hf.trans (by
    cases h : key.hole j <;> simp [flag, differs, inputBit, h])
  have hg' : circuitGateCost (flag.and differs.not).toCircuit ≤ 9 := hg.trans (by
    cases h : key.hole j <;> simp [flag, differs, inputBit, h])
  have hm := gateCost_muxCircuit_le k
  have hstep := gateCost_fixedStep_le G (key.wirings j.castSucc)
  simp only [TapeKey.stepCircuit, select, circuitGateCost_comp, circuitGateCost_append,
    gateCost_inputs, gateCost_literal, gateCost_formula_input, Nat.add_zero, Nat.zero_add]
  change circuitGateCost (flag.and differs).toCircuit +
    (k + (circuitGateCost (G.fixedStep (key.wirings j.castSucc)) +
      circuitGateCost (Boolean.muxCircuit k))) +
    circuitGateCost (Boolean.muxCircuit k) +
    circuitGateCost (flag.and differs.not).toCircuit ≤ _
  omega

private theorem gateCost_foldPath_le {k i : ℕ} (G : Generator k)
    (key : TapeKey k G.wiringWidth i) {a d : ℕ} (js : Fin d → Fin i)
    (init : def_circuit a (i + (k + 1))) :
    circuitGateCost (Fin.foldl d (fun acc j => (key.stepCircuit G (js j)).comp acc) init) ≤
      circuitGateCost init + d * (circuitSize G.step + 19 * k + 24) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.foldl_succ_last, circuitGateCost_comp, Nat.succ_mul]
    have hprev := ih (js ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hprev
    have hstep := gateCost_stepCircuit_le G key (js (Fin.last d))
    omega

theorem gateCost_tapeCircuit_le {k i : ℕ} (G : Generator k) (hk : 2 ≤ k)
    (key : TapeKey k G.wiringWidth i) (R : ℕ) :
    circuitGateCost (key.circuit G R) ≤
      k + 1 + i * (circuitSize G.step + 19 * k + 24) + R * circuitSize G.step + 10 * R + 4 := by
  have hpath := gateCost_foldPath_le G key id
    ((Circuit.id Boolean.signature i).append
      ((literal key.root).append (literal (o := 1) fun _ => key.punctured)))
  simp only [id_eq, circuitGateCost_append, gateCost_literal, gateCost_id, Nat.zero_add] at hpath
  have hexpand := gateCost_expandCircuit_le G hk (key.wirings (Fin.last i)) R
  have hmux := gateCost_muxCircuit_le R
  dsimp only [TapeKey.circuit]
  simp only [select, circuitGateCost_comp, circuitGateCost_append, gateCost_inputs,
    gateCost_literal, Nat.zero_add]
  calc
    _ ≤ k + 1 + i * (circuitSize G.step + 19 * k + 24) +
        (R + (R * circuitSize G.step + 1) + (9 * R + 3)) := by
      exact Nat.add_le_add hpath (Nat.add_le_add (Nat.add_le_add_left hexpand R) hmux)
    _ = _ := by omega

theorem compilePEnc_size_le {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) (hk : 2 ≤ d.d)
    (key : EncryptionKey d I.generator.wiringWidth i) :
    circuitSize (compilePEnc I key) ≤
      i + 2 * d.d + 12 * d.R + 8 +
      i * (circuitSize I.generator.step + 19 * d.d + 24) +
      d.R * circuitSize I.generator.step +
      circuitSize ((I.feAt i).compileEnc (resize key.publicKey)) := by
  have hTape := gateCost_tapeCircuit_le I.generator hk key.tape d.R
  have hEnc := circuitGateCost_le_circuitSize ((I.feAt i).compileEnc (resize key.publicKey))
  have hInput := gateCost_resizeCircuit_le d.R (I.feAt i).enc.coins
  have hOutput := gateCost_resizeCircuit_le (I.feAt i).ctLen d.R
  rw [circuitSize_eq_ports_add_gateCost]
  dsimp only [compilePEnc]
  simp only [CompilerDimensions.messageWidth, circuitGateCost_comp, circuitGateCost_append,
    gateCost_literal, gateCost_id, Nat.zero_add]
  dsimp only [CompilerDimensions.messageWidth] at hEnc
  omega

theorem childCircuit_size_le_twice {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ)
    (key : EncryptionKey d I.generator.wiringWidth (i + 1)) :
    circuitSize (childCircuit I i key) ≤ 2 * circuitSize (compilePEnc I key) := by
  simp only [childCircuit, circuitSize_eq_ports_add_gateCost, circuitGateCost_append,
    circuitGateCost_comp, gateCost_id, gateCost_literal, Nat.zero_add]
  omega

end Compiler
end Obfuscation

end
