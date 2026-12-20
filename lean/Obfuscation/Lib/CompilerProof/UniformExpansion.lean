module

public import Obfuscation.Lib.CompilerProof.UniformCircuitBuilders
public import Obfuscation.Lib.CompilerProof.UniformGrowth
import Obfuscation.Lib.CircuitSize
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- Casting the output arity along an equality leaves the code unchanged. -/
@[simp]
theorem comapOutputs_cast_code {n m m' : ℕ} (c : def_circuit n m) (h : m' = m) :
    (c.comapOutputs (Fin.cast h)).code = c.code := by
  subst m'
  rfl

/-- The raw circuit of the wired step obtained by specializing the generator's public input. -/
def fixedStepCode (k : ℕ) (wiring : List Bool) (step : RawCode) : RawCode :=
  Circuit.compCode k step (Circuit.appendCode k (literalCode k wiring) (wiresCode 0 k))

@[simp]
theorem fixedStep_code {k : ℕ} (G : Generator k) (wiring : def_bits G.wiringWidth) :
    (G.fixedStep wiring).code = fixedStepCode k (List.ofFn wiring) G.step.code := by
  simp [Generator.fixedStep, fixPrefix, fixedStepCode, Circuit.code_comp, Circuit.code_append,
    wiresCode]

@[fun_prop]
theorem computable_fixedStepCode {α : Type} {input : α ↪ List Bool}
    {k : α → ℕ} {wiring : α → List Bool} {step : α → RawCode}
    (hk : ComputableInPolyTime k input encUnary)
    (hw : ComputableInPolyTime wiring input encBits)
    (hStep : ComputableInPolyTime step input Boolean.encCode) :
    ComputableInPolyTime (fun p => fixedStepCode (k p) (wiring p) (step p)) input Boolean.encCode := by
  have h := ComputableInPolyTime.unary_to_binary.comp hk
  polytime [fixedStepCode]

/-- One expansion layer combines two disjoint input blocks and places the
generator step before them. -/
def expandLayerCode (k : ℕ) (step branch : RawCode) : RawCode :=
  let left := remapCodeInputs k (2 * k) (wiresCode 0 k).2 branch
  let right := remapCodeInputs k (2 * k) (wiresCode k k).2 branch
  Circuit.compCode k (Circuit.appendCode (2 * k) left right) step

theorem expandFull_succ_code {k : ℕ} (step : def_circuit k (2 * k)) (h : ℕ) :
    (expandFull step (h + 1)).code = expandLayerCode k step.code (expandFull step h).code := by
  rw [expandFull, comapOutputs_cast_code, Circuit.code_comp, Circuit.code_append,
    mapInputs_code, mapInputs_code]
  simp [expandLayerCode, wiresCode, List.map_range_eq_ofFn]

@[fun_prop]
theorem computable_expandLayerCode {α : Type} {input : α ↪ List Bool}
    {k : α → ℕ} {step branch : α → RawCode}
    (hk : ComputableInPolyTime k input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hBranch : ComputableInPolyTime branch input Boolean.encCode) :
    ComputableInPolyTime (fun p => expandLayerCode (k p) (step p) (branch p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  have hK := unary_to_binary.comp hk
  have hK2 := binary_mul' (const 2) hK
  have hleft := computable_remapCodeInputs hK hK2 ((computable_wiresCode (const 0) hk).snd') hBranch
  have hright := computable_remapCodeInputs hK hK2 ((computable_wiresCode hK hk).snd') hBranch
  exact Circuit.computableInPolyTime_compCode hK
    (Circuit.computableInPolyTime_appendCode hK2 hleft hright) hStep

/-- The quotient that gives the number of required leaves before rounding to a power of two. -/
def desiredLeaves (k out : ℕ) : ℕ :=
  (out + (k - 1)) / k

@[fun_prop]
theorem computable_desiredLeaves {α : Type} {input : α ↪ List Bool} {k out : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hOut : ComputableInPolyTime out input encUnary) :
    ComputableInPolyTime (fun p => desiredLeaves (k p) (out p)) input encUnary := by
  polytime [desiredLeaves]

@[fun_prop]
theorem computable_expandHeight {α : Type} {input : α ↪ List Bool} {k out : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hOut : ComputableInPolyTime out input encUnary) :
    ComputableInPolyTime (fun p => expandHeight (k p) (out p)) input encUnary :=
  (ComputableInPolyTime.unary_clog_const 2).comp (computable_desiredLeaves hk hOut)

private theorem expansion_leaves_le (k out : ℕ) : 2 ^ expandHeight k out ≤ 2 * (out + k + 1) := by
  let q := desiredLeaves k out
  change 2 ^ Nat.clog 2 q ≤ _
  have hq : q ≤ out + k := (Nat.div_le_self _ _).trans (Nat.add_le_add_left (Nat.sub_le _ _) _)
  by_cases h : q ≤ 1
  · rw [Nat.clog_of_right_le_one h]
    omega
  · have hPos : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) (by omega)
    have hPred := Nat.pow_pred_clog_lt_self 2 (show 1 < q by omega)
    rw [← Nat.succ_pred_eq_of_pos hPos, pow_succ]
    omega

private theorem expandFull_size_le {k : ℕ} (step : def_circuit k (2 * k)) (h : ℕ) :
    (expandFull step h).size ≤ (2 ^ h - 1) * step.size := by
  induction h with
  | zero => simp [expandFull, Circuit.id]
  | succ h ih =>
    have hpow : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    simp only [expandFull, Circuit.comapOutputs_size, Circuit.size_comp, Circuit.size_append,
      Circuit.mapInputs_size]
    rw [pow_succ, show 2 ^ h * 2 - 1 = 1 + (2 ^ h - 1) + (2 ^ h - 1) by omega,
      Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- The polynomial cap used for expansion code even when the input is malformed.
It bounds the code for every prefix depth, including when no step is needed. -/
def expansionCodeLimit (k out gates : ℕ) : ℕ :=
  let leaves := 2 * (out + k + 1)
  let outputs := leaves * k
  rawCodeLimit (k + 2 * outputs + 3 * (leaves * gates)) k outputs

private theorem clipExpansion_eq {k out : ℕ} (step : def_circuit k (2 * k)) {h : ℕ}
    (hLevel : h ≤ expandHeight k out) :
    clipCode (expansionCodeLimit k out step.code.1.length) (expandFull step h).code =
      (expandFull step h).code := by
  let leaves := 2 * (out + k + 1)
  let outputs := leaves * k
  let cap := k + 2 * outputs + 3 * (leaves * step.size)
  have hLeaves : 2 ^ h ≤ leaves :=
    (Nat.pow_le_pow_right (by decide) hLevel).trans (expansion_leaves_le k out)
  have ho : 2 ^ h * k ≤ outputs := Nat.mul_le_mul_right _ hLeaves
  have hs : (expandFull step h).size ≤ leaves * step.size :=
    (expandFull_size_le step h).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _ |>.trans hLeaves))
  have hFull : circuitSize (expandFull step h) ≤ cap := calc
    _ ≤ k + 2 * (2 ^ h * k) + 3 * (leaves * step.size) := circuitSize_le_of_gateCount _ hs
    _ ≤ cap := by dsimp only [cap]; omega
  apply clipCode_eq ⟨expandFull step h, hFull⟩
  rw [expansionCodeLimit, Circuit.length_code_fst]
  unfold rawCodeLimit
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_left ho (cap + k)) 1) _)

/-- Compile the full expansion with a cap on every intermediate encoded circuit.
The cap is computed using only the requested width and the generator code length. -/
def boundedExpandFullCode (k out : ℕ) (step : RawCode) (h : ℕ) : RawCode :=
  let bound := expansionCodeLimit k out step.1.length
  (fun code => clipCode bound (expandLayerCode k step code))^[h] (clipCode bound (wiresCode 0 k))

theorem boundedExpandFullCode_eq {k out : ℕ} (step : def_circuit k (2 * k)) (h : ℕ)
    (hLevel : h ≤ expandHeight k out) :
    boundedExpandFullCode k out step.code h = (expandFull step h).code := by
  induction h with
  | zero =>
    simpa [boundedExpandFullCode, expandFull, comapOutputs_cast_code, wiresCode] using
      clipExpansion_eq (out := out) step (h := 0) (Nat.zero_le _)
  | succ h ih =>
    unfold boundedExpandFullCode
    rw [Function.iterate_succ_apply']
    have hprev : h ≤ expandHeight k out := (Nat.le_succ _).trans hLevel
    change clipCode _ (expandLayerCode k step.code (boundedExpandFullCode k out step.code h)) = _
    rw [ih hprev, ← expandFull_succ_code]
    exact clipExpansion_eq step hLevel

@[fun_prop]
theorem computable_boundedExpandFullCode {α : Type} {input : α ↪ List Bool}
    {k out h : α → ℕ} {step : α → RawCode}
    (hk : ComputableInPolyTime k input encUnary) (hOut : ComputableInPolyTime out input encUnary)
    (hh : ComputableInPolyTime h input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode) :
    ComputableInPolyTime (fun p => boundedExpandFullCode (k p) (out p) (step p) (h p))
      input Boolean.encCode := by
  open ComputableInPolyTime in
  have hLen := (length_list Boolean.encGate).comp hStep.fst'
  have hLim : ComputableInPolyTime (fun p => expansionCodeLimit (k p) (out p) (step p).1.length)
      input encUnary := by
    polytime [expansionCodeLimit]
  let param := encProd encUnary Boolean.encCode
  have hProj := ComputableInPolyTime.fst param Boolean.encCode
  exact computable_clipIterate (ctx := fun p => (k p, step p))
    (step := fun p code => expandLayerCode p.1 p.2 code)
    (hk.prod hStep) hh hLim (computable_wiresCode (ComputableInPolyTime.const 0) hk)
    (computable_expandLayerCode hProj.fst' hProj.snd' (ComputableInPolyTime.snd param Boolean.encCode))

/-- Raw-code expansion with the same trimming circuit as the named compiler. -/
def expandCode (k out : ℕ) (wiring : List Bool) (step : RawCode) : RawCode :=
  let h := expandHeight k out
  Circuit.compCode k (resizeCode (2 ^ h * k) out)
    (boundedExpandFullCode k out (fixedStepCode k wiring step) h)

@[simp]
theorem expandCircuit_code {k : ℕ} (G : Generator k) (wiring : def_bits G.wiringWidth) (out : ℕ) :
    (expandCircuit G wiring out).code = expandCode k out (List.ofFn wiring) G.step.code := by
  simp [expandCircuit, expandCode, Circuit.code_comp, ← fixedStep_code, boundedExpandFullCode_eq]

@[fun_prop]
theorem computable_expandCode {α : Type} {input : α ↪ List Bool} {k out : α → ℕ}
    {wiring : α → List Bool} {step : α → RawCode}
    (hk : ComputableInPolyTime k input encUnary)
    (hOut : ComputableInPolyTime out input encUnary) (hW : ComputableInPolyTime wiring input encBits)
    (hStep : ComputableInPolyTime step input Boolean.encCode) :
    ComputableInPolyTime (fun p => expandCode (k p) (out p) (wiring p) (step p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  have hDepth := computable_expandHeight hk hOut
  have hLeaves := unary_pow_clog_const (computable_desiredLeaves hk hOut) 2 2
  exact Circuit.computableInPolyTime_compCode (unary_to_binary.comp hk)
    (computable_resizeCode (unary_mul' hLeaves hk) hOut)
    (computable_boundedExpandFullCode hk hOut hDepth (computable_fixedStepCode hk hW hStep))

end Obfuscation.Compiler
