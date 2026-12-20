module

public import Obfuscation.Defs.FE
import CslibFrontier.Computability.Circuit.Boolean.Comparison

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

-- Fixed-width circuit codes in these checks reduce to several hundred bits.
set_option maxRecDepth 4096

private def wire {n : ℕ} (i : Fin n) : def_circuit n 1 :=
  Circuit.wiring Boolean.signature (fun _ => i)

private def projection (i : Fin 2) : BoundedCircuit 4 2 1 :=
  ⟨wire i, by change 4 ≤ 4; exact le_rfl⟩

private theorem projection_only (f : BoundedCircuit 4 2 1) : ∃ i, f = projection i := by
  obtain ⟨⟨program, outputs⟩, fits⟩ := f
  rename_i g
  change 2 + 1 + g + 1 + _ ≤ 4 at fits
  have hg : g = 0 := by omega
  subst g
  cases program
  cases hout : outputs 0 with
  | input i =>
    refine ⟨i, Subtype.ext ?_⟩
    have h : outputs = fun _ => .input i := funext fun j => by
      rw [show j = 0 from Subsingleton.elim _ _, hout]
    cases h
    rfl
  | gate i => exact Fin.elim0 i

private def choiceBit : Fin (codeLength 4 2 1) := ⟨3, by decide⟩

private theorem codeChoice (i : Fin 2) : (if def_code (projection i) choiceBit then 1 else 0) = i := by
  fin_cases i <;> decide

private def choose {n o : ℕ} (selector : Fin n) (low high : def_circuit n o) : def_circuit n o :=
  (Boolean.muxCircuit o).comp ((wire selector).append (high.append low))

private theorem choose_eval {n o : ℕ} (selector : Fin n) (low high : def_circuit n o)
    (x : def_bits n) :
    evalCircuit (choose selector low high) x = if x selector then evalCircuit high x
      else evalCircuit low x := by
  simp only [evalCircuit, choose, Circuit.eval_comp, Circuit.eval_append]
  exact Boolean.eval_muxCircuit (x selector) _ _

private def fixedWord (n : ℕ) {o : ℕ} (word : def_bits o) : def_circuit n o :=
  ((constBitCircuit n false).append (constBitCircuit n true)).comapOutputs
    (fun i => if word i then 1 else 0)

private def wordChoice {n o : ℕ} (selector : Fin n) (a b : def_bits o) : def_circuit n o :=
  let low : Program Boolean.signature n 1 := .gate .empty ⟨.const false, Fin.elim0⟩
  let high := low.gate ⟨.const true, Fin.elim0⟩
  ⟨high.gate ⟨.not, fun _ => .input selector⟩, fun i =>
    match a i, b i with
    | false, false => .gate 0
    | false, true => .input selector
    | true, false => .gate 2
    | true, true => .gate 1⟩

private theorem wordChoice_eval {n o : ℕ} (selector : Fin n) (a b : def_bits o) (x : def_bits n) :
    evalCircuit (wordChoice selector a b) x = if x selector then b else a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> cases hx : x selector <;>
    simp [wordChoice, evalCircuit, Circuit.eval, ha, hb, hx] <;>
      first | rfl | change Bool.not (x selector) = _; simp [hx]

-- Joint publishes the code of the chosen projection. The ciphertext is only its value.
private abbrev trivialFE : def_fe_1key 1 2 4 1 where
  pkLen := codeLength 4 2 1
  keyLen := 0
  ctLen := 1
  joint := ⟨0, Circuit.id Boolean.signature _⟩
  enc := ⟨0, choose (Fin.castAdd 2 choiceBit)
    (wire (Fin.natAdd (codeLength 4 2 1) (0 : Fin 2)))
    (wire (Fin.natAdd (codeLength 4 2 1) (1 : Fin 2)))⟩
  dec := Circuit.id Boolean.signature _
  compileEnc := fun pk => wire (if pk choiceBit then 1 else 0)
  encSizeCap := 4
  comp := wordChoice choiceBit (def_code (projection 0)) (def_code (projection 1))

private theorem trivial_pk (f : BoundedCircuit 4 2 1) (j : def_bits 0) :
    (FEJoint trivialFE f j).1 = def_code f := by
  let leftAppend (n : ℕ) (x : def_bits n) (r : def_bits 0) :
      bitsLeft (bitsAppend x r) = x := funext fun i => Fin.append_left x r i
  exact leftAppend _ (def_code f) j

private theorem trivial_enc (pk : def_bits (codeLength 4 2 1)) (x : def_bits 2) (r : def_bits 0) :
    FEEnc trivialFE pk x r = evalCircuit (trivialFE.compileEnc pk) x := by
  unfold FEEnc def_algo.run
  rw [choose_eval]
  change (if Fin.append (Fin.append pk x) r (Fin.castAdd 0 (Fin.castAdd 2 choiceBit)) then
     (fun _ => Fin.append (Fin.append pk x) r (Fin.castAdd 0 (Fin.natAdd _ (1 : Fin 2))))
   else (fun _ => Fin.append (Fin.append pk x) r (Fin.castAdd 0 (Fin.natAdd _ (0 : Fin 2))))) = _
  simp only [Fin.append_left, Fin.append_right]
  cases pk choiceBit <;> rfl

private theorem trivial_enc_f (f : BoundedCircuit 4 2 1) (x : def_bits 2) (j r : def_bits 0) :
    FEEnc trivialFE (FEJoint trivialFE f j).1 x r = evalCircuit f.val x := by
  obtain ⟨i, rfl⟩ := projection_only f
  rw [trivial_pk, trivial_enc]
  change evalCircuit (wire (if def_code (projection i) choiceBit then 1 else 0)) x =
    evalCircuit (projection i).val x
  rw [codeChoice]
  rfl

private theorem trivial_dec (key : def_bits 0) (ct : def_bits 1) :
    FEDec trivialFE key ct = ct := by
  funext i
  have hi : i = Fin.natAdd 0 i := Fin.ext (by simp)
  change Fin.append key ct i = ct i
  exact (congrArg (Fin.append key ct) hi).trans (Fin.append_right key ct i)

private theorem trivial_correct : FECorrect trivialFE := by
  intro f x j r
  change FEDec trivialFE (FEJoint trivialFE f j).2
    (FEEnc trivialFE (FEJoint trivialFE f j).1 x r) = _
  rw [trivial_dec, trivial_enc_f]

private theorem trivial_efficient : FEEfficient trivialFE 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro f j
  dsimp only
  rw [trivial_pk]
  obtain ⟨i, rfl⟩ := projection_only f
  change ∃ h : circuitSize (wire (if def_code (projection i) choiceBit then 1 else 0)) ≤ 4, _
  fin_cases i <;> refine ⟨by decide, ?_⟩ <;> rw [wordChoice_eval] <;> rfl

private def malformedComp : def_fe_1key 1 2 4 1 :=
  { trivialFE with comp := fixedWord _ (fun _ => false) }

-- A circuit of the right width still has to print the issued encryption circuit's code.
example : ¬FEEfficient malformedComp 4 := by
  intro efficient
  obtain ⟨_, prints⟩ := efficient.2.2.2.2.2 (projection 1) Fin.elim0
  have bit := congrFun prints choiceBit
  change false = true at bit
  cases bit

example (t : ℕ) : FECorrect trivialFE ∧ FESelective trivialFE t 0 ∧ FEEfficient trivialFE 4 := by
  refine ⟨trivial_correct, ?_, trivial_efficient⟩
  intro f x₀ x₁ same D _
  have sameView : FEView trivialFE f x₀ = FEView trivialFE f x₁ := by
    simp only [FEView, trivial_enc_f, same]
  rw [sameView, def_adv, Game.advantage_self]

-- Revealing the entire circuit code exceeds the fully succinct budget.
example : ¬FESuccinct trivialFE 2 1 := by
  intro h
  have tooLong := h.2.2.1
  change (codeLength 4 2 1 : ℝ) ≤ FEBudget 1 2 4 2 1 at tooLong
  norm_num [FEBudget, codeLength, codeWordBound, wireFrameLength, show Nat.log2 6 = 2 by decide]
    at tooLong

-- With zero outputs, returning the function code as the key still gives a correct, secure
-- scheme at arbitrarily large function caps. Publishing the code is not succinct.
private noncomputable def codePublishingFE (tau : ℕ) : def_fe_1key 1 2 tau 0 := by
  classical
  exact
    { pkLen := codeLength tau 2 0
      keyLen := 0
      ctLen := 0
      joint := ⟨0, Circuit.id Boolean.signature _⟩
      enc := ⟨0, Circuit.wiring Boolean.signature Fin.elim0⟩
      dec := Circuit.wiring Boolean.signature Fin.elim0
      compileEnc := fun pk =>
        if h : ∃ f : BoundedCircuit tau 2 0, def_code f = pk then (Classical.choose h).val
        else Circuit.wiring Boolean.signature Fin.elim0
      encSizeCap := tau
      comp := Circuit.id Boolean.signature _ }

private theorem codePublishing_pk (tau : ℕ) (f : BoundedCircuit tau 2 0) (j : def_bits 0) :
    (FEJoint (codePublishingFE tau) f j).1 = def_code f :=
  funext fun i => Fin.append_left (def_code f) j i

example (tau t : ℕ) : FECorrect (codePublishingFE tau) ∧ FESelective (codePublishingFE tau) t 0 ∧
    FEEfficient (codePublishingFE tau) 8 := by
  classical
  refine ⟨fun _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
  · intro f x₀ x₁ _ D _
    have sameView : FEView (codePublishingFE tau) f x₀ = FEView (codePublishingFE tau) f x₁ := by
      unfold FEView
      congr 1
      funext j
      dsimp only
      congr 1
      funext r
      have h : FEEnc (codePublishingFE tau) (FEJoint (codePublishingFE tau) f j).1 x₀ r =
          FEEnc (codePublishingFE tau) (FEJoint (codePublishingFE tau) f j).1 x₁ r :=
        funext fun i => Fin.elim0 i
      rw [h]
    rw [sameView, def_adv, Game.advantage_self]
  · let w := codeLength tau 2 0
    have hcode : w ≤ 128 * (tau + 3) ^ 2 := codeLength_polynomial tau 2 0
    have cube : 384 ≤ (tau + 3) ^ 6 := calc
      384 ≤ 3 ^ 6 := by decide
      _ ≤ (tau + 3) ^ 6 := Nat.pow_le_pow_left (by omega) _
    have hsize : 3 * w ≤ (tau + 3) ^ 8 := calc
      3 * w ≤ 384 * (tau + 3) ^ 2 := by omega
      _ ≤ (tau + 3) ^ 6 * (tau + 3) ^ 2 := Nat.mul_le_mul_right _ cube
      _ = (tau + 3) ^ 8 := (pow_add _ 6 2).symm
    have bound : 3 * w ≤ (1 + 2 + tau) ^ 8 := by simpa [Nat.add_comm 3 tau] using hsize
    have hident : circuitSize (Circuit.id Boolean.signature w) ≤ (1 + 2 + tau) ^ 8 := by
      change w + w + 0 + w + 0 ≤ _
      omega
    refine ⟨hident, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hident, ?_⟩
    intro f j
    let pk := (FEJoint (codePublishingFE tau) f j).1
    change ∃ h : circuitSize ((codePublishingFE tau).compileEnc pk) ≤ tau,
      pk = def_code (⟨(codePublishingFE tau).compileEnc pk, h⟩ : BoundedCircuit tau 2 0)
    rw [show pk = def_code f from codePublishing_pk tau f j]
    have admitted : ∃ g : BoundedCircuit tau 2 0, def_code g = def_code f := ⟨f, rfl⟩
    have hc : (codePublishingFE tau).compileEnc (def_code f) = f.val := by
      change (if h : ∃ g : BoundedCircuit tau 2 0, def_code g = def_code f then
        (Classical.choose h).val else Circuit.wiring Boolean.signature Fin.elim0) = _
      rw [dite_eq_left admitted, code_injective (Classical.choose_spec admitted)]
    refine ⟨by rw [hc]; exact f.property, congrArg def_code (Subtype.ext hc.symm)⟩

private theorem codeLength_ge_cap (tau : ℕ) : tau ≤ codeLength tau 2 0 := by
  dsimp only [codeLength, codeWordBound]
  have hmul : tau ≤ tau * (2 * (7 + 2 * wireFrameLength tau 2) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

example (tau : ℕ) (large : 26 ≤ tau) : ¬FESuccinct (codePublishingFE tau) 2 1 := by
  intro h
  have hpk := h.2.2.1
  change (codeLength tau 2 0 : ℝ) ≤ FEBudget 1 2 tau 2 1 at hpk
  have small : codeLength tau 2 0 ≤ 25 := by
    norm_num [FEBudget] at hpk
    exact_mod_cast hpk
  have long := codeLength_ge_cap tau
  omega

private theorem halfBudget (tau : ℕ) : FEBudget 1 2 tau 2 (1 / 2) = 25 * √(tau : ℝ) := by
  unfold FEBudget
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  norm_num

private theorem halfBudgetFour : FEBudget 1 2 4 2 (1 / 2) = 50 := by
  have root : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [halfBudget]
  norm_num [root]

-- Even with a square-root saving, the published code grows faster than the budget.
example (tau : ℕ) (large : 626 ≤ tau) : ¬FESuccinct (codePublishingFE tau) 2 (1 / 2) := by
  intro h
  have hpk := h.2.2.1
  change (codeLength tau 2 0 : ℝ) ≤ FEBudget 1 2 tau 2 (1 / 2) at hpk
  have above : (626 : ℝ) ≤ (tau : ℝ) := by exact_mod_cast large
  have rootLarge : (25 : ℝ) < √(tau : ℝ) :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have growth : FEBudget 1 2 tau 2 (1 / 2) < (codeLength tau 2 0 : ℝ) := calc
    FEBudget 1 2 tau 2 (1 / 2) = 25 * √(tau : ℝ) := halfBudget tau
    _ < √(tau : ℝ) * √(tau : ℝ) :=
      mul_lt_mul_of_pos_right rootLarge ((by norm_num : (0 : ℝ) < 25).trans rootLarge)
    _ = (tau : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg tau)
    _ ≤ (codeLength tau 2 0 : ℝ) := by exact_mod_cast codeLength_ge_cap tau
  exact (not_le_of_gt growth) hpk

private def wrongDec : def_fe_1key 1 2 4 1 :=
  { trivialFE with dec := constBitCircuit 1 true }

example : ¬FECorrect wrongDec := by
  intro h
  have wrong := congrFun (h (projection 0) (fun _ => false) Fin.elim0 Fin.elim0) 0
  change true = false at wrong
  cases wrong

-- The leaky scheme puts the selected wire in the key and sends the entire plaintext.
private abbrev leakyFE (publicWidth : ℕ) : def_fe_1key 1 2 4 1 where
  pkLen := publicWidth
  keyLen := 1
  ctLen := 2
  joint := ⟨0, (fixedWord (codeLength 4 2 1) (fun _ : Fin publicWidth => false)).append
    (wire choiceBit)⟩
  enc := ⟨0, Circuit.wiring Boolean.signature (Fin.natAdd publicWidth)⟩
  dec := choose 0 (wire 1) (wire 2)
  compileEnc := fun _ => Circuit.id Boolean.signature 2
  encSizeCap := 6
  comp := fixedWord publicWidth (def_code (⟨Circuit.id Boolean.signature 2, by decide⟩ :
    BoundedCircuit 6 2 2))

private theorem leaky_enc (w : ℕ) (pk : def_bits w) (x : def_bits 2) (r : def_bits 0) :
    FEEnc (leakyFE w) pk x r = x := by
  funext i
  change Fin.append (Fin.append pk x) r (Fin.castAdd 0 (Fin.natAdd w i)) = x i
  rw [Fin.append_left, Fin.append_right]

private theorem leaky_key (w : ℕ) (f : BoundedCircuit 4 2 1) (j : def_bits 0) :
    (FEJoint (leakyFE w) f j).2 0 = def_code f choiceBit := by
  unfold FEJoint def_algo.run
  simp only [evalCircuit, Circuit.eval_append, bitsRight, Fin.append_right]
  exact Fin.append_left (def_code f) j choiceBit

private theorem leaky_correct (w : ℕ) : FECorrect (leakyFE w) := by
  intro f x j r
  change FEDec (leakyFE w) (FEJoint (leakyFE w) f j).2
    (FEEnc (leakyFE w) (FEJoint (leakyFE w) f j).1 x r) = _
  rw [leaky_enc]
  unfold FEDec
  rw [choose_eval]
  change (if (FEJoint (leakyFE w) f j).2 0 then (fun _ => x 1) else (fun _ => x 0)) = _
  rw [leaky_key]
  obtain ⟨i, rfl⟩ := projection_only f
  fin_cases i <;> rfl

private theorem leaky_succinct (w : ℕ) (delta : ℝ) (positive : 0 < delta) (atMostOne : delta ≤ 1)
    (publicFits : (w : ℝ) ≤ FEBudget 1 2 4 2 delta) (circuitFits : 6 ≤ FEBudget 1 2 4 2 delta) :
    FESuccinct (leakyFE w) 2 delta := by
  refine ⟨positive, atMostOne, publicFits, ?_, ?_, ?_⟩
  · exact (by norm_num : (2 : ℝ) ≤ 6).trans circuitFits
  · change ((0 : ℕ) : ℝ) ≤ FEBudget 1 2 4 2 delta
    exact (by norm_num : ((0 : ℕ) : ℝ) ≤ 6).trans circuitFits
  · intro f j
    refine ⟨circuitFits, fun x r => ?_⟩
    change (fun i => Fin.append x r (Fin.castAdd 0 i)) = _
    simpa only [Fin.append_left] using
      (leaky_enc w (FEJoint (leakyFE w) f j).1 x r).symm

example : FECorrect (leakyFE 1) ∧ FESuccinct (leakyFE 1) 2 1 :=
  ⟨leaky_correct _, leaky_succinct 1 1 (by norm_num) le_rfl
    (by norm_num [FEBudget]) (by norm_num [FEBudget])⟩

-- The public-key length meets the half-saving budget exactly.
example : FESuccinct (leakyFE 50) 2 (1 / 2) :=
  leaky_succinct 50 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num [halfBudgetFour]) (by norm_num [halfBudgetFour])

example : ¬FESuccinct (leakyFE 50) 2 1 := by
  intro h
  have tooWide := h.2.2.1
  change (50 : ℝ) ≤ FEBudget 1 2 4 2 1 at tooWide
  norm_num [FEBudget] at tooWide

example : ¬FESuccinct (leakyFE 26) 2 1 := by
  intro h
  have tooWide := h.2.2.1
  change (26 : ℝ) ≤ FEBudget 1 2 4 2 1 at tooWide
  norm_num [FEBudget] at tooWide

private def zeroFE (ciphertextWidth coins : ℕ) : def_fe_1key 1 2 4 1 where
  pkLen := 0
  keyLen := 0
  ctLen := ciphertextWidth
  joint := ⟨0, Circuit.wiring Boolean.signature Fin.elim0⟩
  enc := ⟨coins, fixedWord _ (fun _ => false)⟩
  dec := constBitCircuit _ false
  compileEnc := fun _ => fixedWord _ (fun _ => false)
  encSizeCap := 0
  comp := fixedWord _ (fun _ => false)

example : ¬FESuccinct (zeroFE 51 0) 2 (1 / 2) := by
  intro h
  have tooLong := h.2.2.2.1
  change (51 : ℝ) ≤ FEBudget 1 2 4 2 (1 / 2) at tooLong
  norm_num [halfBudgetFour] at tooLong

example : ¬FESuccinct (zeroFE 1 51) 2 (1 / 2) := by
  intro h
  have tooLong := h.2.2.2.2.1
  change (51 : ℝ) ≤ FEBudget 1 2 4 2 (1 / 2) at tooLong
  norm_num [halfBudgetFour] at tooLong

-- For the projection onto bit zero, bit one is visible in an equal-image challenge.
example (eps : ℝ≥0) (hsmall : eps < 1) : ¬FESelective (leakyFE 1) 6 eps := by
  intro secure
  let x₀ : def_bits 2 := ![false, false]
  let x₁ : def_bits 2 := ![false, true]
  let D : def_circuit 4 1 := wire 3
  have tested := secure (projection 0) x₀ x₁ rfl D (by change circuitSize (wire (3 : Fin 4)) ≤ 6; decide)
  have view (x : def_bits 2) :
      testGame D (FEView (leakyFE 1) (projection 0) x) = PMF.pure (x 1) := by
    unfold testGame FEView
    rw [PMF.map_bind]
    simp only [PMF.map_comp]
    have reads (j : def_bits 0) :
        ((fun word => evalCircuit D word 0) ∘ fun r : def_bits 0 =>
          bitsAppend (bitsAppend (FEJoint (leakyFE 1) (projection 0) j).1
            (FEJoint (leakyFE 1) (projection 0) j).2)
            (FEEnc (leakyFE 1) (FEJoint (leakyFE 1) (projection 0) j).1 x r)) =
        fun _ => x 1 := by
      funext r
      dsimp only [Function.comp_apply]
      rw [leaky_enc]
      rfl
    simp only [reads, PMF.bind_const]
    exact PMF.map_const _ _
  have gap : def_adv D (FEView (leakyFE 1) (projection 0) x₀)
      (FEView (leakyFE 1) (projection 0) x₁) = 1 := by
    rw [def_adv, view, view, Game.advantage_comm]
    change Game.advantage (PMF.pure true) (PMF.pure false) = 1
    simp [Game.advantage_pure_false, Game.succProbability]
  rw [gap] at tested
  exact (not_le_of_gt hsmall) tested

end Obfuscation.Sanity
