module

public import Obfuscation.Defs.Sharing.Simulation
public import Obfuscation.Lib.CircuitSize
import Obfuscation.Lib.CompilerProof.SizeCircuits
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Outside Lean: cslib's circuit wiring and composition laws (`Circuit.eval_wiring`,
`Circuit.eval_comp`, `Circuit.eval_append`, `Circuit.eval_mapInputs`) and
cslib-frontier's Boolean selector (`Boolean.eval_muxCircuit`). Uses Mathlib's
`Nat.cast_add` and `add_smul`, and Lean's `Nat.testBit_succ` and `Nat.testBit_zero`.
Checks the description-live group computation of the one-share simulator.
-/

public noncomputable section

namespace Obfuscation.Sharing

open Cslib Cslib.Circuits OpenPower

private def simWire {n o : ℕ} (read : Fin o → Fin n) : def_circuit n o :=
  Circuit.wiring Boolean.signature read

@[simp] private theorem eval_simWire {n o : ℕ} (read : Fin o → Fin n) (x : def_bits n) :
    evalCircuit (simWire read) x = x ∘ read := rfl

@[simp] private theorem cost_simWire {n o : ℕ} (read : Fin o → Fin n) :
    circuitGateCost (simWire read) = 0 := rfl

private abbrev PowerRegisters (n ell : ℕ) := n + (ell + (ell + ell))

private def powerRegisterInput {n ell : ℕ} (x : def_bits n) (base identity acc : def_bits ell) :
    def_bits (PowerRegisters n ell) := bitsAppend x (bitsAppend base (bitsAppend identity acc))

private def powerOriginal {n ell : ℕ} : Fin n → Fin (PowerRegisters n ell) := Fin.castAdd _
private def powerBase {n ell : ℕ} : Fin ell → Fin (PowerRegisters n ell) :=
  (Fin.natAdd n) ∘ Fin.castAdd (ell + ell)
private def powerZero {n ell : ℕ} : Fin ell → Fin (PowerRegisters n ell) :=
  Fin.natAdd n ∘ Fin.natAdd ell ∘ Fin.castAdd ell
private def powerAcc {n ell : ℕ} : Fin ell → Fin (PowerRegisters n ell) :=
  Fin.natAdd n ∘ Fin.natAdd ell ∘ Fin.natAdd ell

private theorem powerRegister_original {n ell : ℕ} (x : def_bits n) (base identity acc : def_bits ell) :
    powerRegisterInput x base identity acc ∘ powerOriginal = x := by
  funext j
  exact Fin.append_left x _ j

private theorem powerRegister_base {n ell : ℕ} (x : def_bits n) (base identity acc : def_bits ell) :
    powerRegisterInput x base identity acc ∘ powerBase = base := by
  funext j
  simp [powerRegisterInput, powerBase, Function.comp_apply, Fin.append_right, Fin.append_left]

private theorem powerRegister_zero {n ell : ℕ} (x : def_bits n) (base identity acc : def_bits ell) :
    powerRegisterInput x base identity acc ∘ powerZero = identity := by
  funext j
  simp [powerRegisterInput, powerZero, Function.comp_apply, Fin.append_right, Fin.append_left]

private theorem powerRegister_acc {n ell : ℕ} (x : def_bits n) (base identity acc : def_bits ell) :
    powerRegisterInput x base identity acc ∘ powerAcc = acc := by
  funext j
  exact (Fin.append_right x _ _).trans
    ((Fin.append_right base _ _).trans (Fin.append_right identity acc j))

private def groupPowerInit (F : def_pairing) (κ : ℕ) {n : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) :
    def_circuit n (PowerRegisters n (F.elementLength .two κ)) :=
  let ops := F.operations κ .two
  let initial := (ops.generator.mapInputs desc).append
    ((ops.zero.mapInputs desc).append (ops.zero.mapInputs desc))
  (simWire id).append initial

private def groupPowerStep (F : def_pairing) (κ : ℕ) {n : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) (bit : Fin n) :
    def_circuit (PowerRegisters n (F.elementLength .two κ))
      (PowerRegisters n (F.elementLength .two κ)) :=
  let readDesc := simWire (powerOriginal ∘ desc)
  let getBit := simWire (fun _ : Fin 1 => powerOriginal bit)
  let base := simWire powerBase
  let identity := simWire powerZero
  let acc := simWire powerAcc
  let summand := (Boolean.muxCircuit (F.elementLength .two κ)).comp
    (getBit.append (base.append identity))
  let double := (F.operations κ .two).add.comp (readDesc.append (acc.append acc))
  let next := (F.operations κ .two).add.comp (readDesc.append (double.append summand))
  (simWire powerOriginal).append (base.append (identity.append next))

private theorem maskPower_bit (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (a : ℕ) :
    maskPower F .two κ d (a / 2) + maskPower F .two κ d (a / 2) +
      (if a.testBit 0 then F.generator .two κ d else 0) = maskPower F .two κ d a := by
  by_cases ha : a % 2 = 1
  · have hb : a = a / 2 + a / 2 + 1 := by omega
    simp only [Nat.testBit_zero, ha, decide_true, ite_true]
    conv_rhs => rw [hb]
    simp [OpenPower.maskPower, bracketElement, Nat.cast_add, add_smul]
  · have hb : a = a / 2 + a / 2 := by omega
    simp only [Nat.testBit_zero, ha, decide_false]
    conv_rhs => rw [hb]
    simp [OpenPower.maskPower, bracketElement, Nat.cast_add, add_smul]

private theorem eval_groupPowerStep (F : def_pairing) (κ : ℕ) {n : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) (bit : Fin n)
    (d : F.Desc κ) (x : def_bits n) (hd : x ∘ desc = F.encodeDesc κ d)
    (a : ℕ) (hb : x bit = a.testBit 0) :
    evalCircuit (groupPowerStep F κ desc bit)
      (powerRegisterInput x (F.encode .two κ d (F.generator .two κ d))
        (F.encode .two κ d 0) (F.encode .two κ d (maskPower F .two κ d (a / 2)))) =
      powerRegisterInput x (F.encode .two κ d (F.generator .two κ d))
        (F.encode .two κ d 0) (F.encode .two κ d (maskPower F .two κ d a)) := by
  have hdesc : powerRegisterInput x (F.encode .two κ d (F.generator .two κ d))
        (F.encode .two κ d 0) (F.encode .two κ d (maskPower F .two κ d (a / 2))) ∘
          (powerOriginal ∘ desc) = F.encodeDesc κ d := by
    rw [← Function.comp_assoc, powerRegister_original, hd]
  have hbit : powerRegisterInput x (F.encode .two κ d (F.generator .two κ d))
        (F.encode .two κ d 0) (F.encode .two κ d (maskPower F .two κ d (a / 2))) ∘
          (fun _ : Fin 1 => powerOriginal bit) = fun _ => a.testBit 0 := by
    funext j
    exact (congrFun (powerRegister_original x _ _ _) bit).trans hb
  simp only [groupPowerStep, Circuit.eval_append, Circuit.eval_comp, eval_simWire, hdesc, hbit,
    powerRegister_original, powerRegister_base, powerRegister_zero, powerRegister_acc,
    PairingGroupCircuits.addCorrect, Boolean.eval_muxCircuit]
  have hg : (if a.testBit 0 then F.encode .two κ d (F.generator .two κ d)
      else F.encode .two κ d 0) = F.encode .two κ d (if a.testBit 0 then F.generator .two κ d else 0) := by
    split <;> rfl
  rw [hg]
  have hadd := (F.operations κ .two).addCorrect d
    (maskPower F .two κ d (a / 2) + maskPower F .two κ d (a / 2))
    (if a.testBit 0 then F.generator .two κ d else 0)
  simp only [evalCircuit, bitsAppend] at hadd
  rw [hadd, maskPower_bit]
  rfl

private def groupPowerLoop (F : def_pairing) (κ : ℕ) {n : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) : {width : ℕ} → (Fin width → Fin n) →
      def_circuit n (PowerRegisters n (F.elementLength .two κ))
  | 0, _ => groupPowerInit F κ desc
  | width + 1, digit => (groupPowerStep F κ desc (digit 0)).comp
      (groupPowerLoop F κ desc (fun i : Fin width => digit i.succ))

private theorem eval_groupPowerLoop (F : def_pairing) (κ : ℕ) {n : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) (d : F.Desc κ) (x : def_bits n)
    (hd : x ∘ desc = F.encodeDesc κ d) {width : ℕ} (digit : Fin width → Fin n)
    (a : ℕ) (ha : a < 2 ^ width) (hdigit : x ∘ digit = pairingNatWord width a) :
    evalCircuit (groupPowerLoop F κ desc digit) x =
      powerRegisterInput x (F.encode .two κ d (F.generator .two κ d))
        (F.encode .two κ d 0) (F.encode .two κ d (maskPower F .two κ d a)) := by
  induction width generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst a
    simp only [groupPowerLoop, groupPowerInit, Circuit.eval_append, Circuit.eval_mapInputs,
      eval_simWire, Function.comp_id, hd, PairingGroupCircuits.generatorCorrect,
      PairingGroupCircuits.zeroCorrect, maskPower, Nat.cast_zero, bracketElement, zero_smul]
    rfl
  | succ width ih =>
    have hhalf : a / 2 < 2 ^ width := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      rwa [← pow_succ]
    have hhigh : x ∘ (fun i : Fin width => digit i.succ) = pairingNatWord width (a / 2) := by
      funext j
      exact (congrFun hdigit j.succ).trans (Nat.testBit_succ _ _)
    simp only [groupPowerLoop, Circuit.eval_comp]
    have hprev := ih _ _ hhalf hhigh
    change (groupPowerLoop F κ desc (fun i : Fin width => digit i.succ)).eval
      Boolean.interpretation x = _ at hprev
    rw [hprev]
    exact eval_groupPowerStep F κ desc (digit 0) d x hd a (congrFun hdigit 0)

private theorem groupPowerLoop_cost (F : def_pairing) (κ : ℕ) {n : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) {width : ℕ} (digit : Fin width → Fin n) :
    circuitGateCost (groupPowerLoop F κ desc digit) ≤
      3 * F.gateBound κ + width * (2 * F.gateBound κ + (9 * F.elementLength .two κ + 3)) := by
  let ops := F.operations κ .two
  have hZero := (circuitGateCost_le_circuitSize ops.zero).trans ops.zeroSize
  have hGen := (circuitGateCost_le_circuitSize ops.generator).trans ops.generatorSize
  have hAdd := (circuitGateCost_le_circuitSize ops.add).trans ops.addSize
  have hMux := Compiler.gateCost_muxCircuit_le (F.elementLength .two κ)
  induction width with
  | zero =>
    simp only [groupPowerLoop, groupPowerInit, circuitGateCost_append, circuitGateCost_mapInputs,
      cost_simWire, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
    change circuitGateCost ops.generator + (circuitGateCost ops.zero + circuitGateCost ops.zero) ≤ _
    omega
  | succ width ih =>
    have prev := ih (fun i : Fin width => digit i.succ)
    simp only [groupPowerLoop, groupPowerStep, circuitGateCost_comp, circuitGateCost_append,
      cost_simWire, Nat.add_zero, Nat.zero_add]
    change circuitGateCost (groupPowerLoop F κ desc (fun i : Fin width => digit i.succ)) +
      (circuitGateCost ops.add + circuitGateCost (Boolean.muxCircuit (F.elementLength .two κ)) +
        circuitGateCost ops.add) ≤ _
    have step : circuitGateCost ops.add + circuitGateCost (Boolean.muxCircuit (F.elementLength .two κ)) +
        circuitGateCost ops.add ≤ 2 * F.gateBound κ + (9 * F.elementLength .two κ + 3) := by omega
    exact (Nat.add_le_add prev step).trans_eq (by ring)

/-- Return `[a]₂ - z` while keeping the encoded description live. The exponents
are read from a public-width little-endian field of input wires. -/
def oneShareMaskPowerCircuit (F : def_pairing) (κ : ℕ) {n width : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) (digit : Fin width → Fin n)
    (power : Fin (F.elementLength .two κ) → Fin n) : def_circuit n (F.elementLength .two κ) :=
  let descWires := simWire (powerOriginal ∘ desc)
  let z := (F.operations κ .two).neg.comp (descWires.append (simWire (powerOriginal ∘ power)))
  let add := (F.operations κ .two).add.comp (descWires.append ((simWire powerAcc).append z))
  add.comp (groupPowerLoop F κ desc digit)

theorem eval_oneShareMaskPowerCircuit (F : def_pairing) (κ : ℕ) {n width : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) (digit : Fin width → Fin n)
    (power : Fin (F.elementLength .two κ) → Fin n) (d : F.Desc κ)
    (x : def_bits n) (a : ℕ) (z : F.Carrier .two κ d)
    (hd : x ∘ desc = F.encodeDesc κ d) (ha : a < 2 ^ width)
    (hdigit : x ∘ digit = pairingNatWord width a) (hz : x ∘ power = F.encode .two κ d z) :
    evalCircuit (oneShareMaskPowerCircuit F κ desc digit power) x =
      F.encode .two κ d (maskPower F .two κ d a - z) := by
  simp only [oneShareMaskPowerCircuit, Circuit.eval_comp, Circuit.eval_append,
    eval_groupPowerLoop F κ desc d x hd digit a ha hdigit, eval_simWire,
    ← Function.comp_assoc, powerRegister_original, powerRegister_acc, hd, hz,
    PairingGroupCircuits.negCorrect, PairingGroupCircuits.addCorrect, sub_eq_add_neg]

/-- The zero and generator words initialize the registers. Each exponent digit uses
one word selector and two additions. Negation and addition implement the final subtraction. -/
theorem oneShareMaskPowerCircuit_cost (F : def_pairing) (κ : ℕ) {n width : ℕ}
    (desc : Fin (F.descriptionLength κ) → Fin n) (digit : Fin width → Fin n)
    (power : Fin (F.elementLength .two κ) → Fin n) :
    circuitGateCost (oneShareMaskPowerCircuit F κ desc digit power) ≤ 3 * F.gateBound κ +
      width * (9 * F.elementLength .two κ + 3) + (2 * (width + 1)) * F.gateBound κ := by
  have hl := groupPowerLoop_cost F κ desc digit
  let ops := F.operations κ .two
  have hNeg := (circuitGateCost_le_circuitSize ops.neg).trans ops.negSize
  have hAdd := (circuitGateCost_le_circuitSize ops.add).trans ops.addSize
  simp only [oneShareMaskPowerCircuit, circuitGateCost_comp, circuitGateCost_append,
    cost_simWire, Nat.zero_add, Nat.add_zero]
  change circuitGateCost (groupPowerLoop F κ desc digit) +
    (circuitGateCost ops.neg + circuitGateCost ops.add) ≤ _
  have finish : circuitGateCost ops.neg + circuitGateCost ops.add ≤ 2 * F.gateBound κ := by omega
  exact (Nat.add_le_add hl finish).trans_eq (by ring)

end Obfuscation.Sharing

end
