module

public import Obfuscation.Lib.FE1.TerminalMachineCircuits
public import Obfuscation.Lib.FE1.LiveOrderFormScalar
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
Outside Lean: cslib-frontier's `ComputableInPolyTime.bitsLow`,
`bitsCons`, `intBin_isNeg`, `intBin_natAbs`, and fixed-width low-bit
encoding; Mathlib's integer sign and magnitude facts.
Checks polynomial-size signed coefficient words and their field values,
including comparison with the integer coefficient whenever it fits.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Encoding Turing.MultiTapeTM ExpGarbling

/-- The sign bit followed by a fixed-width little-endian magnitude. -/
def terminalIntegerWord (w : ℕ) (z : ℤ) : def_bits (1 + w) :=
  Fin.append (fun _ => decide (z < 0)) (SPRG.binaryField w z.natAbs)

private theorem terminalIntegerWord_list (w : ℕ) (z : ℤ) :
    List.ofFn (terminalIntegerWord w z) = decide (z < 0) :: BitString.lowBits w z.natAbs := by
  rw [terminalIntegerWord, List.ofFn_fin_append]
  change [decide (z < 0)] ++ List.ofFn (SPRG.binaryField w z.natAbs) = _
  unfold SPRG.binaryField
  rw [← BitString.lowBits_eq_ofFn_equivFin_symm, BitString.lowBits_mod_two_pow]
  rfl

def TerminalIntegerGateCost (c d advice input width : ℕ) : ℕ :=
  (1 + width) * (c * (4 * (2 * advice + 1 + width) + 2 * (1 + width) + input + 4) ^ d + 2)

/-- Supply the width as unary advice to one machine for every circuit instance. -/
theorem exists_terminalIntegerCircuits {A : Type} {enc : A ↪ List Bool}
    {run : A × List Bool → ℤ}
    (hRun : ComputableInPolyTime run (encProd enc Turing.MultiTapeTM.encBits) encIntBin) :
    ∃ c d : ℕ, ∀ (advice : A) (n w : ℕ), ∃ circ : def_circuit n (1 + w),
      circ.size ≤ TerminalIntegerGateCost c d (enc advice).length n w ∧
      ∀ x, evalCircuit circ x = terminalIntegerWord w (run (advice, List.ofFn x)) := by
  let a := ComputableInPolyTime.fst (encProd enc encUnary) Turing.MultiTapeTM.encBits
  let x := ComputableInPolyTime.snd (encProd enc encUnary) Turing.MultiTapeTM.encBits
  let z := hRun.comp (a.fst'.prod x)
  let word := ComputableInPolyTime.bitsCons (ComputableInPolyTime.intBin_isNeg.comp z)
    (ComputableInPolyTime.bitsLow a.snd' (ComputableInPolyTime.intBin_natAbs.comp z))
  obtain ⟨c, d, circuits⟩ := exists_terminalMachineCircuits word
  refine ⟨c, d, fun advice n w => ?_⟩
  obtain ⟨circ, hCost, hEval⟩ := circuits (advice, w) n (1 + w)
  refine ⟨circ, ?_, fun input => ?_⟩
  · simpa only [TerminalIntegerGateCost, length_encProd, encUnary_apply, List.length_replicate] using hCost
  · rw [hEval]
    change BitString.ofList (1 + w) (decide (run (advice, List.ofFn input) < 0) ::
      BitString.lowBits w (run (advice, List.ofFn input)).natAbs) = _
    rw [← terminalIntegerWord_list, BitString.ofList_ofFn]

/-- Interpret the fixed-width magnitude at the live field, using the full integer's sign. -/
def terminalIntegerScalar {α : Type} {n κ : ℕ} {F : def_pairing} {src : α → def_bits n}
    (K : QuadProcessor F κ src) (w : ℕ) (x : α) (z : ℤ) : K.Scalar x :=
  if z < 0 then -((z.natAbs % 2 ^ w : ℕ) : K.Scalar x) else ((z.natAbs % 2 ^ w : ℕ) : K.Scalar x)

theorem terminalIntegerScalar_eq {α : Type} {n κ w : ℕ} {F : def_pairing} {src : α → def_bits n}
    (K : QuadProcessor F κ src) (x : α) (z : ℤ) (fits : z.natAbs < 2 ^ w) :
    terminalIntegerScalar K w x z = (z : K.Scalar x) := by
  unfold terminalIntegerScalar
  rw [Nat.mod_eq_of_lt fits]
  by_cases h : z < 0
  · have ha : (z.natAbs : ℤ) = -z := by
      simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (show 0 ≤ -z by omega)
    have he := congrArg (fun a : ℤ => (a : K.Scalar x)) ha
    simp only [Int.cast_natCast, Int.cast_neg] at he
    rw [ite_eq_left h, he, neg_neg]
  · have he := congrArg (fun a : ℤ => (a : K.Scalar x)) (Int.natAbs_of_nonneg (Int.not_lt.mp h))
    simp only [Int.cast_natCast] at he
    rw [ite_eq_right h, he]

/-- Use a bounded live sign-and-magnitude word at the native group description. -/
theorem terminalIntegerScalar_computes {α : Type} {n κ w cost : ℕ} {F : def_pairing}
    {src : α → def_bits n} (K : QuadProcessor F κ src) (z : α → ℤ)
    (read : QuadComputes src (fun x => terminalIntegerWord w (z x)) cost) :
    K.ScalarComputes (fun x => terminalIntegerScalar K w x (z x))
      (liveOrderFormScalarCost F κ w cost cost) := by
  let c := cost + rootWordDrawCost F κ w
  have sign : QuadComputes src (fun x (_ : Fin 1) => decide (z x < 0)) cost :=
    (read.select (Fin.castAdd w)).eq_output (fun x => funext fun i => Fin.append_left _ _ i)
  have mag : QuadComputes src (fun x => SPRG.binaryField w (z x).natAbs) cost :=
    (read.select (Fin.natAdd 1)).eq_output (fun x => funext fun i => Fin.append_right _ _ i)
  have positive : K.ScalarComputes (fun x => ((z x).natAbs % 2 ^ w : ℕ)) c := by
    have h := (K.scalarWord mag).eq_output
      (f' := fun x => F.encodeScalar κ (K.desc x) ((z x).natAbs % 2 ^ w : ℕ)) (fun x => by
        simp only [modPDraw, SPRG.binaryField, Equiv.apply_symm_apply])
    simpa only [c, rootWordDrawCost, Nat.add_assoc] using h
  have negative := K.scalarSub K.scalarZero positive
  refine ((sign.mux negative positive).eq_output (fun x => ?_)).budget ?_
  · by_cases h : z x < 0 <;> simp [h, terminalIntegerScalar, zero_sub]
  · unfold liveOrderFormScalarCost
    dsimp only [c, Nat.zero_add]
    omega

end Obfuscation.FE1

end
