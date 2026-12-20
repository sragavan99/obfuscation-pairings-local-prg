module

public import Obfuscation.Defs.FE1.MainPrimitives
import Obfuscation.Lib.SPRG.GeneratorExpansion
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
Checks that the symmetric decryptor's path reads the same bit as the
lexicographically ordered expansion, and derives exact decryption.
Outside Lean: CslibFrontier.Crypto.Computational.GGM.Circuit
(GGM.evalBits_zero, GGM.evalBits_succ), Mathlib.Data.Nat.Log
(Nat.le_pow_clog), and Lean core (Nat.testBit_lt_two_pow,
Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow_add_gt).
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Crypto Obfuscation.SPRG Obfuscation.Theorem

private theorem treeLeaves_getD_eq_path {k : ℕ} (step : def_prg k) (hk : 0 < k)
    (d : ℕ) (seed : def_bits k) (i : ℕ) (hi : i < 2 ^ d * k) :
    (treeLeaves step seed d).getD i false =
      def_tree step seed (fun b : Fin d => (i / k).testBit (d - 1 - b.val))
        ⟨i % k, Nat.mod_lt _ hk⟩ := by
  induction d generalizing seed i with
  | zero =>
    have hi' : i < k := by simpa using hi
    simp only [treeLeaves, GGM.evalBits_zero, List.getD_ofFn_of_lt _ hi', Nat.mod_eq_of_lt hi']
  | succ d ih =>
    let left := BitString.block (evalCircuit step seed) 0
    let right := BitString.block (evalCircuit step seed) 1
    change _ = GGM.evalBits (prgGenerator step) seed
      (fun b : Fin (d + 1) => (i / k).testBit (d + 1 - 1 - b.val)) _
    rw [GGM.evalBits_succ]
    change ((treeLeaves step left d) ++ (treeLeaves step right d)).getD i false =
      GGM.evalBits (prgGenerator step)
        (BitString.block (evalCircuit step seed)
          (finTwoEquiv.symm ((i / k).testBit (d + 1 - 1 - (0 : Fin (d + 1)).val))))
        (Fin.tail (fun b : Fin (d + 1) => (i / k).testBit (d + 1 - 1 - b.val)))
        ⟨i % k, Nat.mod_lt _ hk⟩
    have hTail : Fin.tail (fun b : Fin (d + 1) => (i / k).testBit (d + 1 - 1 - b.val)) =
        fun b : Fin d => (i / k).testBit (d - 1 - b.val) := by
      funext b
      simp only [Fin.tail, Fin.val_succ]
      congr 1
      omega
    rw [hTail]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    by_cases hLeft : i < 2 ^ d * k
    · have hQuot := (Nat.div_lt_iff_lt_mul hk).2 hLeft
      rw [List.getD_append _ _ _ _ (by rwa [treeLeaves_length]),
        Nat.testBit_lt_two_pow hQuot]
      exact ih left i hLeft
    · let j := i - 2 ^ d * k
      have hsum : i = j + 2 ^ d * k := by omega
      have hright : j < 2 ^ d * k := by
        rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2 k, ← Nat.mul_assoc, Nat.mul_two] at hi
        omega
      have hDiv : i / k = j / k + 2 ^ d := by
        rw [hsum, Nat.add_mul_div_right _ _ hk]
      have hMod : i % k = j % k := by
        rw [hsum, Nat.add_mul_mod_self_right]
      have hQuot := (Nat.div_lt_iff_lt_mul hk).2 hright
      have hTest : (i / k).testBit d = true := by
        rw [hDiv, Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hQuot]
        decide
      have hTailRight : (fun b : Fin d => (i / k).testBit (d - 1 - b.val)) =
          fun b : Fin d => (j / k).testBit (d - 1 - b.val) := by
        funext b
        have hb : d - 1 - b.val < d := by have := b.isLt; omega
        rw [hDiv, Nat.add_comm, Nat.testBit_two_pow_add_gt hb]
      rw [List.getD_append_right _ _ _ _ (by simpa only [treeLeaves_length] using Nat.le_of_not_gt hLeft),
        treeLeaves_length, hTest, hTailRight]
      have hj := ih right j hright
      exact hj.trans (congrArg (GGM.evalBits (prgGenerator step) right
        (fun b : Fin d => (j / k).testBit (d - 1 - b.val))) (Fin.ext hMod.symm))

/-- The pad bit read by the frozen path evaluator equals the bit in the full expansion. -/
theorem symDecryptBit_eq_xor_expand {m out qId h k width length : ℕ} (D : AtLength m out)
    (step : def_bits (h * D.indexWidth) → def_prg k) (hk : 0 < k)
    (coinFit : D.idSampler.coins ≤ qId) (keyFit : symKeyWidth qId h k ≤ width)
    (key : def_bits width) (cipherBit : Bool) (j : Fin length) :
    symDecryptBit D step hk coinFit keyFit key cipherBit j =
      (cipherBit ^^ treeExpand (step (symKeyMaterial D coinFit keyFit key).1)
        (symKeyMaterial D coinFit keyFit key).2 length j) := by
  have hCeil : length ≤ ((length + k - 1) / k) * k := by
    have hdiv := Nat.mod_add_div (length + k - 1) k
    have hmod := Nat.mod_lt (length + k - 1) hk
    rw [Nat.mul_comm k] at hdiv
    omega
  have hLength : length ≤ 2 ^ treeExpansionDepth k length * k :=
    hCeil.trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
  let material := symKeyMaterial D coinFit keyFit key
  let G := step material.1
  exact congrArg (Bool.xor cipherBit)
    (treeLeaves_getD_eq_path G hk _ material.2 _ (j.isLt.trans_le hLength)).symm

end Obfuscation.FE1

end
