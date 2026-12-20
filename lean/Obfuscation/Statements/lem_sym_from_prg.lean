module

public import Obfuscation.Defs.FE1.MainPrimitives

/-!
Provenance: new-here — `lem:sym-from-prg` and `rem:prg-from-hypothesis`.
The tree hybrid is from [GGM86], with the uniform-key syntax from
[BV15] Definition 2.6.

The useful key prefix has h blocks of q_Id(m) bits and h q(m) root bits.
The paper allows every width containing this prefix. Lean gives the uniform
machines and the all-bit decryption circuit the prefix as their input and
charges for those input ports. Both ciphertext laws draw a uniform key of
the stated external width. The paper draws indices from the secret key and
XORs inside a single doubling step, leaving just the masked string in the
ciphertext.
The raw-index implementation witness has the same step on sampled indices
as the paper. The tape-fit proof is supplied by the valid family and e ≥ e₀.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Cslib Turing.MultiTapeTM Obfuscation.FE1 Obfuscation.Theorem
open scoped NNReal

/-- `lem:sym-from-prg` states one-time correctness, size and the two-view gap. -/
def lem_sym_from_prg : Prop :=
  ∀ (B : SPRG.Family) (e : ℕ), B.Valid → B.costExponent ≤ e →
    ∀ (qId : Polynomial ℕ)
    (samplerBound : ∀ m, 0 < m → (B.atLength m).idSampler.coins ≤ qId.eval m),
    ∃ (steps : XorDoublingFamily B e) (decryptBound securityReserve : Polynomial ℕ)
      (encrypt : ℕ × ℕ × ℕ × List Bool × List Bool → List Bool)
      (decrypt : ℕ × ℕ × ℕ × List Bool × Bool × ℕ → Bool),
      RealizesXorDoubling B e steps ∧
      ComputableInPolyTime encrypt
        (encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits encBits))))
        encBits ∧
      ComputableInPolyTime decrypt
        (encProd encUnary (encProd encUnary (encProd encUnary
          (encProd encBits (encProd encBool encNat))))) encBool ∧
      ∀ (m h : ℕ) (hm : 0 < m) (hh : 0 < h),
        let k := h * SPRG.tapeLength m e
        let D := B.atLength m
        let coinFit := samplerBound m hm
        ∀ (hq : D.seedSampler.coins ≤ SPRG.tapeLength m e)
          (fit : 2 * k ≤ SPRG.outputLength m B.stretch),
          let seedPos : 0 < k := by
            have logPos : 0 < SPRG.logLength m := Nat.clog_pos (by decide) (by omega)
            exact Nat.mul_pos hh (Nat.mul_pos hm (pow_pos logPos e))
          let step : def_bits (h * D.indexWidth) → def_prg k := Compiler.fixPrefix (steps m h)
          let useful := symKeyWidth (qId.eval m) h k
          ∀ n' : ℕ, 0 < n' →
            let JS := expansionNodes k n'
            JS ≤ 2 * ((n' + k - 1) / k) - 1 ∧
            (∀ (key : def_bits useful) (message : def_bits n'),
              encrypt (m, h, n', List.ofFn key, List.ofFn message) =
                List.ofFn (symEncrypt D step coinFit (Nat.le_refl useful) key message)) ∧
            (∀ (key : def_bits useful) (cipherBit : Bool) (j : Fin n'),
              decrypt (m, h, n', List.ofFn key, cipherBit, j.val) =
                symDecryptBit D step seedPos coinFit (Nat.le_refl useful) key cipherBit j) ∧
            (∃ C : def_circuit (useful + n') n',
              circuitSize C ≤ n' * decryptBound.eval (m + h + 1) ∧
              ∀ (key : def_bits useful) (cipher : def_bits n') (j : Fin n'),
                evalCircuit C (bitsAppend key cipher) j =
                  symDecryptBit D step seedPos coinFit (Nat.le_refl useful) key (cipher j) j) ∧
            ∀ (keyWidth : ℕ) (keyFit : useful ≤ keyWidth),
              (∀ (key : def_bits keyWidth) (message : def_bits n') (j : Fin n'),
                symDecryptBit D step seedPos coinFit keyFit key
                  (symEncrypt D step coinFit keyFit key message j) j = message j) ∧
              (∀ (t : ℕ) (epsG : ℝ≥0),
                XorSecure (h := h) D hq fit (t + securityReserve.eval (m + h + n' + 1)) epsG →
                  ∀ x₀ x₁ : def_bits n', def_indist t (2 * JS * epsG)
                    (symView (width := keyWidth) D step coinFit keyFit x₀)
                    (symView (width := keyWidth) D step coinFit keyFit x₁))

end Obfuscation.Statements

end
