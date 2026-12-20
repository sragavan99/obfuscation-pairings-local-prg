module

public import Obfuscation.Statements.lem_sym_from_prg
public import Obfuscation.Statements.lem_prf_from_prg

/-!
Provenance: new-here — `lem:sym-from-prg`, `lem:prf-from-prg` and `rem:prg-from-hypothesis`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem Turing.MultiTapeTM
open scoped NNReal

/-- Extra uniform key bits are outside the prefix used by the symmetric pad. -/
example {m out qId h k extra length : ℕ} (D : SPRG.AtLength m out)
    (step : def_bits (h * D.indexWidth) → def_prg k) (coinsFit : D.idSampler.coins ≤ qId)
    (key : def_bits (symKeyWidth qId h k)) (suffix : def_bits extra) (message : def_bits length) :
    symEncrypt D step coinsFit (Nat.le_add_right (symKeyWidth qId h k) extra)
      (bitsAppend key suffix) message =
      symEncrypt D step coinsFit (Nat.le_refl (symKeyWidth qId h k)) key message := by
  have same : (fun j : Fin (symKeyWidth qId h k) =>
      bitsAppend key suffix (Fin.castLE (Nat.le_add_right (symKeyWidth qId h k) extra) j)) = key :=
    funext (Fin.append_left key suffix)
  simp only [symEncrypt, symKeyMaterial, same, Fin.castLE_refl]

/-- The encoded mode bit follows the one public index bundle. -/
example (key : PRFKey 2 3 4) : encodePRFKey key ⟨2, by decide⟩ = key.punctured := by
  change bitsAppend key.indices _ (Fin.natAdd 2 (0 : Fin (1 + (4 + (3 + 4 * 3))))) = _
  simp only [bitsAppend, Fin.append_right]
  rfl

private def onesStep : def_bits 1 → def_prg 1 :=
  fun _ => Compiler.literal (fun _ => true)

/-- Evaluation exactly at the hole still follows the stored root through the
tree. The example differs from an evaluator with a constant-zero hole. -/
example :
    prfEval onesStep
      (prfPuncture onesStep (plainPRFKey 1 (fun _ => false) (fun _ => false)) (fun _ => false))
      (fun _ => false) 1 0 = true := by
  decide

/-- All symmetric clauses at two length-two generators and a three-bit message. -/
example (h : Statements.lem_sym_from_prg) (B : SPRG.Family) (e : ℕ)
    (valid : B.Valid) (fitExponent : B.costExponent ≤ e) (qId : Polynomial ℕ)
    (samplerBound : ∀ m, 0 < m → (B.atLength m).idSampler.coins ≤ qId.eval m) :
    ∃ (steps : XorDoublingFamily B e) (decryptBound securityReserve : Polynomial ℕ)
      (encrypt : ℕ × ℕ × ℕ × List Bool × List Bool → List Bool)
      (decrypt : ℕ × ℕ × ℕ × List Bool × Bool × ℕ → Bool),
      RealizesXorDoubling B e steps ∧
      ComputableInPolyTime encrypt
        (encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits encBits)))) encBits ∧
      ComputableInPolyTime decrypt
        (encProd encUnary (encProd encUnary (encProd encUnary
          (encProd encBits (encProd encBool encNat))))) encBool ∧
      let k := 2 * SPRG.tapeLength 2 e
      let D := B.atLength 2
      let coinFit := samplerBound 2 (by decide)
      ∀ (hq : D.seedSampler.coins ≤ SPRG.tapeLength 2 e)
        (fit : 2 * k ≤ SPRG.outputLength 2 B.stretch),
        let seedPos : 0 < k := Nat.mul_pos (by decide)
          (Nat.mul_pos (by decide) (pow_pos (show 0 < SPRG.logLength 2 by decide) _))
        let step : def_bits (2 * D.indexWidth) → def_prg k := Compiler.fixPrefix (steps 2 2)
        let useful := symKeyWidth (qId.eval 2) 2 k
        let JS := expansionNodes k 3
        JS ≤ 2 * ((3 + k - 1) / k) - 1 ∧
        (∀ (key : def_bits useful) (message : def_bits 3),
          encrypt (2, 2, 3, List.ofFn key, List.ofFn message) =
            List.ofFn (symEncrypt D step coinFit (Nat.le_refl useful) key message)) ∧
        (∀ (key : def_bits useful) (cipherBit : Bool) (j : Fin 3),
          decrypt (2, 2, 3, List.ofFn key, cipherBit, j.val) =
            symDecryptBit D step seedPos coinFit (Nat.le_refl useful) key cipherBit j) ∧
        (∃ C : def_circuit (useful + 3) 3,
          circuitSize C ≤ 3 * decryptBound.eval 5 ∧
          ∀ (key : def_bits useful) (cipher : def_bits 3) (j : Fin 3),
            evalCircuit C (bitsAppend key cipher) j =
              symDecryptBit D step seedPos coinFit (Nat.le_refl useful) key (cipher j) j) ∧
        ∀ (keyWidth : ℕ) (keyFit : useful ≤ keyWidth),
          (∀ (key : def_bits keyWidth) (message : def_bits 3) (j : Fin 3),
            symDecryptBit D step seedPos coinFit keyFit key
              (symEncrypt D step coinFit keyFit key message j) j = message j) ∧
          (∀ (t : ℕ) (epsG : ℝ≥0),
            XorSecure (h := 2) D hq fit (t + securityReserve.eval 8) epsG →
              ∀ x₀ x₁ : def_bits 3, def_indist t (2 * JS * epsG)
                (symView (width := keyWidth) D step coinFit keyFit x₀)
                (symView (width := keyWidth) D step coinFit keyFit x₁)) := by
  obtain ⟨steps, decryptBound, securityReserve, encrypt, decrypt, realization, encTime,
    decTime, atLength⟩ := h B e valid fitExponent qId samplerBound
  exact ⟨steps, decryptBound, securityReserve, encrypt, decrypt, realization, encTime,
    decTime, fun hq fit => atLength 2 2 (by decide) (by decide) hq fit 3 (by decide)⟩

/-- The evaluator agrees off the hole and both views transmit the genuine punctured key. -/
example (h : Statements.lem_prf_from_prg) (B : SPRG.Family) (e : ℕ)
    (valid : B.Valid) (fitExponent : B.costExponent ≤ e) :
    ∃ (steps : XorDoublingFamily B e) (stepBound securityReserve : Polynomial ℕ),
      RealizesXorDoubling B e steps ∧
      let k := 2 * SPRG.tapeLength 2 e
      let D := B.atLength 2
      ∀ (hq : D.seedSampler.coins ≤ SPRG.tapeLength 2 e)
        (fit : 2 * k ≤ SPRG.outputLength 2 B.stretch),
        let w := 2 * D.indexWidth
        let step : def_bits w → def_prg k := Compiler.fixPrefix (steps 2 2)
        let JR := expansionNodes k 5
        JR ≤ 2 * ((5 + k - 1) / k) - 1 ∧
        (∃ C : def_circuit (prfKeyWidth w k 3 + 3) 5,
          circuitSize C ≤ (3 + JR + 1) * stepBound.eval 5 ∧
          ∀ (key : PRFKey w k 3) (x : def_bits 3),
            evalCircuit C (bitsAppend (encodePRFKey key) x) = prfEval step key x 5) ∧
        (∀ (key : PRFKey w k 3) (hole x : def_bits 3),
          key.punctured = false → x ≠ hole →
            prfEval step (prfPuncture step key hole) x 5 = prfEval step key x 5) ∧
        ∀ (t : ℕ) (epsG : ℝ≥0),
          XorSecure (h := 2) D hq fit (t + securityReserve.eval 13) epsG →
            ∀ hole : def_bits 3,
              let keyLaw := prfKeyLaw D 2 k 3
              let punctured := fun key => encodePRFKey (prfPuncture step key hole)
              let real := keyLaw.bind fun key =>
                PMF.pure (bitsAppend (punctured key) (prfEval step key hole 5))
              let ideal := keyLaw.bind fun key => (uniformBits 5).map (bitsAppend (punctured key))
              def_indist t (((2 : ℝ≥0) * (3 : ℕ) + JR) * epsG) real ideal := by
  obtain ⟨steps, stepBound, reserve, realization, atLength⟩ := h B e valid fitExponent
  exact ⟨steps, stepBound, reserve, realization, fun hq fit =>
    atLength 2 2 (by decide) (by decide) hq fit 3 5 (by decide) (by decide)⟩

end Obfuscation.FE1

end
