module

public import Obfuscation.Statements.lem_fe_selective
public import Obfuscation.Statements.def_fe_scheme
import CslibFrontier.Probability.PMF.Uniform

/-!
Provenance: new-here — checks of `lem:fe-selective`.
The first check restates the padded view, reserve floor and sharp loss.
The second uses successful setup to exhibit a nonempty word in the view's support.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal

example (h : Statements.lem_fe_selective) (C : Configuration) (valid : C.Valid) :
    ∃ viewWidth reserve : Polynomial ℕ,
      (∀ I, C.ValidInstance I → NativeViewFits C I
        (viewWidth.eval (I.innerY C.generator C.compression C.constants))) ∧
      ∀ I, C.ValidInstance I →
        let Y := I.innerY C.generator C.compression C.constants
        let width := viewWidth.eval Y
        let W := C.groupW I
        let counts := C.securityCounts I (C.levels_pos valid)
        let K := counts.twoSidedComparisons
        let F := counts.fieldOperationBound
        16 * (1 + K + F) ≤ reserve.eval Y ∧
        ∀ (t : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0),
          0 < (theta : ℝ) → epsS ≤ 1 → epsP ≤ 1 →
          (C.nativeGenerator I).Secure theta (t + reserve.eval Y) epsS →
          Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve.eval Y) epsP →
          ∀ (f : BoundedCircuit I.functionCap I.messageWidth 2) (x₀ x₁ : def_bits I.messageWidth),
            evalCircuit f.val x₀ = evalCircuit f.val x₁ →
            let gap := (2 * counts.maxPRGComparisons : ℕ) * epsS +
              (2 * counts.maxPairingComparisons : ℕ) * epsP +
              ((Real.toNNReal (1 - (theta : ℝ))) ^ counts.shares +
                (32 * (1 + K) * (1 + F) : ℕ) * (2 : ℝ≥0) ^ (-(2 * (W : ℝ) ^ (4 : ℕ))))
            def_indist t gap (selectiveView C I f x₀ width) (selectiveView C I f x₁ width) := by
  obtain ⟨width, reserve, fits, bound⟩ := h C valid
  refine ⟨width, reserve, fits, fun I shapeValid => ⟨(bound I shapeValid).1, ?_⟩⟩
  intro t theta epsS epsP thetaPos prgRange pairingRange prg pairing f x₀ x₁ agree
  exact (bound I shapeValid).2 t theta epsS epsP thetaPos prgRange pairingRange prg pairing f x₀ x₁ agree

/-- A supported tape reaching successful setup contributes a nonempty view. -/
example (scheme : Statements.def_fe_scheme) (C : Configuration) (I : Instance)
    (valid : C.Valid) (shapeValid : C.ValidInstance I) {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth) :
    (selectiveWords C I f x).support ≠ {[]} := by
  let setupPrefix : def_bits (C.setupPrefixWidth I) := fun _ => false
  obtain ⟨S, ready, _, _⟩ := (scheme C I valid shapeValid).2.2 o f setupPrefix
  let tail : def_bits S.tailWidth := fun _ => false
  let key := S.issue (List.ofFn tail)
  let pk := key.publicKey
  let width := pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
  let tape : def_bits width := fun _ => false
  let word := pk.word ++ key.word ++ encrypt C I pk.word x (List.ofFn tape)
  have supported : word ∈ (selectiveWords C I f x).support := by
    unfold selectiveWords
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨setupPrefix, ?_, ?_⟩
    · exact Cslib.Probability.PMF.mem_support_uniformOfFintype setupPrefix
    · rw [ready]
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨tail, ?_, ?_⟩
      · exact Cslib.Probability.PMF.mem_support_uniformOfFintype tail
      · exact (PMF.mem_support_map_iff _ _ _).2
          ⟨tape, Cslib.Probability.PMF.mem_support_uniformOfFintype tape, rfl⟩
  intro support
  rw [support] at supported
  have empty : word = [] := Set.mem_singleton_iff.mp supported
  simp [word, FunctionalKey.word, FunctionalKey.layoutFrame, List.append_eq_nil_iff,
    Cslib.Encoding.delimit_ne_nil] at empty

end Obfuscation.FE1

end
