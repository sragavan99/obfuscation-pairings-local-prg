module

public import Obfuscation.Lib.FE1.PublicWorkEncryptionPrinter
public import Obfuscation.Lib.FE1.PublicWorkAssembly
public import Obfuscation.Lib.FE1.PublicWorkFinalCircuit
public import Obfuscation.Lib.FE1.PublicWorkPrefixPrinterLaw
public import Obfuscation.Lib.FE1.PublicWorkPrintingLoopLaw
public import Obfuscation.Lib.FE1.PublicWorkIssuedKey

/-!
Checks that the uniform printer emits the typed circuit on an issued public
key, with exact gate and port count and exact printer and runner endpoints.
Outside Lean: Lean's list append, map and finite cast laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib SelectorNetwork Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem PrefixFits.rowTape {plan : PublicPlan C I} (correct : plan.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = plan.instructions) (h : PrefixFits pk)
    (t : Fin C.levels) (i : ℕ) (hi : i < 6 * C.scalarTapeWidth I) :
    (h.levelInput.tape ((pk.instructions.levels t).rowStart + i)).val =
      I.messageWidth + ((pk.instructions.levels t).rowStart + i) := by
  have ht : (pk.instructions.levels t).rowStart + 6 * C.scalarTapeWidth I ≤ nativeTapeWidth pk := by
    simp only [nativeTapeWidth, hIns]
    exact correct.rowDraws_le_tapeWidth t
  have inside := (Nat.add_lt_add_left hi ((pk.instructions.levels t).rowStart)).trans_le ht
  change (PrefixFits.tapePower (pk := pk) _).val = _
  unfold PrefixFits.tapePower absTapeWire
  rw [dite_eq_left inside]
  rfl

theorem printEncryption_word {plan : PublicPlan C I} (correct : plan.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = plan.instructions) (h : PrefixFits pk)
    (Q : InputParity) (P : LevelPrograms) :
    printEncryption C Q P ((I.security, I.messageWidth, I.functionCap), pk.word) =
      printSteps (PrefixFits.inputs pk) (h.allLevels Q P).network.rawSteps ((h.outputWires Q P).map Fin.val) := by
  let a := weightKeyInput pk
  let S := rawPrefixSource C
  have hRoot := rawPrefixSource_matches correct pk hIns h
  obtain ⟨hJobs, hPorts⟩ := RawLevelSource.loop_eq P correct hIns C.levels 0 (Nat.zero_add _).le
    (h.network Q P) h.levelInput S a (rawPrefixWidth_pos C) hRoot (PrefixFits.rowTape correct pk hIns h)
  have raw : readRawPublicKey C ((I.security, I.messageWidth, I.functionCap), pk.word) = some a.2 :=
    readRawPublicKey_word correct pk hIns
  rw [printEncryption, raw]
  change printParsedEncryption C Q P a = _
  rw [printParsedEncryption, rawPrefixInputs_eq correct pk hIns, rawPrefixSteps_eq correct pk hIns h Q P,
    rawPrefixPowerWires_eq correct pk hIns]
  change printSteps _ (_ ++ _) (_ ++ _) = _
  rw [PrefixFits.outputWires, List.map_append, List.map_map]
  dsimp only [PrefixFits.allLevels] at hJobs hPorts ⊢
  rw [hJobs, hPorts]
  rfl

theorem issuedEncryptionCircuit (valid : C.Valid) (Q : InputParity) (P : LevelPrograms)
    (eval : P.Evaluates) (S : SetupPlan C I o) (correct : S.plan.InstructionsCorrect) (tail : List Bool) :
    let pk := (S.issue tail).publicKey
    let h := prefixFits_of_correct valid correct pk rfl
    let ctWidth := Ciphertext.wordWidth C I S.plan.instructions
    ∃ enc : def_circuit (I.messageWidth + nativeTapeWidth pk) ctWidth,
      circuitSize enc = I.messageWidth + nativeTapeWidth pk + 2 * ctWidth + (h.allLevels Q P).network.gateCost ∧
      printEncryption C Q P ((I.security, I.messageWidth, I.functionCap), pk.word) = circuitWord enc ∧
      ∀ (x : def_bits I.messageWidth) (tape : def_bits (nativeTapeWidth pk)),
        let ct := encrypt C I pk.word x (List.ofFn tape)
        List.ofFn (evalCircuit enc (bitsAppend x tape)) = ct ∧
          runPrinted (printEncryption C Q P) ((I.security, I.messageWidth, I.functionCap), pk.word,
            List.ofFn x, List.ofFn tape) = ct := by
  let pk := (S.issue tail).publicKey
  let h := prefixFits_of_correct valid correct pk rfl
  let N := (h.allLevels Q P).network
  let output := h.outputWires Q P
  have hLen := h.outputWires_length Q P
  have hPrint := printEncryption_word correct pk rfl h Q P
  refine N.certifyOutputList output hLen (printEncryption C Q P) (_, pk.word) hPrint _ ?_
  intro x tape
  obtain ⟨E, hE, hPk, endpt⟩ := publicWork_encrypt_issued valid S x tail (List.ofFn tape)
  exact (h.outputWires_eval Q P eval x tape hE hPk (S.issue_group_order_pos tail) correct rfl).trans endpt.symm

end Obfuscation.FE1.PublicWorkNetwork

end
