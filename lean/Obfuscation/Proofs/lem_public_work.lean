module

public import Obfuscation.Statements.lem_public_work
import Obfuscation.Lib.FE1.PublicWorkIssuedCircuit
import Obfuscation.Lib.FE1.PublicWorkFinalEnvelope
import Obfuscation.Lib.FE1.PublicWorkLoopBudget
import Obfuscation.Lib.FE1.PublicWorkPrograms
import Obfuscation.Lib.Routing.NormalizeWellFormed

/-!
Checks the common public work exponent, the native widths, and a uniform
printer and runner for every issued encryption circuit.
Outside Lean: none. The proof assembles the project certificates for the
uniform printer and runner, issued keys, and the common size envelope.
-/

@[expose] public noncomputable section

namespace Obfuscation

open FE1 PublicWorkNetwork

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem lem_public_work : Statements.lem_public_work := by
  intro B c capacityFloor tapeExponent F pairing jP hB hPairing hc hFloor hjP hTape
  obtain ⟨Q, P, K, E, eval, uniform, selectSize, reduceSize, multiplySize⟩ := exists_levelPrograms
  let A := encryptionGateCoeff Q P.products K E K E K E
  let e := encryptionGateDegree Q P.products E E E
  obtain ⟨degree, envelope⟩ := publicWork_finalEnvelope B c capacityFloor tapeExponent pairing jP
    hB hPairing hc hFloor hjP hTape A e
  refine ⟨degree, fun H hH => ?_⟩
  obtain ⟨coefficient, hCoeff, bound⟩ := envelope H hH
  let C : Configuration := ⟨B, F, pairing, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
  have valid : C.Valid := ⟨hB, hPairing, hjP, hTape⟩
  let print := printEncryption C Q P
  have hPrint := computable_printEncryption C valid Q P uniform
  refine ⟨coefficient, hCoeff, print, hPrint, runPrinted print, computable_runPrinted print hPrint, ?_⟩
  intro I security message cap
  dsimp only
  intro o f setupHead
  have shape : C.ValidInstance I := ⟨security, message, cap, hB.1, hB.2.1, hc, hFloor, hH⟩
  obtain ⟨S, prepared⟩ := publicWork_prepareSetup valid shape f (Routing.normalize_wellFormed f.val) setupHead
  have hPlan := publicWork_prepared_plan f (List.ofFn setupHead) prepared
  have correct := publicWork_prepared_instructions valid shape f (List.ofFn setupHead) prepared
  have hBounds := bound I shape S.hk S.wirings
  dsimp only at hBounds
  rw [← hPlan] at hBounds
  refine ⟨S, prepared, hBounds.1, hBounds.2.1, ?_⟩
  intro setupTail
  let tail := List.ofFn setupTail
  let pk := (S.issue tail).publicKey
  have hSetup := congrArg Prod.fst (publicWork_setup_issue valid f setupHead S prepared tail)
  have keyIns : pk.instructions = S.plan.instructions := rfl
  have hFit := prefixFits_of_correct valid correct pk keyIns
  obtain ⟨enc, hSize, hWord, hRun⟩ := issuedEncryptionCircuit valid Q P eval S correct tail
  have hGate := LevelLoop.run_gateCost_all valid Q P pk S.plan correct keyIns hFit reduceSize multiplySize selectSize
  have hLimit := hBounds.2.2.2 (circuitSize enc) (by rw [hSize]; exact Nat.add_le_add_left hGate _)
  rw [hSetup]
  exact ⟨hBounds.2.2.1 pk keyIns, enc, hLimit, hWord, hRun⟩

end Obfuscation

end
