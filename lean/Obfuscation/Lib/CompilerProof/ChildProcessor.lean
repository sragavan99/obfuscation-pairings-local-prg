module

public import Obfuscation.Lib.CompilerProof.PEncProcessor
public import Obfuscation.Lib.CompilerProof.SlotIssuance

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits

/-- Gate cost of one child-code assembler, excluding issuance of its keys. -/
def childProcessorCost {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) : ℕ :=
  compilePEncTableCost I (i + 2) + onExtensionsTableCost (i + 1) d.R d.S +
    circuitGateCost (serializeCountedCircuitTable d.S (i + 1) (d.levelOutput n o (i + 1))) + 1

/-- Reconstruct the strict child source code, padded public key and raw functional key
from a joint-issuance word. -/
theorem exists_childFromIssuedCircuit {d : CompilerDimensions} {n o i B : ℕ}
    (I : Input d n o) (within : i + 2 ≤ n)
    (tape : TapeKey d.d I.generator.wiringWidth (i + 2)) (seed : def_bits d.d) (slot : Bool)
    (fits : I.levelFits (i + 2)) (efficient : FEEfficient (I.feAt (i + 2)) B)
    (sizes : ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
      (j : def_bits (I.feAt (i + 2)).joint.coins),
      let key : EncryptionKey d I.generator.wiringWidth (i + 2) :=
        ⟨resize (FEJoint (I.feAt (i + 2)) f j).1, tape, seed, slot⟩
      circuitSize (compilePEnc I key) ≤ d.S ∧ circuitSize (childCircuit I (i + 1) key) ≤ d.S) :
    let F := I.feAt (i + 2)
    ∃ C : def_circuit (F.pkLen + F.keyLen)
        (SourceCodeWidth d n o (i + 1) + (d.R + F.keyLen)),
      circuitGateCost C ≤ childProcessorCost I i ∧
      ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
        (j : def_bits F.joint.coins),
        let issued := FEJoint F f j
        let key : EncryptionKey d I.generator.wiringWidth (i + 2) :=
          ⟨resize issued.1, tape, seed, slot⟩
        let child : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)) :=
          ⟨(childCircuit I (i + 1) key).comapOutputs
              (Fin.cast (lowerOutput_eq d (o := o) (by omega))),
            (compiler_circuitSize_comapOutputs_cast _ _).trans_le (sizes f j).2⟩
        evalCircuit C (bitsAppend issued.1 issued.2) =
          bitsAppend (def_code child) (bitsAppend key.publicKey issued.2) := by
  dsimp only
  let F := I.feAt (i + 2)
  let readPk : def_circuit (F.pkLen + F.keyLen) F.pkLen :=
    Circuit.wiring Boolean.signature (Fin.castAdd F.keyLen)
  let readKey : def_circuit (F.pkLen + F.keyLen) F.keyLen :=
    Circuit.wiring Boolean.signature (Fin.natAdd F.pkLen)
  have getPk (x : def_bits (F.pkLen + F.keyLen)) : evalCircuit readPk x = bitsLeft x := rfl
  have getKey (x : def_bits (F.pkLen + F.keyLen)) : evalCircuit readKey x = bitsRight x := rfl
  obtain ⟨enc, encCost, encEval⟩ := exists_compilePEncTableCircuit I
    (EncryptionKeyFields.fixed tape seed slot) readPk fits.1 efficient
  obtain ⟨ext, extCost, extEval⟩ := exists_onExtensionsTableCircuit (i + 1) d.R d.S
  let out := d.levelOutput n o (i + 1)
  let cast := Fin.cast (lowerOutput_eq d (o := o) (show i + 1 < n by omega))
  let serialize := serializeCountedCircuitTable d.S (i + 1) out
  let align := comapOutputsCircuitTable (i + 1) d.S (d.R + d.R) out cast
  let printChild := serialize.comp (align.comp (ext.comp enc))
  let keyFields := ((resizeCircuit F.pkLen d.R).comp readPk).append readKey
  refine ⟨printChild.append keyFields, ?_, ?_⟩
  · have hResize := gateCost_resizeCircuit_le F.pkLen d.R
    simp only [readPk, circuitGateCost_wiring, Nat.zero_add] at encCost
    simp only [printChild, keyFields, align, readPk, readKey, circuitGateCost_append,
      circuitGateCost_comp, gateCost_comapOutputsCircuitTable, circuitGateCost_wiring, Nat.add_zero,
      Nat.zero_add, childProcessorCost, serialize, out]
    omega
  · intro f j
    let issued := FEJoint F f j
    let x := bitsAppend issued.1 issued.2
    let key : EncryptionKey d I.generator.wiringWidth (i + 2) := ⟨resize issued.1, tape, seed, slot⟩
    let encC := compilePEnc I key
    let childC := childCircuit I (i + 1) key
    let marked : BoundedCircuit d.S (i + 1) out :=
      ⟨childC.comapOutputs cast, (compiler_circuitSize_comapOutputs_cast _ _).trans_le (sizes f j).2⟩
    have hp : evalCircuit readPk x = issued.1 := (getPk x).trans (left_append _ _)
    have hk : evalCircuit readKey x = issued.2 := (getKey x).trans (right_append _ _)
    have henc : evalCircuit enc x = encodeCountedCircuitTable (i + 2) d.S d.R encC.code := by
      have h := encEval x f j hp
      rw [hp, EncryptionKeyFields.key_fixed] at h
      exact h (sizes f j).1
    have hOn : onExtensions encC = childC := rfl
    have hExtensions : evalCircuit ext (encodeCountedCircuitTable (i + 2) d.S d.R encC.code) =
        encodeCountedCircuitTable (i + 1) d.S (d.R + d.R) childC.code := by
      rw [← hOn]
      exact extEval encC (bounded_code_length_fits ⟨encC, (sizes f j).1⟩)
        (hOn ▸ bounded_code_length_fits (⟨childC, (sizes f j).2⟩ : BoundedCircuit d.S _ _))
    change evalCircuit (printChild.append keyFields) x =
      bitsAppend (def_code marked) (bitsAppend key.publicKey issued.2)
    simp only [printChild, keyFields, eval_append, eval_comp, hp, hk, eval_resizeCircuit,
      henc, hExtensions, align, eval_comapOutputsCircuitTable]
    exact congrArg (fun z => bitsAppend z (bitsAppend key.publicKey issued.2))
      (eval_serializeCountedCircuitTable marked)

/-- One ordinary recursive call compiles a source program, issues its keys, and prints
the lower source circuit and the fresh key fields. -/
theorem BuildLevel.hasProcessor_of_program {d : CompilerDimensions} {n o i B U : ℕ}
    {I : Input d n o} {within : i + 2 ≤ n} (level : BuildLevel I within)
    (efficient : FEEfficient (I.feAt (i + 2)) B)
    (sizes : ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
      (j : def_bits (I.feAt (i + 2)).joint.coins)
      (key : EncryptionKey d I.generator.wiringWidth (i + 2)),
      resize key.publicKey = (FEJoint (I.feAt (i + 2)) f j).1 →
      circuitSize (compilePEnc I key) ≤ d.S ∧ circuitSize (childCircuit I (i + 1) key) ≤ d.S)
    (program : def_circuit (SourceCodeWidth d n o (i + 2)) d.P)
    (hProgram : ∀ C : BoundedCircuit d.S (i + 2) (d.levelOutput n o (i + 2)),
      evalCircuit program (def_code C) = (I.universal (i + 2)).program C)
    (programSize : circuitGateCost program ≤ U) :
    level.HasProcessor (U + (circuitSize (I.feAt (i + 2)).joint.circuit +
        codeLength d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)) +
        (I.feAt (i + 2)).joint.coins +
        2 * (I.generator.wiringWidth + d.P + circuitGateCost (xorCircuit d.P))) +
      childProcessorCost I i) := by
  intro tape
  let coins := LevelCoins.parse tape
  let F := I.feAt (i + 2)
  obtain ⟨issue, issueSize, issueEval⟩ := exists_issuanceFromProgramCircuit I coins level.bound
  have sizes' (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
      (j : def_bits F.joint.coins) :
      let key := levelKey I coins coins.selectedSlot (FEJoint F f j).1
      circuitSize (compilePEnc I key) ≤ d.S ∧ circuitSize (childCircuit I (i + 1) key) ≤ d.S :=
    sizes f j _ (resize_resize_of_le level.fits.1 _)
  obtain ⟨child, childSize, childEval⟩ := exists_childFromIssuedCircuit I within coins.ordinaryTape
    (coins.slotSecret coins.selectedSlot) coins.selectedSlot level.fits efficient sizes'
  refine ⟨child.comp (issue.comp program), ?_, ?_⟩
  · simp only [circuitGateCost_comp]
    omega
  · intro source
    rw [eval_comp, eval_comp, hProgram, issueEval, childEval]
    rfl

theorem BuildLevel.hasProcessor_mono {d : CompilerDimensions} {n o i b b' : ℕ}
    {I : Input d n o} {within : i + 2 ≤ n} {level : BuildLevel I within}
    (h : level.HasProcessor b) (le : b ≤ b') : level.HasProcessor b' := by
  intro tape
  obtain ⟨C, hC, ok⟩ := h tape
  exact ⟨C, hC.trans le, ok⟩

end Obfuscation.Compiler

end
