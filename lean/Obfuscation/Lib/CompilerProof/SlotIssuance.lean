module

public import Obfuscation.Lib.CompilerProof.RecursiveProcessor

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits

private def exposedSlotFields {w P : ℕ} (visible : ProgramSlot w P)
    (position slot : Bool) : ProgramSlotFields (w + P) w P :=
  if slot = position then
    ⟨fun j => .inl (visible.wiring j), fun j => .inl (visible.ciphertext j)⟩
  else
    ⟨fun j => .inr (Fin.castAdd P j), fun j => .inr (Fin.natAdd w j)⟩

private theorem exposedSlotFields_slot {w P : ℕ} (visible : ProgramSlot w P)
    (position : Bool) (word : def_bits (w + P)) :
    (fun b => (exposedSlotFields visible position b).slot word) =
      exposeSlot visible (decodeProgramSlot word) position := by
  funext b
  by_cases hb : b = position
  · simp only [exposedSlotFields, exposeSlot, hb, ite_true, ProgramSlotFields.slot, BitSource.read]
    rfl
  · simp only [exposedSlotFields, exposeSlot, hb, ite_false, ProgramSlotFields.slot,
      BitSource.read, decodeProgramSlot]
    rfl

/-- Run joint issuance with the selected slot fixed and the other slot given as input. -/
theorem exists_exposedIssuanceCircuit {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (draw : ExposedLevel I i) (bound : LevelWrapperBound I i) (program : def_bits d.P) :
    let F := I.feAt i
    ∃ C : def_circuit (I.generator.wiringWidth + d.P) (F.pkLen + F.keyLen),
      circuitGateCost C ≤ circuitSize F.joint.circuit +
        3 * (codeLength d.T (d.messageWidth i) (d.levelOutput n o i) + F.joint.coins) ∧
      ∀ word,
        let visible := ProgramSlot.make I.generator draw.wiring draw.seed program
        let f := levelFunction I bound (exposeSlot visible (decodeProgramSlot word) draw.slot)
        let result := FEJoint F f draw.issuance
        evalCircuit C word = bitsAppend result.1 result.2 := by
  dsimp only
  let F := I.feAt i
  let visible := ProgramSlot.make I.generator draw.wiring draw.seed program
  obtain ⟨C, hC, hSize⟩ := exists_jointFromSlotFieldsCircuit I bound
    (exposedSlotFields visible draw.slot) (fun j => .inl (draw.issuance j))
  refine ⟨C, ?_, fun word => ?_⟩
  · rw [circuitSize_eq_ports_add_gateCost] at hSize
    omega
  · simpa only [exposedSlotFields_slot, levelFunction, BitSource.read, Sum.elim_inl, id_eq] using hC word

private def slotFromProgram {k P : ℕ} (G : Generator k) (wiring : def_bits G.wiringWidth)
    (seed : def_bits k) : def_circuit P (G.wiringWidth + P) :=
  let pad := expand G wiring P seed
  (literal wiring).append ((xorCircuit P).comp ((Circuit.id Boolean.signature P).append (literal pad)))

private theorem eval_slotFromProgram {k P : ℕ} (G : Generator k) (wiring : def_bits G.wiringWidth)
    (seed : def_bits k) (program : def_bits P) :
    let slot := ProgramSlot.make G wiring seed program
    evalCircuit (slotFromProgram G wiring seed) program = bitsAppend slot.wiring slot.ciphertext := by
  simp only [slotFromProgram, eval_append, eval_literal, eval_comp, eval_id, eval_xorCircuit_append,
    ProgramSlot.make]

private theorem gateCost_slotFromProgram {k P : ℕ} (G : Generator k)
    (wiring : def_bits G.wiringWidth) (seed : def_bits k) :
    circuitGateCost (slotFromProgram (P := P) G wiring seed) =
      G.wiringWidth + P + circuitGateCost (xorCircuit P) := by
  simp [slotFromProgram, show circuitGateCost (Circuit.id Boolean.signature P) = 0 from rfl,
    Nat.add_assoc]

/-- Compute both slots from the one source program, then issue the keys on the fixed tape. -/
theorem exists_issuanceFromProgramCircuit {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (coins : LevelDraw I i) (bound : LevelWrapperBound I i) :
    let F := I.feAt i
    ∃ C : def_circuit d.P (F.pkLen + F.keyLen),
      circuitGateCost C ≤ circuitSize F.joint.circuit +
        codeLength d.T (d.messageWidth i) (d.levelOutput n o i) + F.joint.coins +
        2 * (I.generator.wiringWidth + d.P + circuitGateCost (xorCircuit d.P)) ∧
      ∀ program : def_bits d.P,
        let f := levelFunction I bound (coins.programSlots I.generator (fun _ => program))
        let result := FEJoint F f coins.jointTape
        evalCircuit C program = bitsAppend result.1 result.2 := by
  dsimp only
  let F := I.feAt i
  let W := I.generator.wiringWidth
  let wiring (b : Bool) := I.generator.sampleWiring.run Fin.elim0 (coins.slotWiring b)
  let slot (b : Bool) := slotFromProgram (P := d.P) I.generator (wiring b) (coins.slotSecret b)
  let packed := (slot false).append (slot true)
  obtain ⟨code, hCode, hSize⟩ := exists_packedWrapperCodeCircuit I bound
  let joint := F.joint.circuit.comp (code.append (literal coins.jointTape))
  refine ⟨joint.comp packed, ?_, fun program => ?_⟩
  · have hCodeCost := hSize
    rw [circuitSize_eq_ports_add_gateCost] at hCodeCost
    change (W + d.P + (W + d.P)) + 2 * codeLength d.T (d.messageWidth i) (d.levelOutput n o i) +
        circuitGateCost code ≤ W + d.P + (W + d.P) +
          3 * codeLength d.T (d.messageWidth i) (d.levelOutput n o i)
      at hCodeCost
    have hJ := circuitGateCost_le_circuitSize F.joint.circuit
    simp only [joint, packed, slot, circuitGateCost_comp, circuitGateCost_append, gateCost_literal,
      gateCost_slotFromProgram, Nat.two_mul]
    dsimp only [F, W] at hCodeCost hJ ⊢
    omega
  · have hPack : evalCircuit packed program =
        packProgramSlots (coins.programSlots I.generator (fun _ => program)) := by
      simp only [packed, eval_append, slot, eval_slotFromProgram, packProgramSlots,
        LevelCoins.programSlots, wiring]
    rw [eval_comp, hPack]
    simp only [joint, eval_comp, eval_append, hCode, eval_literal]
    exact (bitsAppend_split _).symm

end Obfuscation.Compiler

end
