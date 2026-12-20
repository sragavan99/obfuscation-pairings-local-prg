module

public import Obfuscation.Lib.CompilerProof.PEncProcessor
public import Obfuscation.Lib.CompilerProof.PrimitiveHybrids

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits

/-- Read a punctured tape supplied in its frozen format. The input to the hybrid fixes the hole. -/
def TapeKeyFields.fromEncoding {k W i w : ℕ} (hole : def_bits i)
    (index : Fin (punctureKeyWidth k W i) → Fin w) : TapeKeyFields w k W i :=
  let mode := Fin.castAdd ((i + 1) * (k + W)) (Fin.castAdd i (0 : Fin 1))
  let atBlock (depth : Fin (i + 1)) (j : Fin (k + W)) :=
    index (Fin.natAdd (1 + i) (finProdFinEquiv (depth, j)))
  ⟨.inr (index mode), hole, fun j => .inr (atBlock 0 (Fin.castAdd W j)),
    fun depth j => .inr (atBlock depth.succ (Fin.castAdd W j)),
    fun depth j => .inr (atBlock depth (Fin.natAdd k j))⟩

theorem TapeKeyFields.tape_fromEncoding {k W i w : ℕ} (hole : def_bits i)
    (index : Fin (punctureKeyWidth k W i) → Fin w) (word : def_bits w)
    (key : TapeKey k W i) (keyOnWire : word ∘ index = key.encode) (keyHole : key.hole = hole) :
    (TapeKeyFields.fromEncoding hole index).tape word = key := by
  have decoded := congrArg (TapeKey.decode (k := k) (w := W) (i := i)) keyOnWire
  rw [TapeKey.decode_encode] at decoded
  have hole' : (TapeKey.decode (k := k) (w := W) (i := i) (word ∘ index)).hole = hole :=
    (congrArg TapeKey.hole decoded).trans keyHole
  rw [← decoded]
  generalize h : TapeKey.decode (k := k) (w := W) (i := i) (word ∘ index) = value at hole' ⊢
  have expand : (TapeKeyFields.fromEncoding hole index).tape word =
      { TapeKey.decode (k := k) (w := W) (i := i) (word ∘ index) with hole := hole } := rfl
  rw [expand, h, ← hole']

/-- One FE evaluation computes the ciphertext at the punctured point from the supplied
random tape, preserving the encoded punctured key alongside it. -/
theorem exists_pointCiphertextCircuit {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (f : BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i))
    (j : def_bits (I.feAt i).joint.coins) (message : def_bits (d.messageWidth i))
    (correct : ∀ m r,
      evalCircuit ((I.feAt i).compileEnc (FEJoint (I.feAt i) f j).1) (bitsAppend m r) =
        FEEnc (I.feAt i) (FEJoint (I.feAt i) f j).1 m r)
    (size : circuitSize ((I.feAt i).compileEnc (FEJoint (I.feAt i) f j).1) ≤ d.R) :
    let width := punctureKeyWidth d.d I.generator.wiringWidth i
    ∃ C : def_circuit (width + d.R) (width + d.R),
      circuitGateCost C ≤ d.R + d.messageWidth i + 2 ∧
      ∀ keyWord (tape : def_bits d.R),
        evalCircuit C (bitsAppend keyWord tape) =
          bitsAppend keyWord (resize (FEEnc (I.feAt i) (FEJoint (I.feAt i) f j).1
            message (resize tape))) := by
  dsimp only
  let F := I.feAt i
  let W := punctureKeyWidth d.d I.generator.wiringWidth i
  let enc := F.compileEnc (FEJoint F f j).1
  let padded := (resizeCircuit F.ctLen d.R).comp
    (enc.comp ((literal message).append (resizeCircuit d.R F.enc.coins)))
  let C := keepWiring (padded.mapInputs (Fin.natAdd W))
  refine ⟨C, ?_, ?_⟩
  · have hEnc := (circuitGateCost_le_circuitSize enc).trans size
    have hCoin := gateCost_resizeCircuit_le d.R F.enc.coins
    have hCt := gateCost_resizeCircuit_le F.ctLen d.R
    simp only [C, padded, circuitGateCost_keepWiring, circuitGateCost_mapInputs, circuitGateCost_comp,
      circuitGateCost_append, gateCost_literal]
    omega
  · intro keyWord tape
    rw [show evalCircuit C (bitsAppend keyWord tape) =
      bitsAppend keyWord (evalCircuit (padded.mapInputs (Fin.natAdd W)) (bitsAppend keyWord tape))
      from eval_keepWiring _ _ _]
    rw [eval_mapInputs, show bitsAppend keyWord tape ∘ Fin.natAdd W = tape from
      funext (Fin.append_right keyWord tape)]
    simp only [padded, eval_comp, eval_append, eval_literal, eval_resizeCircuit, enc, F, correct]

end Obfuscation.Compiler

end
