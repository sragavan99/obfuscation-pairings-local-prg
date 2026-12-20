module

public import Obfuscation.Lib.FE1.SymmetricUniform
public import Obfuscation.Lib.SPRG.GeneratorExpansion
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Obfuscation.Lib.Size.Combinators
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Computability.Circuit.Parallel

/-!
Checks the linear-in-output circuit size and the ciphertext law for
lem:sym-from-prg.
Outside Lean: CslibFrontier.Computability.Circuit.Parallel
(Circuit.eval_parallel), Cslib.Computability.Circuit
(Circuit.eval_wiring, Circuit.eval_comp), and Mathlib Probability
(PMF.map_bind, PMF.bind_map, PMF.map_comp).
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Theorem Compiler SPRG

/-- The alternate sampler reads the padded blocks of the symmetric key. -/
@[expose] def symmetricGenerator {m out h k : ℕ} (D : AtLength m out) (qId : ℕ)
    (step : def_circuit (h * D.indexWidth + k) (2 * k)) : def_gen k :=
  ⟨h * D.indexWidth, packIndexSampler h (padIndexSampler D.idSampler qId), step⟩

theorem symmetricGenerator_law {m out qId h k : ℕ} (D : AtLength m out)
    (coinFit : D.idSampler.coins ≤ qId)
    (step : def_circuit (h * D.indexWidth + k) (2 * k)) :
    (symmetricGenerator D qId step).sampleWiring.law Fin.elim0 =
      (independentIndices D h).map BitString.blocksEquiv.symm := by
  unfold symmetricGenerator
  change (packIndexSampler h (padIndexSampler D.idSampler qId)).law Fin.elim0 = _
  rw [packIndexSampler_law, paddedIndexSampler_law D.idSampler coinFit]
  rfl

/-- A single shared tree supplies the pad for all ciphertext positions. -/
def symmetricDecryptCircuit {m out h k : ℕ} (D : AtLength m out) (qId length : ℕ)
    (step : def_circuit (h * D.indexWidth + k) (2 * k)) :
    def_circuit (symKeyWidth qId h k + length) length :=
  let G := symmetricGenerator D qId step
  let A := castCircuitInput (Nat.zero_add (h * qId)) G.sampleWiring.circuit
  let material := A.parallel (Circuit.wiring Boolean.signature (id : Fin k → Fin k))
  let pad := (sharedExpansionCircuit G length).comp material
  (xorCircuit length).comp
    ((Circuit.wiring Boolean.signature (Fin.natAdd (symKeyWidth qId h k))).append
      (pad.comp (Circuit.wiring Boolean.signature (Fin.castAdd length))))

theorem eval_symmetricDecryptCircuit {m out qId h k length : ℕ}
    (D : AtLength m out) (coinFit : D.idSampler.coins ≤ qId) (hk : 0 < k)
    (step : def_circuit (h * D.indexWidth + k) (2 * k))
    (key : def_bits (h * qId + k)) (cipher : def_bits length) :
    evalCircuit (symmetricDecryptCircuit D qId length step) (bitsAppend key cipher) =
      cipher + treeExpand
        (fixPrefix step (symKeyMaterial D coinFit le_rfl key).1)
        (symKeyMaterial D coinFit le_rfl key).2 length := by
  let G := symmetricGenerator D qId step
  let coins : def_bits (h * qId) := bitsLeft key
  let root : def_bits k := bitsRight key
  let A := castCircuitInput (Nat.zero_add (h * qId)) G.sampleWiring.circuit
  have hA : evalCircuit A coins = (symKeyMaterial D coinFit le_rfl key).1 := by
    have hKey : bitsAppend coins root = key := by
      funext j
      refine Fin.addCases (Fin.append_left coins root) (Fin.append_right coins root) j
    have hInput : (fun j => coins (Fin.cast (Nat.zero_add (h * qId)) j)) =
        bitsAppend Fin.elim0 coins := by
      funext j
      refine Fin.addCases (fun i => Fin.elim0 i) (fun i => ?_) j
      have hCast : Fin.cast (Nat.zero_add (h * qId)) (Fin.natAdd 0 i) = i := Fin.ext (by simp)
      rw [hCast]
      exact (Fin.append_right Fin.elim0 coins i).symm
    have hEval : evalCircuit A coins = G.sampleWiring.run Fin.elim0 coins :=
      (eval_symmetricCastCircuitInput _ _ _).trans
        (congrArg (evalCircuit G.sampleWiring.circuit) hInput)
    have hIndex : G.sampleWiring.run Fin.elim0 coins =
        (symKeyMaterial D coinFit le_rfl (bitsAppend coins root)).1 :=
      run_packedPaddedIndexSampler D coinFit coins root
    have hSplit : (symKeyMaterial D coinFit le_rfl (bitsAppend coins root)).1 =
        (symKeyMaterial D coinFit le_rfl key).1 :=
      congrArg (fun word => (symKeyMaterial D coinFit le_rfl word).1) hKey
    exact hEval.trans (hIndex.trans hSplit)
  let material := A.parallel (Circuit.wiring Boolean.signature (id : Fin k → Fin k))
  have hMaterial : evalCircuit material key =
      bitsAppend (symKeyMaterial D coinFit le_rfl key).1 root := by
    have hParallel : evalCircuit material key = bitsAppend (evalCircuit A coins) root := by
      calc
        _ = bitsAppend (evalCircuit A coins)
            (evalCircuit (Circuit.wiring Boolean.signature (id : Fin k → Fin k)) root) :=
          Circuit.eval_parallel _ _ _ _
        _ = _ := rfl
    exact hParallel.trans (congrArg (fun indices => bitsAppend indices root) hA)
  let pad := (sharedExpansionCircuit G length).comp material
  let input := bitsAppend key cipher
  let keyWire := Circuit.wiring Boolean.signature (Fin.castAdd length :
    Fin (h * qId + k) → Fin (h * qId + k + length))
  let cipherWire := Circuit.wiring Boolean.signature (Fin.natAdd (h * qId + k) :
    Fin length → Fin (h * qId + k + length))
  let assemble := cipherWire.append (pad.comp keyWire)
  have hLeft : evalCircuit keyWire input = key := funext (Fin.append_left key cipher)
  have hRight : evalCircuit cipherWire input = cipher := funext (Fin.append_right key cipher)
  have hPad : evalCircuit pad key = treeExpand
      (fixPrefix step (symKeyMaterial D coinFit le_rfl key).1) root length := by
    calc
      evalCircuit pad key = evalCircuit (sharedExpansionCircuit G length) (evalCircuit material key) :=
        Circuit.eval_comp _ _ _
      _ = evalCircuit (sharedExpansionCircuit G length)
          (bitsAppend (symKeyMaterial D coinFit le_rfl key).1 root) :=
        congrArg (evalCircuit (sharedExpansionCircuit G length)) hMaterial
      _ = _ := (eval_sharedExpansionCircuit G length _ root).trans
        (expand_eq_treeExpand G hk _ length root)
  have hAssemble : evalCircuit assemble input = bitsAppend cipher (evalCircuit pad key) := by
    calc
      evalCircuit assemble input = bitsAppend (evalCircuit cipherWire input)
          (evalCircuit pad (evalCircuit keyWire input)) := by
        exact (Circuit.eval_append _ _ _).trans
          (congrArg (bitsAppend (evalCircuit cipherWire input)) (Circuit.eval_comp _ _ _))
      _ = _ := congrArg₂ bitsAppend hRight (congrArg (evalCircuit pad) hLeft)
  calc
    evalCircuit (symmetricDecryptCircuit D qId length step) input =
        evalCircuit (xorCircuit length) (evalCircuit assemble input) :=
      Circuit.eval_comp _ _ _
    _ = evalCircuit (xorCircuit length) (bitsAppend cipher (evalCircuit pad key)) :=
      congrArg (evalCircuit (xorCircuit length)) hAssemble
    _ = _ := (eval_xorCircuit_append _ _).trans (congrArg (cipher + ·) hPad)

theorem size_symmetricDecryptCircuit {m out qId h k length : ℕ} (D : AtLength m out)
    (hk : 0 < k) (hl : 0 < length) (step : def_circuit (h * D.indexWidth + k) (2 * k)) :
    circuitSize (symmetricDecryptCircuit D qId length step) ≤
      length * (circuitSize (symmetricGenerator D qId step).sampleWiring.circuit +
        6 * circuitSize step + 20) := by
  let G := symmetricGenerator D qId step
  let A := castCircuitInput (Nat.zero_add (h * qId)) G.sampleWiring.circuit
  let material := A.parallel (Circuit.wiring Boolean.signature (id : Fin k → Fin k))
  have hCast {a b c : ℕ} (eq : a = b) (F : def_circuit a c) :
      circuitGateCost (castCircuitInput eq F) = circuitGateCost F := by
    subst b
    rfl
  have hA : circuitGateCost A = circuitGateCost G.sampleWiring.circuit :=
    hCast _ _
  have hPad := cost_sharedExpansionCircuit G hk length
  have hXor := gateCost_xorCircuit_le length
  have hPorts := ports_le_circuitSize step
  have hwork : expansionNodes k length * circuitGateCost step ≤
      length * (2 * circuitSize step) := by
    have h := Nat.mul_le_mul (expansionNodes_le_two_mul hk length)
      (circuitGateCost_le_circuitSize step)
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using h
  have hTotal := Nat.le_mul_of_pos_left
    (circuitSize G.sampleWiring.circuit + 4 * circuitSize step) hl
  have hSamplerCost := circuitSize_eq_ports_add_gateCost G.sampleWiring.circuit
  have hMaterial : circuitGateCost material = circuitGateCost A := by
    simp [material, Circuit.parallel]
  let keyWire := Circuit.wiring Boolean.signature (Fin.castAdd length :
    Fin (h * qId + k) → Fin (h * qId + k + length))
  let cipherWire := Circuit.wiring Boolean.signature (Fin.natAdd (h * qId + k) :
    Fin length → Fin (h * qId + k + length))
  change circuitSize ((xorCircuit length).comp (cipherWire.append
    (((sharedExpansionCircuit G length).comp material).comp keyWire))) ≤
    length * (circuitSize G.sampleWiring.circuit + 6 * circuitSize step + 20)
  rw [circuitSize_eq_ports_add_gateCost]
  simp only [circuitGateCost_comp, circuitGateCost_append, cipherWire, keyWire,
    circuitGateCost_wiring, Nat.zero_add, hMaterial, hA]
  change G.wiringWidth + k + 2 * k ≤ circuitSize step at hPorts
  have hSampler : circuitSize G.sampleWiring.circuit =
      (0 + h * qId) + 2 * G.wiringWidth + circuitGateCost G.sampleWiring.circuit := hSamplerCost
  change circuitGateCost (sharedExpansionCircuit G length) ≤
    expansionNodes k length * circuitGateCost step + 1 at hPad
  simp only [Nat.mul_add] at hTotal ⊢
  have hTwo : length * 2 ≤ length * 6 := Nat.mul_le_mul_left _ (by decide)
  have hK : k ≤ circuitSize step := by omega
  have hLenK := Nat.le_mul_of_pos_left (circuitSize step) hl
  have hMul : length * (6 * circuitSize step) =
      length * (4 * circuitSize step) + length * (2 * circuitSize step) := by ring
  rw [hMul]
  omega

theorem symmetricView_eq_sharedCiphertext {m out qId h k width length : ℕ}
    (D : AtLength m out) (coinFit : D.idSampler.coins ≤ qId) (hk : 0 < k)
    (keyFit : symKeyWidth qId h k ≤ width)
    (step : def_circuit (h * D.indexWidth + k) (2 * k))
    (message : def_bits length) :
    symView (width := width) D (fixPrefix step) coinFit keyFit message =
      sharedCiphertext (symmetricGenerator D qId step) message := by
  let G := symmetricGenerator D qId step
  let A := G.sampleWiring
  let encrypt := fun key : def_bits (h * qId + k) =>
    symEncrypt D (fixPrefix step) coinFit le_rfl key message
  let fit : h * qId + k ≤ width := keyFit
  have hPrefix := uniformBits_map_prefix fit
  calc
    _ = ((uniformBits width).map (fun (key : def_bits width) j => key (Fin.castLE fit j))).map
        encrypt := by rw [PMF.map_comp]; rfl
    _ = (uniformBits (h * qId + k)).map encrypt :=
      congrArg (PMF.map encrypt) hPrefix
    _ = _ := by
      change (uniformBits (h * qId + k)).map encrypt =
        (A.law Fin.elim0).bind (fun W => (uniformBits k).map (fun root => message + expand G W length root))
      rw [← uniformBits_append_expansion, PMF.map_bind, def_algo.law, PMF.bind_map]
      apply congrArg ((uniformBits (h * qId)).bind)
      funext coins
      rw [PMF.map_comp]
      apply congrArg ((uniformBits k).map)
      funext root
      have hI := run_packedPaddedIndexSampler D coinFit coins root
      have hRoot : (symKeyMaterial D coinFit le_rfl (bitsAppend coins root)).2 = root := by
        funext j
        exact Fin.append_right coins root j
      change encrypt (bitsAppend coins root) = message + expand G (A.run Fin.elim0 coins) length root
      calc
        _ = message + treeExpand (fixPrefix step (A.run Fin.elim0 coins)) root length := by
          have hp : symKeyMaterial D coinFit le_rfl (bitsAppend coins root) =
              (A.run Fin.elim0 coins, root) := Prod.ext hI.symm hRoot
          unfold encrypt symEncrypt
          exact congrArg (fun p => message + treeExpand (fixPrefix step p.1) p.2 length) hp
        _ = _ := congrArg (message + ·) (expand_eq_treeExpand G hk _ length root).symm

end Obfuscation.FE1

end
