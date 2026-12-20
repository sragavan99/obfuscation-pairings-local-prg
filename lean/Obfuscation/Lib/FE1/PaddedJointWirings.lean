module

public import Obfuscation.Lib.FE1.PaddedJointGroups
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.SPRG.TapePrefixCircuits
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.Block

/-!
Checks the polynomial-time compilation of the setup tape's sampled wirings.
Outside Lean: cslib-frontier's `evalCircuitOutputs_code`,
`computableInPolyTime_evalCircuitOutputs`, `BitString.block_apply`,
`flatMapToBitsWithInput`, and `PMF.mem_support_map_iff`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Cslib Cslib.Circuits Cslib.Complexity Cslib.Probability
  Turing.MultiTapeTM ComputableInPolyTime

def paddedJointIndexTape (C : Configuration) (p : PrinterInput) (u : ℕ) :
    def_bits (C.nativeGenerator (instanceOfShape p.1)).idSampler.coins :=
  let width := (C.nativeGenerator (instanceOfShape p.1)).idSampler.coins
  tapeWord width (u * width) p.2

def paddedJointIndexWord (C : Configuration) (p : PrinterInput × ℕ) : List Bool :=
  let I := instanceOfShape p.1.1
  evalCircuitOutputs (C.nativeGenerator I).idSampler.circuit.code (List.ofFn (paddedJointIndexTape C p.1 p.2))

theorem paddedJointIndexWord_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedJointIndexWord C) (encProd printerEncoding encUnary) encBits := by
  let p := id' (encIn := encProd printerEncoding encUnary)
  let m := (computable_nativeLength C).comp p.fst'.fst'
  let width := (SPRG.computable_idSampler_coins valid.1.2.2.2.1).comp m
  let tape := tapeWord_polyTime p.fst'.snd' width (unary_mul' p.snd' width)
  exact computableInPolyTime_evalCircuitOutputs ((SPRG.computable_idSampler_code valid.1.2.2.2.1).comp m) tape

private theorem paddedJointIndexTape_eq (C : Configuration) (p : PrinterInput)
    (u : Fin (C.shares (instanceOfShape p.1))) :
    paddedJointIndexTape C p u.val =
      BitString.block (tapeWord (C.indexTapeWidth (instanceOfShape p.1)) 0 p.2) u := by
  let width := (C.nativeGenerator (instanceOfShape p.1)).idSampler.coins
  funext j
  have pos : (finProdFinEquiv (u, j)).val = u.val * width + j.val := by
    rw [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  simp only [paddedJointIndexTape, tapeWord, BitString.block_apply, BitString.ofList, List.drop_zero,
    List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [pos]

theorem paddedJointIndexWord_eq (C : Configuration) (p : PrinterInput)
    (u : Fin (C.shares (instanceOfShape p.1))) :
    paddedJointIndexWord C (p, u.val) = List.ofFn (C.indicesFromTape (instanceOfShape p.1)
      (tapeWord (C.indexTapeWidth (instanceOfShape p.1)) 0 p.2) u) := by
  let A := (C.nativeGenerator (instanceOfShape p.1)).idSampler
  let tape := paddedJointIndexTape C p u.val
  have input : List.ofFn (bitsAppend Fin.elim0 tape) = List.ofFn tape := by
    rw [bitsAppend, List.ofFn_fin_append]
    simp
  calc
    paddedJointIndexWord C (p, u.val) = evalCircuitOutputs A.circuit.code (List.ofFn (bitsAppend Fin.elim0 tape)) := by
      rw [input]
      rfl
    _ = List.ofFn (A.run Fin.elim0 tape) := evalCircuitOutputs_code _ _
    _ = _ := by rw [show tape = _ from paddedJointIndexTape_eq C p u]; rfl

def paddedJointWiringWords (C : Configuration) (compile : ℕ × ℕ × List Bool → List Bool)
    (p : PrinterInput) : List Bool :=
  let I := instanceOfShape p.1
  (List.range (C.shares I)).flatMap fun u =>
    compile (C.nativeLength I, C.matrixSide I, paddedJointIndexWord C (p, u))

theorem paddedJointWiringWords_polyTime (C : Configuration) (valid : C.Valid)
    {compile : ℕ × ℕ × List Bool → List Bool}
    (hCompile : ComputableInPolyTime compile (encProd encUnary (encProd encUnary encBits)) encBits) :
    ComputableInPolyTime (paddedJointWiringWords C compile) printerEncoding encBits := by
  let p := id' (encIn := printerEncoding)
  let shape := (fst printerEncoding encUnary).fst'
  have dimensions := ((computable_nativeLength C).comp shape).prod ((computable_matrixSide C).comp shape)
  have block := hCompile.comp (dimensions.fst'.prod (dimensions.snd'.prod (paddedJointIndexWord_polyTime C valid)))
  exact flatMapToBitsWithInput (range.comp ((computable_shares C).comp p.fst')) block

theorem exists_paddedJointWirings (C : Configuration) (valid : C.Valid) :
    ∃ run : PrinterInput → List Bool, ComputableInPolyTime run printerEncoding encBits ∧
      ∀ p : PrinterInput, C.ValidInstance (instanceOfShape p.1) →
        ∀ wires : C.CompiledWirings (instanceOfShape p.1),
          C.wiringsFromIndexTape (instanceOfShape p.1)
            (tapeWord (C.indexTapeWidth (instanceOfShape p.1)) 0 p.2) = some wires →
          run p = (List.finRange (C.shares (instanceOfShape p.1))).flatMap (List.ofFn ∘ wires) := by
  obtain ⟨compile, hCompile, hCorrect⟩ := SPRG.TapeWiring.exists_compileTapeWiring C.generator
    C.constants.tapeExponent (fun m hm => (valid.1.2.2.1 m hm).1) valid.1.2.2.2.2.2.1 valid.1.2.2.2.2.1
  refine ⟨paddedJointWiringWords C compile, paddedJointWiringWords_polyTime C valid hCompile, ?_⟩
  intro p shape wires hWires
  let I := instanceOfShape p.1
  let indices := C.indicesFromTape I (tapeWord (C.indexTapeWidth I) 0 p.2)
  let fit := C.matrixFits I shape
  have hWires' : (if fits : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch then
      some fun u => (C.nativeGenerator I).tapeWiring C.generator.arity C.constants.tapeExponent (indices u) fits
      else none) = some wires := hWires
  rw [dite_eq_left fit, Option.some.injEq] at hWires'
  unfold paddedJointWiringWords
  dsimp only
  rw [show List.range (C.shares I) = (List.finRange (C.shares I)).map Fin.val by simp]
  simp only [List.flatMap_map, Function.comp_def]
  apply congrArg (fun f : Fin (C.shares I) → List Bool => (List.finRange (C.shares I)).flatMap f)
  funext u
  rw [paddedJointIndexWord_eq]
  change compile (C.nativeLength I, C.matrixSide I, List.ofFn (indices u)) = List.ofFn (wires u)
  have hSupport : indices u ∈ (C.nativeGenerator I).indexLaw.support := by
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨BitString.block (tapeWord (C.indexTapeWidth I) 0 p.2) u,
      PMF.mem_support_uniformOfFintype _, rfl⟩
  rw [hCorrect _ _ (C.nativeLength_pos I) fit (indices u) hSupport, ← hWires']

end Obfuscation.FE1

end
