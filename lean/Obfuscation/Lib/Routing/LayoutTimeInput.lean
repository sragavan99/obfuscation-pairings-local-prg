module

public import Obfuscation.Defs.Routing.Compiler
public import Obfuscation.Lib.Routing.NormalCounts
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: cslib-frontier's `Encodings.Decoder` and `Encodings.Decoder.Nat`
(`Decoder.nat`, `Decoder.pair`, `Decoder.list`, `Decoder.decode_enc`) and
`Complexity.PolyTime.Nat.Binary` (`binary_min_unary`), with the composition
and simultaneous list traversal laws from `Complexity.PolyTime.List`.

This file checks that the layout machine can decode the frozen normal-circuit
word in polynomial time, preserving original input indices in binary and
capping its compact wire numbers before converting them to unary.
-/

@[expose] public section

namespace Obfuscation.Routing

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev NormalGateData := List ℕ × List Bool

abbrev NormalLayoutCode := List ℕ × List NormalGateData × List ℕ

abbrev encNormalLayoutCode : NormalLayoutCode ↪ List Bool :=
  encProd (encList encNat) (encProd (encList encGateData) (encList encNat))

abbrev encUnaryGateData : NormalGateData ↪ List Bool :=
  encProd (encList encUnary) encBits

abbrev encUnaryLayoutCode : NormalLayoutCode ↪ List Bool :=
  encProd (encList encNat) (encProd (encList encUnaryGateData) (encList encUnary))

def NormalGate.asData (gate : NormalGate) : NormalGateData :=
  (gate.arguments, match gate with
    | .unary _ f => [f false, f true]
    | .binary _ _ f => [f false false, f true false, f false true, f true true])

def NormalCircuit.asData {N o : ℕ} (C : NormalCircuit N o) : NormalLayoutCode :=
  (C.inputs.toList.map Fin.val, C.gates.toList.map NormalGate.asData, List.ofFn C.output)

theorem normalCircuitWord_eq_code {N o : ℕ} (C : NormalCircuit N o) :
    normalCircuitWord C = encProd encNat encNormalLayoutCode (N, C.asData) := rfl

def normalLayoutDecoder : Decoder (encProd encNat encNormalLayoutCode) :=
  Decoder.pair Decoder.nat (Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.pair (Decoder.list (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits))
      (Decoder.list Decoder.nat)))

def decodeNormalLayout (word : List Bool) : NormalLayoutCode :=
  (normalLayoutDecoder.decode word).2

theorem decodeNormalLayout_polyTime :
    ComputableInPolyTime decodeNormalLayout encBits encNormalLayoutCode :=
  (snd encNat encNormalLayoutCode).comp normalLayoutDecoder.computableInPolyTime

theorem decodeNormalLayout_eq {N o : ℕ} (C : NormalCircuit N o) :
    decodeNormalLayout (normalCircuitWord C) = C.asData := by
  rw [normalCircuitWord_eq_code, decodeNormalLayout, normalLayoutDecoder.decode_enc]

def capLayoutWires (cap : ℕ) (code : NormalLayoutCode) : NormalLayoutCode :=
  (code.1, code.2.1.map fun g => (g.1.map (min cap), g.2), code.2.2.map (min cap))

theorem capLayoutWires_polyTime : ComputableInPolyTime
    (fun p : ℕ × NormalLayoutCode => capLayoutWires p.1 p.2)
    (encProd encUnary encNormalLayoutCode) encUnaryLayoutCode := by
  let hCap := fst encUnary encNormalLayoutCode
  let hCode := snd encUnary encNormalLayoutCode
  let hGate := snd encUnary encGateData
  have hCapped : ComputableInPolyTime
      (fun p : ℕ × NormalGateData => (p.2.1.map (min p.1), p.2.2))
      (encProd encUnary encGateData) encUnaryGateData :=
    (mapWith binary_min_unary (fst encUnary encGateData) hGate.fst').prod hGate.snd'
  exact hCode.fst'.prod ((mapWith hCapped hCap hCode.snd'.fst').prod
    (mapWith binary_min_unary hCap hCode.snd'.snd'))

theorem capLayoutWires_eq {N o cap : ℕ} {C : NormalCircuit N o} (formed : C.WellFormed)
    (fits : C.wireCount ≤ cap) : capLayoutWires cap C.asData = C.asData := by
  unfold capLayoutWires NormalCircuit.asData
  congr 1
  apply Prod.ext
  · simp only [List.map_map]
    conv => rhs; rw [← List.map_id (C.gates.toList.map NormalGate.asData)]
    rw [List.map_map]
    apply List.map_congr_left
    intro gate hg
    change ((gate.arguments.map (min cap)), (gate.asData).2) = gate.asData
    have args : gate.arguments.map (min cap) = gate.arguments := by
      conv => rhs; rw [← List.map_id gate.arguments]
      apply List.map_congr_left
      intro w hw
      have bound := formed.read_bound (show w ∈ C.reads from
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨gate, hg, hw⟩))
      exact Nat.min_eq_right (bound.le.trans fits)
    rw [args]
    rfl
  · conv => rhs; rw [← List.map_id (List.ofFn C.output)]
    apply List.map_congr_left
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact Nat.min_eq_right ((formed.2.2.2 i).le.trans fits)

/-- Original input labels and truth-table rows are retained; compact wire numbers are capped. -/
def readLayoutCode (p : ℕ × List Bool) : NormalLayoutCode :=
  capLayoutWires p.1 (decodeNormalLayout p.2)

theorem readLayoutCode_polyTime :
    ComputableInPolyTime readLayoutCode (encProd encUnary encBits) encUnaryLayoutCode :=
  capLayoutWires_polyTime.comp ((fst encUnary encBits).prod
    (decodeNormalLayout_polyTime.comp (snd encUnary encBits)))

theorem readLayoutCode_spec {N o cap : ℕ} {C : NormalCircuit N o}
    (formed : C.WellFormed) (fits : C.wireCount ≤ cap) :
    readLayoutCode (cap, normalCircuitWord C) = C.asData := by
  unfold readLayoutCode
  rw [decodeNormalLayout_eq, capLayoutWires_eq formed fits]

end Obfuscation.Routing

end
