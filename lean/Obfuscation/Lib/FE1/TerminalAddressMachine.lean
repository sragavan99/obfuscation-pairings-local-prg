module

public import Obfuscation.Lib.FE1.TerminalPlanAddresses
public import Obfuscation.Lib.FE1.TerminalRawForest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: cslib-frontier's polynomial-time `bitsToNat`, `binary_mod'`,
`binary_to_unary_bounded`, `mapToBitsWithInput`, `bitsGetDWithInput`,
`BitString.binaryValue_reverse_ofFn`, and `List.getD_ofFn`.
Checks the raw address table read in polynomial time from the live compiled
wiring, with offsets supplied as configuration and instance advice.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalAddressWires := List (List (List (List ℕ)))
abbrev TerminalAddressWiresEncoding := encList TerminalAddressTableEncoding

abbrev TerminalAddressMachineInput := ℕ × List Bool × TerminalAddressWires
abbrev TerminalAddressMachineInputEncoding :=
  encProd encUnary (encProd Turing.MultiTapeTM.encBits TerminalAddressWiresEncoding)

def terminalReadAddress (cap : ℕ) (word : List Bool) (ports : List ℕ) : ℕ :=
  BitString.binaryValue ((ports.map fun i => word.getD i false).reverse) % (cap + 1)

theorem terminalReadAddress_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List ℕ => terminalReadAddress p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd Turing.MultiTapeTM.encBits (encList encUnary))) encUnary := by
  let input := encProd encUnary (encProd Turing.MultiTapeTM.encBits (encList encUnary))
  let hInput := ComputableInPolyTime.id' (encIn := input)
  let hP := ComputableInPolyTime.fst input encUnary
  let hI := ComputableInPolyTime.snd input encUnary
  have hBit := ComputableInPolyTime.bitsGetDWithInput hP.snd'.fst' hI false
  have hRead := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (p : ℕ × List Bool × List ℕ) i => p.2.1.getD i false) hInput.snd'.snd' hBit
  have hNat := ComputableInPolyTime.bitsBinaryValue.comp (ComputableInPolyTime.bitsReverse.comp hRead)
  have hCap := ComputableInPolyTime.unary_add' hInput.fst' (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_mod' hNat (ComputableInPolyTime.unary_to_binary.comp hCap)) hCap
    (fun _ => (Nat.mod_lt _ (Nat.succ_pos _)).le)

def terminalDecodeAddresses (p : TerminalAddressMachineInput) : TerminalAddressTable :=
  p.2.2.map fun root => root.map fun round => round.map (terminalReadAddress p.1 p.2.1)

theorem terminalDecodeAddresses_polyTime :
    ComputableInPolyTime terminalDecodeAddresses TerminalAddressMachineInputEncoding TerminalAddressTableEncoding := by
  let rootEnc := TerminalAddressTableEncoding
  let roundEnc := encList (encList encUnary)
  let input := TerminalAddressMachineInputEncoding
  let rootEnv := encProd input rootEnc
  let roundEnv := encProd rootEnv roundEnc
  let portsEnc := encList encUnary
  let hRoot := ComputableInPolyTime.snd input rootEnc
  let hRound := ComputableInPolyTime.snd rootEnv roundEnc
  let hWithRound := ComputableInPolyTime.fst roundEnv portsEnc
  let hPorts := ComputableInPolyTime.snd roundEnv portsEnc
  let hInput := ComputableInPolyTime.id' (encIn := input)
  have hRead := terminalReadAddress_polyTime.comp
    (hWithRound.fst'.fst'.fst'.prod (hWithRound.fst'.fst'.snd'.fst'.prod hPorts))
  have hRoundMap := ComputableInPolyTime.mapWithInput
    (f := fun (p : (TerminalAddressMachineInput × TerminalAddressTable) × List (List ℕ)) ports =>
      terminalReadAddress p.1.1.1 p.1.1.2.1 ports) hRound hRead
  have hRootMap := ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalAddressMachineInput × TerminalAddressTable) round =>
      round.map (terminalReadAddress p.1.1 p.1.2.1)) hRoot hRoundMap
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalAddressMachineInput) root => root.map fun round =>
      round.map (terminalReadAddress p.1 p.2.1)) hInput.snd'.snd' hRootMap

def terminalRootWireTable (C : Configuration) (I : Instance) : TerminalAddressWires :=
  List.ofFn fun root : TerminalRoot C I =>
    List.ofFn fun p : Fin C.levels =>
      List.ofFn fun row : Fin (C.matrixSide I) =>
        List.ofFn fun bit => (terminalRootAddressWire C I root p row bit).val

private theorem terminalReadPorts {n w : ℕ} (x : def_bits n) (wire : Fin w → Fin n) :
    (List.ofFn fun bit => (wire bit).val).map (fun i => (List.ofFn x).getD i false) =
      List.ofFn (x ∘ wire) := by
  rw [List.map_ofFn]
  apply congrArg (List.ofFn (n := w))
  funext bit
  exact List.getD_ofFn x (wire bit) false

theorem terminalReadAddress_ofPorts {n w cap : ℕ} (positive : 0 < cap) (x : def_bits n)
    (wire : Fin w → Fin n) :
    terminalReadAddress (cap - 1) (List.ofFn x) (List.ofFn fun bit => (wire bit).val) =
      (BitString.equivFin w (x ∘ wire)).val % cap := by
  unfold terminalReadAddress
  rw [terminalReadPorts x wire, BitString.binaryValue_reverse_ofFn, Nat.sub_add_cancel positive]

theorem terminalDecodeAddresses_eq {C : Configuration} {I : Instance} (data : TerminalWiringData C I) :
    terminalDecodeAddresses (C.nativeLength I - 1, List.ofFn (terminalWiringSource data), terminalRootWireTable C I) =
      terminalAddressTable (rootAddress (ellP := C.scalarTapeWidth I) (W := C.groupW I)
        (S₀ := C.formulaBound I) (arity := C.generator.arity) (C.rows I data.1) (C.nativeLength_pos I)) := by
  unfold terminalDecodeAddresses terminalAddressTable terminalRootWireTable terminalAddressList
  simp only [List.map_ofFn, Function.comp_def]
  apply congrArg (List.ofFn (n := _))
  funext root
  apply congrArg (List.ofFn (n := C.levels))
  funext p
  apply congrArg (List.ofFn (n := C.matrixSide I))
  funext row
  have hRead := terminalRootAddressWire_decode data root p row
  change terminalReadAddress (C.nativeLength I - 1) (List.ofFn (terminalWiringSource data))
    (List.ofFn fun bit => (terminalRootAddressWire C I root p row bit).val) = _
  exact (terminalReadAddress_ofPorts (C.nativeLength_pos I) (terminalWiringSource data)
    (terminalRootAddressWire C I root p row)).trans (congrArg (fun j : Fin (C.nativeLength I) => j.val) hRead)

end Obfuscation.FE1

end
