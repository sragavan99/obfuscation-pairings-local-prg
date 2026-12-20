module

public import Obfuscation.Defs.FE1.Decrypt
public import Obfuscation.Proofs.lem_routing

/-!
Provenance: new-here — `def:fe-scheme` and `lem:lengths`.

The input-only circuit is a legal function at cap one. Its dummy normal form
and its routed output exercise the same routing compiler as setup. The
functional-key layout tests use one routed output for requested arities zero
and one, and check that the decoder preserves the order of two outputs.
-/

@[expose] public section

namespace Obfuscation.FE1

open Cslib.Circuits
open Routing (Layout)

private def zeroOutputFunction : BoundedCircuit 1 1 0 :=
  ⟨Circuit.wiring Boolean.signature Fin.elim0, by decide⟩

private def zeroOutputWithGate : BoundedCircuit 3 1 0 :=
  ⟨⟨.gate .empty ⟨.not, fun _ => .input 0⟩, Fin.elim0⟩, by decide⟩

private def twoOutputFunction : def_circuit 1 2 :=
  ⟨.gate .empty ⟨.not, fun _ => .input 0⟩,
    fun i => if i.val = 0 then .input 0 else .gate 0⟩

example :
    let form := routedNormalForm zeroOutputFunction.val
    circuitSize zeroOutputFunction.val = 1 ∧
      form.inputs.isEmpty = true ∧ form.gates.isEmpty = true ∧
      form.values (fun _ => true) = #[false, true] ∧ List.ofFn form.output = [0] ∧
      form.siteDemand = 3 ∧ form.siteDemand ≤ Routing.M 2 ^ 2 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, by decide⟩
  decide +kernel

example : routedNormalForm zeroOutputWithGate.val = routedNormalForm zeroOutputFunction.val := rfl

example :
    ∃ layout : Layout 2 1 1,
      selectedLayout 2 zeroOutputFunction.val = some layout ∧
      List.ofFn (layout.eval (fun _ => true)) = [false] ∧
      List.ofFn (layout.eval (fun _ => false)) = [false] := by
  let form := routedNormalForm zeroOutputFunction.val
  have wf : form.WellFormed := by
    simp [form, routedNormalForm, dummyNormalForm, Routing.NormalCircuit.WellFormed,
      Routing.NormalCircuit.wireCount, Routing.NormalCircuit.sourceCount]
  have demand : form.siteDemand ≤ Routing.siteCount 2 := by decide +kernel
  obtain ⟨_, _, route⟩ := lem_routing_B
  obtain ⟨_, compiled, success, verified, _⟩ := route 2 1 1 form (by decide) (by decide) wf demand
  refine ⟨compiled.selected, congrArg (Option.map Routing.Compilation.selected) success, ?_, ?_⟩
  · rw [(verified.equivalents (fun _ => true)).1]
    decide +kernel
  · rw [(verified.equivalents (fun _ => false)).1]
    decide +kernel

example : List.ofFn (truncateOutputs (o := 0) (fun _ => true)) = [] := rfl

example {C : Configuration} {I : Instance} (key : FunctionalKey C I 0)
    (ct : Ciphertext C I key.publicKey.instructions) (hk : 0 < C.levels)
    (data : PublicPlan.SharingData (C := C) (I := I))
    (columns : Array (FunctionalKey.TargetWord (C := C) (I := I)))
    (hData : sharingForLayout (C.formulaBound I) key.layout = some data)
    (hColumns : key.rootOutputs (publicPlan C I (C.rows I key.publicKey.wirings) hk) data ct =
      some columns) :
    (decryptKey key ct).map List.ofFn = some [] := by
  simp [decryptKey, hk, hData, hColumns, truncateOutputs]

example :
    selectedLayout 2 twoOutputFunction =
      (Routing.compile 2 (Routing.normalize twoOutputFunction)).map Routing.Compilation.selected := by
  have normalized : routedNormalForm twoOutputFunction = Routing.normalize twoOutputFunction := rfl
  exact congrArg (fun form => (Routing.compile 2 form).map Routing.Compilation.selected) normalized

example :
    let output : def_bits 2 := fun i => i.val == 0
    List.ofFn (truncateOutputs (o := 2) output) = [true, false] := by
  decide

example {C : Configuration} {I : Instance} {o : ℕ} (key : FunctionalKey C I o) :
    key.layoutFrame.length =
      2 * ((WordParser.natWord o).length + (Routing.layoutWord key.layout).length) + 1 := by
  rw [FunctionalKey.layoutFrame, keyLayoutWord, Cslib.Encoding.length_delimit, List.length_append]

private def oneOutputLayout : Layout 1 1 1 where
  cell v := if v.number.val = 1 then .const true else .zero
  output _ := ⟨.computation, 1⟩

private def zeroArityLayoutWord := keyLayoutWord 0 oneOutputLayout

set_option maxRecDepth 4096 in
example :
    (readKeyLayoutWord 1 1 0 zeroArityLayoutWord).map (keyLayoutWord 0) =
      some zeroArityLayoutWord := by
  decide +kernel

example : (readKeyLayoutWord 1 1 1 zeroArityLayoutWord).isNone = true := by
  decide +kernel

example : (readKeyLayoutWord 1 1 0 (keyLayoutWord 1 oneOutputLayout)).isNone = true := by
  decide +kernel

private def noOutputLayout : Layout 1 1 0 := ⟨fun _ => .zero, Fin.elim0⟩

set_option maxRecDepth 4096 in
example :
    (readKeyLayoutWord 1 1 0 (WordParser.natWord 0 ++ Routing.layoutWord noOutputLayout)).isNone =
      true := by
  decide +kernel

private def twoOutputLayout : Layout 1 1 2 where
  cell v := if v.number.val = 1 then .const true else .zero
  output i := ⟨.computation, if i.val = 0 then 1 else 0⟩

set_option maxRecDepth 4096 in
example :
    (readKeyLayoutWord 1 1 2 (keyLayoutWord 2 twoOutputLayout)).map
      (fun layout => List.ofFn fun i => (layout.output i).number.val) = some [1, 0] := by
  decide +kernel

end Obfuscation.FE1

end
