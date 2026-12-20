module

public import Obfuscation.Lib.FE1.PaddedJointNormalizeInputs
public import Obfuscation.Lib.FE1.PaddedJointNormalizeGates
public import Obfuscation.Defs.FE1.Padded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.OfFn

/-!
Checks the complete uniform emission of `Routing.normalCircuitWord`, with
the dummy circuit at requested arity zero.
Outside Lean: cslib-frontier's `reencodeList`, `encoding_comp`,
`optionElimWithInput`, and `listGetDWithInput`, Mathlib's
`List.ofFn_getElem_eq_map`, and Lean's `Array.getElem?_toList`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Complexity Routing Turing.MultiTapeTM ComputableInPolyTime

abbrev jointNormalizeCodeEncoding : (ℕ × CircuitCode) ↪ List Bool := encProd encUnary Universal.encUnaryProgramCode

def jointNormalizeCode (p : ℕ × CircuitCode) : NormalLayoutCode :=
  let code := p.2
  let state := jointNormalizeInputs (p.1, code.1.length, code.1.flatMap Prod.snd ++ code.2)
  let gates := jointNormalizeGates ((state.1.length, p.1, state.2), code.1)
  (state.1, gates.2.1, code.2.map fun j => gates.1.getD j 0)

theorem jointNormalizeCode_polyTime :
    ComputableInPolyTime jointNormalizeCode jointNormalizeCodeEncoding encNormalLayoutCode := by
  let p := id' (encIn := jointNormalizeCodeEncoding)
  let line := snd jointNormalizeCodeEncoding Universal.encAssemblyGate
  let reads := listAppend' (flatMapWithInput (f := fun _ a => a.2) p.snd'.fst' line.snd') p.snd'.snd'
  let input := jointNormalizeInputs_polyTime.comp (p.fst'.prod
    (((length_list Universal.encAssemblyGate).comp p.snd'.fst').prod reads))
  let gates := jointNormalizeGates_polyTime.comp
    ((((length_list encUnary).comp input.fst').prod (p.fst'.prod input.snd')).prod p.snd'.fst')
  let out := listGetDWithInput (fst (encList encUnary) encUnary) (snd (encList encUnary) encUnary) 0
  let outs := mapWith out gates.fst' p.snd'.snd'
  let gate := id' (encIn := encUnaryGateData)
  have gateBinary : ComputableInPolyTime (fun g : NormalGateData => g) encUnaryGateData encGateData :=
    (reencodeList gate.fst' unary_to_binary).prod gate.snd'
  exact (reencodeList input.fst' unary_to_binary).prod
    ((reencodeList gates.snd'.fst' gateBinary).prod (reencodeList outs unary_to_binary))

theorem jointNormalizeCode_eq {n o : ℕ} (C : def_circuit n o) : jointNormalizeCode (n, C.code) = (normalize C).asData := by
  let read := (C.code.1.flatMap Prod.snd ++ C.code.2).foldl
    (fun (flags : Array Bool) w => flags.setIfInBounds w true) (Array.replicate n false)
  let scan := (List.finRange n).foldl (recordInput read) (#[], Array.replicate (n + C.code.1.length) 0)
  let run := C.code.1.foldl (recordGate scan.1.size) (scan.2, #[], n)
  have hInput : jointNormalizeInputs (n, C.code.1.length, C.code.1.flatMap Prod.snd ++ C.code.2) =
      (scan.1.toList.map Fin.val, scan.2.toList) := jointNormalizeInputs_eq ..
  have hRun : jointNormalizeGates ((scan.1.size, n, scan.2.toList), C.code.1) =
      (run.1.toList, run.2.1.toList.map NormalGate.asData, run.2.2) := jointNormalizeGates_eq ..
  have hOutputs : C.code.2.map (fun j => run.1.toList.getD j 0) =
      List.ofFn (fun i : Fin o => run.1.getD (C.code.2.toArray.getD i.val 0) 0) := by
    apply List.ext_getElem (by simp [Circuit.code])
    intro i hi hj
    rw [List.getElem_map, List.getElem_ofFn]
    have hi' : i < C.code.2.length := by simpa only [List.length_map] using hi
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList,
      List.getElem?_eq_getElem hi', Option.getD_some, List.getElem?_toArray]
  unfold jointNormalizeCode
  dsimp only
  rw [hInput, List.length_map, Array.length_toList, hRun, hOutputs]
  rfl

abbrev jointFunctionInputEncoding : (FEParameters × List Bool) ↪ List Bool := encProd feParameterEncoding encBits

def jointNormalWord (p : ℕ × NormalLayoutCode) : List Bool := encProd encNat encNormalLayoutCode p

private theorem jointNormalWord_polyTime :
    ComputableInPolyTime jointNormalWord (encProd encUnary encNormalLayoutCode) encBits :=
  encoding_comp ((unary_to_binary.comp (fst encUnary encNormalLayoutCode)).prod (snd encUnary encNormalLayoutCode))

def jointRoutedNormalWord (p : FEParameters × List Bool) : List Bool :=
  let (_, n, cap, o) := p.1
  if o = 0 then jointNormalWord (n, ([], [], [0]))
  else ((Universal.readProgramCode p.2).map fun code =>
    jointNormalWord (n, jointNormalizeCode (n, Universal.clampProgramCode (n + cap) code))).getD []

theorem jointRoutedNormalWord_polyTime :
    ComputableInPolyTime jointRoutedNormalWord jointFunctionInputEncoding encBits := by
  let codeEncoding := Circuit.encCode circuitGateEncoding
  let p := id' (encIn := jointFunctionInputEncoding)
  let n := p.fst'.snd'.fst'
  let cap := p.fst'.snd'.snd'.fst'
  let o := p.fst'.snd'.snd'.snd'
  let env := fst jointFunctionInputEncoding codeEncoding
  let code := snd jointFunctionInputEncoding codeEncoding
  let raw := Universal.clampProgramCode_polyTime.comp ((unary_add' n cap).comp env |>.prod code)
  let normal := jointNormalizeCode_polyTime.comp ((n.comp env).prod raw)
  let branch := jointNormalWord_polyTime.comp ((n.comp env).prod normal)
  let run := optionElimWithInput (body := fun (p : FEParameters × List Bool) code =>
      jointNormalWord (p.1.2.1, jointNormalizeCode (p.1.2.1, Universal.clampProgramCode (p.1.2.1 + p.1.2.2.1) code)))
    (Universal.readProgramCode_polyTime.comp p.snd') (const []) branch
  refine ((decide_eq' o (const 0)).ite (jointNormalWord_polyTime.comp (n.prod (const ([], [], [0])))) run).of_enc_eq ?_
  intro x
  simp only [jointRoutedNormalWord, Function.comp_apply, decide_eq_true_eq, Option.elim]
  split
  · rfl
  · cases Universal.readProgramCode x.2 <;> rfl

theorem jointRoutedNormalWord_eq {μ n cap o : ℕ} (f : BoundedCircuit cap n o) :
    jointRoutedNormalWord ((μ, n, cap, o), List.ofFn (def_code f)) = normalCircuitWord (routedNormalForm f.val) := by
  cases o with
  | zero => rfl
  | succ o =>
    simp only [jointRoutedNormalWord, Nat.succ_ne_zero, ite_false, Universal.readProgramCode_def_code, Option.map_some,
      Option.getD_some, Universal.clampProgramCode_code, jointNormalizeCode_eq, jointNormalWord, routedNormalForm,
      normalCircuitWord_eq_code]
    rfl

end Obfuscation.FE1

end
