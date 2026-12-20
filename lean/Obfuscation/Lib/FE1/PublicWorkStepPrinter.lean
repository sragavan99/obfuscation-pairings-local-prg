module

public import Obfuscation.Lib.FE1.PublicWorkStep
import CslibFrontier.Tactic.PolyTime

/-!
Checks that a typed register step has a uniform raw printer when its local
circuit and register indices have uniform printers.
Outside Lean: cslib-frontier's `computableInPolyTime_ofFn_unary`,
`computableInPolyTime_code_id`, and `computableInPolyTime_code_comp`.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork.Step

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {n o p : α → ℕ}

theorem computable_raw {Q : (a : α) → Step (n a) (o a)}
    (hi : ComputableInPolyTime (fun a => (Q a).inputs) enc encUnary)
    (hw : ComputableInPolyTime (fun a : Σ a, Fin (Q a).inputs => ((Q a.1).wires a.2).val)
      (Circuit.encWithFinUnary enc fun a => (Q a).inputs) encNat)
    (hc : ComputableInPolyTime (fun a => (Q a).circuit.code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (Q a).raw) enc rawStepEncoding :=
  (Circuit.computableInPolyTime_ofFn_unary hi hw).prod hc

theorem computable_raw_read {wires : (a : α) → Fin (o a) → Fin (n a)}
    (ho : ComputableInPolyTime o enc encUnary)
    (hw : ComputableInPolyTime (fun a : Σ a, Fin (o a) => (wires a.1 a.2).val)
      (Circuit.encWithFinUnary enc o) encNat) :
    ComputableInPolyTime (fun a => (read (wires a)).raw) enc rawStepEncoding :=
  computable_raw ho hw (Circuit.computableInPolyTime_code_id ho)

theorem computable_raw_read_words {wires : (a : α) → Fin (o a) → Fin (n a)}
    (ho : ComputableInPolyTime o enc encUnary)
    (hw : ComputableInPolyTime (fun a => List.ofFn fun i => (wires a i).val)
      enc (encList encNat)) :
    ComputableInPolyTime (fun a => (read (wires a)).raw) enc rawStepEncoding :=
  hw.prod (Circuit.computableInPolyTime_code_id ho)

theorem computable_raw_noInputs {C : (a : α) → def_circuit 0 (o a)}
    (hc : ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (noInputs (n := n a) (C a)).raw) enc rawStepEncoding := by
  exact (const []).prod hc

theorem computable_raw_serial {Q : (a : α) → Step (n a) (o a)}
    {C : (a : α) → def_circuit (o a) (p a)}
    (hq : ComputableInPolyTime (fun a => (Q a).raw) enc rawStepEncoding)
    (hc : ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (serial (C a) (Q a)).raw) enc rawStepEncoding := by
  have hi : ComputableInPolyTime (fun a => (Q a).inputs) enc encNat :=
    (unary_to_binary.comp ((length_list encNat).comp hq.fst')).of_enc_eq fun a => by simp [raw]
  exact hq.fst'.prod (Circuit.computableInPolyTime_code_comp hi hc hq.snd')

theorem computable_raw_parallel {Q : (a : α) → Step (n a) (o a)}
    {R : (a : α) → Step (n a) (p a)}
    (hq : ComputableInPolyTime (fun a => (Q a).raw) enc rawStepEncoding)
    (hr : ComputableInPolyTime (fun a => (R a).raw) enc rawStepEncoding) :
    ComputableInPolyTime (fun a => ((Q a).parallel (R a)).raw) enc rawStepEncoding := by
  have hi : ComputableInPolyTime (fun a => (Q a).inputs) enc encUnary :=
    ((length_list encNat).comp hq.fst').of_enc_eq fun a => by simp [raw]
  have hj : ComputableInPolyTime (fun a => (R a).inputs) enc encUnary :=
    ((length_list encNat).comp hr.fst').of_enc_eq fun a => by simp [raw]
  exact ((listAppend' hq.fst' hr.fst').of_enc_eq fun a => by
    exact congrArg (encList encNat) (rawInputs_parallel (Q a) (R a))).prod
    (computable_circuitParallel hi hj hq.snd' hr.snd')

theorem computable_raw_outputMap {Q : (a : α) → Step (n a) (o a)}
    {w : (a : α) → Fin (p a) → Fin (o a)}
    (hq : ComputableInPolyTime (fun a => (Q a).raw) enc rawStepEncoding)
    (hw : ComputableInPolyTime (fun a => List.ofFn fun i => (w a i).val) enc (encList encNat)) :
    ComputableInPolyTime (fun a => (outputMap (w a) (Q a)).raw) enc rawStepEncoding := by
  exact hq.fst'.prod ((computable_remapCodeOutputs hw hq.snd').of_enc_eq fun a => by
    exact congrArg Boolean.encCode (comapOutputs_code (w a) (Q a).circuit))

end Obfuscation.FE1.PublicWorkNetwork.Step

end
