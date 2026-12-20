module

public import Obfuscation.Lib.FE1.PublicWorkSetup
public import Obfuscation.Statements.def_instruction_list
import Obfuscation.Proofs.def_instruction_list
public import Obfuscation.Lib.FE1.OrderQuadCodec
import Mathlib.Algebra.BigOperators.Fin

/-!
Outside Lean: cslib-frontier's `Circuit.ofCode_code`, Mathlib's
`Nat.Prime.pos`, `Finset.sum_le_sum`, and `Finset.sum_add_distrib`.
Checks the public plan and instruction tape witnesses of an issued key and
the positive order of each encoded group.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem prepareSetupFromPublic_plan (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hk : 0 < C.levels) (wirings : C.CompiledWirings I)
    (groups : Fin C.levels → C.pairing.Desc (C.groupIndex I)) {S : SetupPlan C I o}
    (prepared : prepareSetupFromPublic C I o f hk wirings groups = some S) :
    S.plan = publicPlan C I (C.rows I S.wirings) S.hk := by
  unfold prepareSetupFromPublic at prepared
  cases layout : selectedLayout (C.gridLog I) f.val with
  | none => simp [layout] at prepared
  | some L =>
    simp only [layout, bind, Option.bind_some] at prepared
    cases sharing : sharingForLayout (ellP := C.scalarTapeWidth I) (W := C.groupW I)
        (h := C.sharingIndex I) (C.formulaBound I) L with
    | none => simp [sharing] at prepared
    | some data =>
      simp only [sharing, Option.bind_some, pure, Option.some.injEq] at prepared
      subst S
      rfl

theorem publicWork_prepared_plan (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) :
    S.plan = publicPlan C I (C.rows I S.wirings) S.hk := by
  simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code, bind, Option.bind_some,
    dite_eq_left f.property] at prepared
  split at prepared
  · rename_i hk
    cases wires : C.wiringsFromIndexTape I (tapeWord (C.indexTapeWidth I) 0 tape) with
    | none => simp [wires] at prepared
    | some wirings =>
      simp only [wires, Option.bind_some] at prepared
      exact prepareSetupFromPublic_plan f hk wirings _ prepared
  · cases prepared

theorem publicWork_prepared_instructions (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) :
    S.plan.InstructionsCorrect := by
  rw [publicWork_prepared_plan f tape prepared]
  exact (def_instruction_list C I valid shape S.hk S.wirings).1

namespace SetupPlan

theorem issue_group_eq (S : SetupPlan C I o) (tail : List Bool) (t : Fin C.levels) :
    ((S.issue tail).publicKey.quad t).group = EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t) := by
  change (quadSplitPublicKey (quadEncodePublicKey (S.quadMaster t tail).publicKey)).group = _
  rw [quadSplitPublicKey_encode]
  rfl

theorem issue_group_order_pos (S : SetupPlan C I o) (tail : List Bool) (t : Fin C.levels) :
    0 < ((S.issue tail).publicKey.quad t).group.order := by
  rw [S.issue_group_eq, EncodedGroup.ofDescription_order]
  exact (C.pairing.family.G₀.prime_order (C.pairing.publicDesc (C.groupIndex I) (S.groups t))).pos

end SetupPlan

theorem PublicPlan.InstructionsCorrect.rowDraws_le_tapeWidth {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (t : Fin C.levels) :
    (P.instructions.levels t).rowStart + 6 * C.scalarTapeWidth I ≤
      P.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) := by
  let cost (s : Fin C.levels) := 6 * C.scalarTapeWidth I +
    (((P.instructions.levels s).selectors.map fun S =>
      S.drawWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)).sum)
  have row : (P.instructions.levels t).rowStart =
      P.instructions.prefixWidth + ∑ s : Fin C.levels, if s < t then cost s else 0 :=
    correct.2.2.2 t
  have hSum : (∑ s : Fin C.levels, ((if s < t then cost s else 0) +
      (if s = t then cost s else 0))) ≤ ∑ s : Fin C.levels, cost s := by
    apply Finset.sum_le_sum
    intro s _
    by_cases he : s = t
    · subst s
      simp
    · by_cases hlt : s < t <;> simp [he, hlt]
  rw [Finset.sum_add_distrib, show (∑ s : Fin C.levels, if s = t then cost s else 0) = cost t by simp] at hSum
  calc
    _ ≤ (P.instructions.levels t).rowStart + cost t := Nat.add_le_add_left (Nat.le_add_right ..) _
    _ = P.instructions.prefixWidth + ((∑ s : Fin C.levels, if s < t then cost s else 0) + cost t) := by
      rw [row, Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add_left hSum _

theorem SetupPlan.issue_rowDraws_le_tapeWidth (S : SetupPlan C I o)
    (correct : S.plan.InstructionsCorrect) (tail : List Bool) (t : Fin C.levels) :
    (((S.issue tail).publicKey.instructions.levels t).rowStart + 6 * C.scalarTapeWidth I) ≤
      S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I) :=
  correct.rowDraws_le_tapeWidth t

end Obfuscation.FE1

end
