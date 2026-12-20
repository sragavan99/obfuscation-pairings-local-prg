module

public import Obfuscation.Lib.FE1.PublicWorkLevelSelectors

/-!
Checks the assembly of consecutive encryption levels, preservation of earlier
output wires, and their exact evaluation in native ciphertext order.
Outside Lean: Lean's `List.ofFn_succ`, finite casts and list append and map laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib

variable {C : Configuration} {I : Instance}

structure LevelLoop (input n : ℕ) (N : Network input n) where
  width : ℕ
  network : Network input width
  wires : List (Fin width)
  preserves : N.Preserves network

namespace LevelLoop

def indices (levels t count : ℕ) (fits : t + count ≤ levels) : List (Fin levels) :=
  List.ofFn fun i : Fin count => ⟨t + i.val, (Nat.add_lt_add_left i.isLt t).trans_le fits⟩

theorem indices_succ (levels t count : ℕ) (fits : t + (count + 1) ≤ levels) :
    indices levels t (count + 1) fits =
      (⟨t, by omega⟩ : Fin levels) :: indices levels (t + 1) count (by omega) := by
  rw [indices, List.ofFn_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact Fin.ext (by simp only [Fin.val_succ]; omega)

theorem indices_all (levels : ℕ) : indices levels 0 levels (Nat.zero_add _).le = List.finRange levels := by
  rw [indices, List.finRange]
  congr 1
  funext i
  exact Fin.ext (Nat.zero_add _)

def run (P : LevelPrograms) (pk : PublicKey C I) {input : ℕ} :
    (count t : ℕ) → t + count ≤ C.levels → {n : ℕ} → (N : Network input n) →
      LevelInput C I n → LevelLoop input n N
  | 0, _, _, _, N, _ => ⟨_, N, [], Network.Preserves.refl N⟩
  | count + 1, t, fits, _, N, A =>
    let pos : Fin C.levels := ⟨t, by omega⟩
    let M := A.network P pk pos N
    let B := A.advance P N pk pos
    let tail := run P pk count (t + 1) (by omega) M B
    ⟨tail.width, tail.network, (A.ciphertextWires P pk pos).map (fun i => i.castLE tail.preserves.bound) ++ tail.wires,
      (A.network_preserves P pk pos N).trans tail.preserves⟩

theorem wires_length (P : LevelPrograms) (pk : PublicKey C I) {input : ℕ} (count t : ℕ)
    (fits : t + count ≤ C.levels) {n : ℕ} (N : Network input n) (A : LevelInput C I n) :
    (run P pk count t fits N A).wires.length =
      ((indices C.levels t count fits).map fun pos => PartialQuadWords.wordWidth C.pairing (C.groupIndex I)
        (pk.instructions.firstWidth (C := C) (I := I) pos)
        (pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) pos)).sum := by
  induction count generalizing t n with
  | zero => rfl
  | succ count ih =>
    let pos : Fin C.levels := ⟨t, by omega⟩
    let M := A.network P pk pos N
    let B := A.advance P N pk pos
    let tail := run P pk count (t + 1) (by omega) M B
    rw [indices_succ]
    change (List.map _ (A.ciphertextWires P pk pos) ++ tail.wires).length = _
    rw [List.length_append, List.length_map, A.ciphertextWires_length P pos pk]
    simp only [List.map_cons, List.sum_cons, tail, ih]
    rfl

theorem wires_eval (P : LevelPrograms) (eval : P.Evaluates) (E : EncryptionState C I)
    (positive : ∀ s : Fin C.levels, 0 < (E.pk.quad s).group.order)
    {plan : PublicPlan C I} (correct : plan.InstructionsCorrect) (hIns : E.pk.instructions = plan.instructions)
    {input : ℕ} (x : def_bits input) (count t : ℕ) (fits : t + count ≤ C.levels)
    {n : ℕ} (N : Network input n) (A : LevelInput C I n)
    (reads : ∀ ht : t < C.levels, A.Reads (N.registers x) E ⟨t, ht⟩) :
    let L := run P E.pk count t fits N A
    L.wires.map (L.network.registers x) = (indices C.levels t count fits).flatMap fun pos =>
      (E.levelCiphertext pos).word := by
  induction count generalizing t n with
  | zero => rfl
  | succ count ih =>
    let pos : Fin C.levels := ⟨t, by omega⟩
    let M := A.network P E.pk pos N
    let B := A.advance P N E.pk pos
    let tail := run P E.pk count (t + 1) (by omega) M B
    have hPos := reads pos.isLt
    have hNext (ht : t + 1 < C.levels) : B.Reads (M.registers x) E ⟨t + 1, ht⟩ :=
      A.advance_reads P N E pos x eval hPos positive correct hIns _ rfl
    have hKeep : (tail.network.registers x ∘ (fun i => i.castLE tail.preserves.bound)) = M.registers x :=
      funext (tail.preserves.registers x)
    change (List.map _ (A.ciphertextWires P E.pk pos) ++ tail.wires).map (tail.network.registers x) = _
    rw [indices_succ, List.map_append, List.map_map, hKeep, A.ciphertextWires_eval P N E pos x eval hPos (positive pos)]
    rw [show tail.wires.map (tail.network.registers x) = _ from ih _ _ M B hNext]
    rfl

end LevelLoop

end Obfuscation.FE1.PublicWorkNetwork

end
