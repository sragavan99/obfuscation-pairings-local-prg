module

public import Obfuscation.Defs.FE1.Encrypt
public import Obfuscation.Defs.FE1.Setup
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.NativeReadLaw
import Obfuscation.Lib.FE1.RoutedLayout
import Obfuscation.Lib.OpenPower.FormulaBounds
import Obfuscation.Proofs.lem_formula_encoding
import Obfuscation.Proofs.lem_dims

/-!
Outside Lean: Mathlib's `Real.sq_sqrt`, `Nat.cast_pow`, and
`Circuit.ofCode_code` from cslib-frontier's circuit encoding.
Uses Lean's `List.drop_append_length` and `List.take_append_of_le_length`.

Checks the public-work setup and encryption endpoints, including layout
and formula fit at every requested arity and the effect of appending the
setup tail.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits ExpGarbling OpenPower Routing Sharing

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem selectedLayoutFits (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) :
    ∃ layout, selectedLayout (C.gridLog I) f.val = some layout := by
  have w4 := (lem_dims C.generator C.compression C.constants I shape).1
  rw [← I.routingWidth_eq] at w4
  have sq : (16 * I.functionCap : ℕ) ≤ (C.matrixSide I) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 * Real.sqrt I.functionCap by positivity) w4 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    norm_num at h
    exact_mod_cast h
  have qpos : 0 < C.gridLog I := by
    by_contra! h
    have eq : C.gridLog I = 0 := by omega
    change 16 * I.functionCap ≤ (Routing.M (C.gridLog I)) ^ 2 at sq
    rw [eq] at sq
    change 16 * I.functionCap ≤ 1 at sq
    have hp := shape.2.2.1
    omega
  obtain ⟨layout, compiled, _, _⟩ := selectedLayout_correct qpos shape.2.2.1 sq f
  exact ⟨layout, compiled⟩

/-- At the public-work dimensions the compiler has room for the selected normal form. -/
theorem publicWork_layout_fits (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o)
    (_wellFormed : (Routing.normalize f.val).WellFormed) :
    ∃ layout, selectedLayout (C.gridLog I) f.val = some layout :=
  selectedLayoutFits shape f

private theorem sharingAtLayout (layout : Layout (C.gridLog I) I.messageWidth o) :
    ∃ data : SharingPublic (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I) (C.extendedWidth I),
      sharingForLayout (C.formulaBound I) layout = some data := by
  let h := C.sharingIndex I
  let width := C.scalarTapeWidth I
  let W := C.groupW I
  let S₀ := C.formulaBound I
  have share : h + 1 = I.shareCount C.generator C.compression C.constants :=
    I.sharingIndex_succ C.generator C.compression C.constants
  have cap : formulaSizeBound width W (h + 1) = S₀ := by rw [share]
  have sizes (cell : SharingCell (C.matrixSide I))
      (i : Fin (encodedBitCount (C.gridLog I) width W (h + 1))) :
      (cellBitFormula layout cell i).size ≤ S₀ := by
    rw [← cap]
    exact cellFormula_size_le _ _ _
  have fit (cell : SharingCell (C.matrixSide I))
      (i : Fin (encodedBitCount (C.gridLog I) width W (h + 1))) :
      (cellBitFormula layout cell i).size ≤ S₀ ∧
        (cellBitFormula layout cell i).vertexCount ≤ formulaPaddingIndex S₀ + 2 :=
    ⟨sizes cell i, (formulaPadding_fits _ S₀ (sizes cell i)).1⟩
  unfold sharingForLayout
  rw [dite_eq_left fit]
  exact ⟨_, rfl⟩

/-- A valid bounded circuit has a setup plan on every tape. -/
theorem prepareSetup_some (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) :
    ∃ S : SetupPlan C I o, prepareSetup C I o (List.ofFn (def_code f)) tape = some S := by
  obtain ⟨layout, hLayout⟩ := selectedLayoutFits shape f
  obtain ⟨sharing, hSharing⟩ := sharingAtLayout layout
  let index := tapeWord (C.indexTapeWidth I) 0 tape
  obtain ⟨wirings, hWirings⟩ := C.wiringsFromIndices_some I shape (C.indicesFromTape I index)
  dsimp only [index] at hWirings
  have hasLevels := C.levels_pos valid
  simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code, bind, Option.bind_some,
    dite_eq_left f.property, dite_eq_left hasLevels, Configuration.wiringsFromIndexTape, hWirings,
    prepareSetupFromPublic, hLayout, hSharing, pure]
  exact ⟨_, rfl⟩

/-- A well-formed normalized circuit has a setup plan on every prescribed prefix. -/
theorem publicWork_prepareSetup (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o)
    (_wellFormed : (Routing.normalize f.val).WellFormed)
    (prefixBits : def_bits (C.setupPrefixWidth I)) :
    ∃ S : SetupPlan C I o, prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn prefixBits) = some S :=
  prepareSetup_some valid shape f (List.ofFn prefixBits)

private theorem tapeWord_append_of_fits (head tail : List Bool) (w start : ℕ)
    (fits : start + w ≤ head.length) : tapeWord w start (head ++ tail) = tapeWord w start head := by
  unfold tapeWord
  rw [← Cslib.BitString.ofList_take w ((head ++ tail).drop start),
    ← Cslib.BitString.ofList_take w (head.drop start)]
  congr 1
  rw [List.take_drop, List.take_drop, List.take_append_of_le_length fits]

/-- The scalar setup tail leaves the already parsed setup prefix unchanged. -/
theorem publicWork_setup_issue (valid : C.Valid) (f : BoundedCircuit I.functionCap I.messageWidth o)
    (prefixBits : def_bits (C.setupPrefixWidth I)) (S : SetupPlan C I o)
    (prepared : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn prefixBits) = some S)
    (tail : List Bool) :
    setup C I o (List.ofFn (def_code f)) (List.ofFn prefixBits ++ tail) =
      ((S.issue tail).publicKey.word, (S.issue tail).word) := by
  let head := List.ofFn prefixBits
  have headLen : head.length = C.setupPrefixWidth I := List.length_ofFn
  have indexFit : 0 + C.indexTapeWidth I ≤ head.length := by
    rw [headLen, Nat.zero_add]
    exact Nat.le_add_right ..
  have groupFit (t : Fin C.levels) :
      C.indexTapeWidth I + t.val * C.groupTapeWidth I + C.groupTapeWidth I ≤ head.length := by
    rw [headLen, Configuration.setupPrefixWidth]
    have bound := Nat.mul_le_mul_right (C.groupTapeWidth I) t.isLt
    rw [Nat.succ_mul] at bound
    omega
  have groupsEq :
      (fun t : Fin C.levels => tapeWord (C.groupTapeWidth I)
        (C.indexTapeWidth I + t.val * C.groupTapeWidth I) (head ++ tail)) =
      (fun t : Fin C.levels => tapeWord (C.groupTapeWidth I)
        (C.indexTapeWidth I + t.val * C.groupTapeWidth I) head) :=
    funext fun t => tapeWord_append_of_fits head tail _ _ (groupFit t)
  have prepareEq :
      prepareSetup C I o (List.ofFn (def_code f)) (head ++ tail) =
        prepareSetup C I o (List.ofFn (def_code f)) head := by
    simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code,
      bind, Option.bind_some, dite_eq_left f.property, dite_eq_left (C.levels_pos valid)]
    rw [tapeWord_append_of_fits head tail _ _ indexFit, groupsEq]
  have drop : (head ++ tail).drop (C.setupPrefixWidth I) = tail := by
    simpa only [head, List.length_ofFn] using (List.drop_append_length (l₁ := head) (l₂ := tail))
  change ((prepareSetup C I o (List.ofFn (def_code f)) (head ++ tail)).map _).getD ([], []) = _
  rw [prepareEq, show prepareSetup C I o (List.ofFn (def_code f)) head = some S from prepared]
  dsimp only [head] at drop
  simp only [Option.map_some, Option.getD_some, drop]

/-- An issued key reaches the typed encryption function with no parser failure. -/
theorem publicWork_encrypt_issued (valid : C.Valid) (S : SetupPlan C I o)
    (x : def_bits I.messageWidth) (tail tape : List Bool) :
    ∃ E : EncryptionState C I, encryptionState (S.issue tail).publicKey x tape = some E ∧
      E.pk = (S.issue tail).publicKey ∧ encrypt C I (S.issue tail).publicKey.word x tape = E.ciphertext.word := by
  have hread : PublicKey.read C I (S.issue tail).publicKey.word = some ((S.issue tail).publicKey, []) := by
    simpa using PublicKey.read_word (S.issue tail).publicKey []
  simp only [encrypt, hread, bind, Option.bind_some, List.isEmpty_nil, guard, ite_true, Option.pure_def,
    encryptionState, dite_eq_left (C.seedFits I valid), Option.getD_some]
  exact ⟨_, rfl, rfl, rfl⟩

end Obfuscation.FE1

end
