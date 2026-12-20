module

public import Obfuscation.Lib.FE1.PublicWorkSelectorInput

/-!
Checks the selector fold of a level. Every selector reads the same original
quadratic registers and appends its own two entry lists. The final registers
preserve both list orders and all original wire addresses.
Outside Lean: Lean's `List.map_ofFn`, `List.flatMap_cons`, and `Fin.ext`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network

variable {F : def_pairing} {κ ell : ℕ}

def selectorAddedWidth (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) : ℕ :=
  let w := F.scalarLength κ
  maskCount S * w + matrixCount F κ S * matrixWidth w + columnCount F κ S * columnWidth w +
    shareCount S * columnWidth (SelectorPayWidth F κ) +
    (S.leftCount F κ + S.rightCount F κ) * w

theorem entryRegisters_eq_add (S : SelectionInstructions) (n : ℕ) :
    EntryRegisters S F κ n = n + selectorAddedWidth F κ S := by
  simp only [batchWidth_eq, selectorAddedWidth, Nat.add_mul, Nat.add_assoc, (slotCounts S).1, (slotCounts S).2]

/-- Register storage after a sequence of selectors. -/
def selectorFoldWidth (F : def_pairing) (κ : ℕ) :
    ℕ → List SelectionInstructions → ℕ
  | n, [] => n
  | n, S :: Ss => selectorFoldWidth F κ (EntryRegisters S F κ n) Ss

theorem selectorFoldWidth_eq (n : ℕ) (Ss : List SelectionInstructions) :
    selectorFoldWidth F κ n Ss = n + (Ss.map (selectorAddedWidth F κ)).sum := by
  induction Ss generalizing n with
  | nil => simp [selectorFoldWidth]
  | cons S Ss ih =>
    simp only [selectorFoldWidth, ih, entryRegisters_eq_add, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem le_selectorFoldWidth (n : ℕ) (Ss : List SelectionInstructions) :
    n ≤ selectorFoldWidth F κ n Ss := by
  rw [selectorFoldWidth_eq]
  exact Nat.le_add_right _ _

theorem le_entryRegisters (S : SelectionInstructions) (n : ℕ) : n ≤ EntryRegisters S F κ n := by
  rw [entryRegisters_eq_add]
  exact Nat.le_add_right _ _

def ShareInputs.widen {S : SelectionInstructions} {n m : ℕ} (h : n ≤ m) (W : ShareInputs F κ S n) :
    ShareInputs F κ S m where
  tape i := (W.tape i).castLE h
  row i b := (W.row i b).castLE h
  baseTwo p b := (W.baseTwo p b).castLE h
  baseOne p j b := (W.baseOne p j b).castLE h

def selectorBlock {n input : ℕ} (ell : ℕ) (S : SelectionInstructions)
    (P : Primitives) (old next : EncodedGroup F κ) (N : Network input n)
    (W : ShareInputs F κ S n) : Network input (EntryRegisters S F κ n) :=
  selectorNetwork S (P.weights old next ell) (P.shares old S) (P.entries next S) old next W N

def selectorFold {input : ℕ} (ell : ℕ) (P : Primitives) (old next : EncodedGroup F κ) :
    {n : ℕ} → (Ss : List SelectionInstructions) →
      Network input n → ((S : SelectionInstructions) → ShareInputs F κ S n) →
      Network input (selectorFoldWidth F κ n Ss)
  | _, [], N, _ => N
  | n, S :: Ss, N, W =>
    selectorFold ell P old next Ss (selectorBlock ell S P old next N (W S))
      (fun T => (W T).widen (le_entryRegisters (F := F) (κ := κ) S n))

theorem selectorBlock_registers_input {n input : ℕ} (ell : ℕ) (S : SelectionInstructions)
    (P : Primitives) (old next : EncodedGroup F κ) (N : Network input n)
    (W : ShareInputs F κ S n) (x : def_bits input) (i : Fin n) :
    (selectorBlock ell S P old next N W).registers x
      (i.castLE (le_entryRegisters (F := F) (κ := κ) S n)) = N.registers x i := by
  rw [show i.castLE (le_entryRegisters (F := F) (κ := κ) S n) = selectorInputWire S i from Fin.ext rfl]
  exact selectorNetwork_registers_input ..

theorem selectorFold_registers_input {n input : ℕ} (ell : ℕ) (P : Primitives)
    (old next : EncodedGroup F κ) (Ss : List SelectionInstructions) (N : Network input n)
    (W : (S : SelectionInstructions) → ShareInputs F κ S n) (x : def_bits input) (i : Fin n) :
    (selectorFold ell P old next Ss N W).registers x
      (i.castLE (le_selectorFoldWidth (F := F) (κ := κ) n Ss)) = N.registers x i := by
  induction Ss generalizing n with
  | nil => rfl
  | cons S Ss ih =>
    let Q := selectorBlock ell S P old next N (W S)
    let R (T : SelectionInstructions) := (W T).widen (le_entryRegisters (F := F) (κ := κ) S n)
    change (selectorFold ell P old next Ss Q R).registers x
      ((i.castLE (le_entryRegisters (F := F) (κ := κ) S n)).castLE (le_selectorFoldWidth (F := F) (κ := κ) _ Ss)) = _
    rw [ih]
    exact selectorBlock_registers_input ..

/-- Left entry word addresses after the complete selector fold, in selector order. -/
def leftFoldWires (F : def_pairing) (κ : ℕ) : (n : ℕ) → (Ss : List SelectionInstructions) →
    List (Fin (F.scalarLength κ) → Fin (selectorFoldWidth F κ n Ss))
  | _, [] => []
  | n, S :: Ss =>
    List.ofFn (fun i : Fin (leftSlotCount S F κ) => fun b =>
      (leftEntryWire S i b).castLE (le_selectorFoldWidth (F := F) (κ := κ) (EntryRegisters S F κ n) Ss)) ++
    leftFoldWires F κ (EntryRegisters S F κ n) Ss

/-- Right entry word addresses after the complete selector fold, in selector order. -/
def rightFoldWires (F : def_pairing) (κ : ℕ) : (n : ℕ) → (Ss : List SelectionInstructions) →
    List (Fin (F.scalarLength κ) → Fin (selectorFoldWidth F κ n Ss))
  | _, [] => []
  | n, S :: Ss =>
    List.ofFn (fun i : Fin (rightSlotCount S F κ) => fun b =>
      (rightEntryWire S i b).castLE (le_selectorFoldWidth (F := F) (κ := κ) (EntryRegisters S F κ n) Ss)) ++
    rightFoldWires F κ (EntryRegisters S F κ n) Ss

theorem selectorFold_registers_entries {n input : ℕ} (ell : ℕ) (P : Primitives) (hP : P.Evaluation)
    (old next : EncodedGroup F κ) (hOld : 0 < old.order) (hNext : 0 < next.order)
    (Ss : List SelectionInstructions) (N : Network input n)
    (W : (S : SelectionInstructions) → ShareInputs F κ S n)
    (x : def_bits input) (bits : List Bool)
    (row : Fin 2 → old.Scalar) (base : (S : SelectionInstructions) → Pair S → SelectorEncodedTriple F κ)
    (hTape : ∀ S ∈ Ss, ∀ i, N.registers x ((W S).tape i) = bits[i]?.getD false)
    (hRow : ∀ S ∈ Ss, ∀ i b, N.registers x ((W S).row i b) = scalarWord (row i) b)
    (hBase₂ : ∀ S ∈ Ss, ∀ pair b, N.registers x ((W S).baseTwo pair b) = (base S pair).1 b)
    (hBase₁ : ∀ S ∈ Ss, ∀ pair i b, N.registers x ((W S).baseOne pair i b) = (base S pair).2 i b) :
    let net := selectorFold ell P old next Ss N W
    let get (S : SelectionInstructions) := selectorEncodedEntries old next S
      (S.selectorDrawWords F κ ell bits) (base S) row
    ((leftFoldWires F κ n Ss).map (fun w => net.registers x ∘ w),
      (rightFoldWires F κ n Ss).map (fun w => net.registers x ∘ w)) =
      ((Ss.flatMap fun S => (get S).1).map scalarWord, (Ss.flatMap fun S => (get S).2).map scalarWord) := by
  let get (S : SelectionInstructions) := selectorEncodedEntries old next S
    (S.selectorDrawWords F κ ell bits) (base S) row
  induction Ss generalizing n with
  | nil => rfl
  | cons S Ss ih =>
    let Q := selectorBlock ell S P old next N (W S)
    let R (T : SelectionInstructions) := (W T).widen (le_entryRegisters (F := F) (κ := κ) S n)
    have keep (i : Fin n) := selectorBlock_registers_input ell S P old next N (W S) x i
    have htail := ih Q R
      (fun T h i => (keep _).trans (hTape T (List.mem_cons_of_mem _ h) i))
      (fun T h i b => (keep _).trans (hRow T (List.mem_cons_of_mem _ h) i b))
      (fun T h p b => (keep _).trans (hBase₂ T (List.mem_cons_of_mem _ h) p b))
      (fun T h p i b => (keep _).trans (hBase₁ T (List.mem_cons_of_mem _ h) p i b))
    have hhead := selectorNetwork_registers_entries S (P.weights old next ell) (P.shares old S) (P.entries next S)
      old next (hP.weights old next hNext ell) (hP.shares old hOld S) (hP.entries next hNext S)
      (W S) N x bits row (base S) (hTape S List.mem_cons_self) (hRow S List.mem_cons_self)
      (hBase₂ S List.mem_cons_self) (hBase₁ S List.mem_cons_self)
    have lh := congrArg Prod.fst hhead
    have rh := congrArg Prod.snd hhead
    have lt := congrArg Prod.fst htail
    have rt := congrArg Prod.snd htail
    change ((leftFoldWires F κ n (S :: Ss)).map (fun w => (selectorFold ell P old next Ss Q R).registers x ∘ w),
      (rightFoldWires F κ n (S :: Ss)).map (fun w => (selectorFold ell P old next Ss Q R).registers x ∘ w)) =
      (((S :: Ss).flatMap fun T => (get T).1).map scalarWord, ((S :: Ss).flatMap fun T => (get T).2).map scalarWord)
    apply Prod.ext
    · simp only [leftFoldWires, List.map_append, List.map_ofFn, Function.comp_def, selectorFold_registers_input, List.flatMap_cons]
      exact congrArg₂ List.append lh lt
    · simp only [rightFoldWires, List.map_append, List.map_ofFn, Function.comp_def, selectorFold_registers_input, List.flatMap_cons]
      exact congrArg₂ List.append rh rt

end Obfuscation.FE1.SelectorNetwork

end
