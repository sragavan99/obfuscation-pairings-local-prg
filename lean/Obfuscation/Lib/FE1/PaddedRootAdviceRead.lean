module

public import Obfuscation.Lib.FE1.PaddedRootAdviceSlots
import Obfuscation.Lib.Routing.Address
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import Mathlib.Data.List.Find
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: cslib-frontier's `findWithInput`, `optionElimWithInput` and
fixed-width list reads, and Lean's `List.find?_map` and `Nat.mod_add_div`.
Checks that numerical slot lookup reads the same first matching template bit as the native pattern evaluator.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables Sharing Routing Turing.MultiTapeTM ComputableInPolyTime

def rawRootSlotCompare (a b : RawRootSlot) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2 == b.2.2

theorem computable_rawRootSlotCompare {α : Type} {enc : α ↪ List Bool} {a b : α → RawRootSlot}
    (ha : ComputableInPolyTime a enc rawRootSlotEncoding) (hb : ComputableInPolyTime b enc rawRootSlotEncoding) :
    ComputableInPolyTime (fun p => rawRootSlotCompare (a p) (b p)) enc encBool :=
  bool_and.comp ((bool_and.comp ((unary_beq ha.fst' hb.fst').prod
    (unary_beq ha.snd'.fst' hb.snd'.fst'))).prod (unary_beq ha.snd'.snd' hb.snd'.snd'))

theorem rawRootSlotCompare_true (a b : RawRootSlot) : rawRootSlotCompare a b = true ↔ a = b := by
  simp [rawRootSlotCompare, Prod.ext_iff, and_assoc]

def rawRootBitsRead (slots : List RawRootSlot) (bits : List Bool) (target : RawRootSlot) : Bool :=
  let hit := (List.range 6).find? fun i => rawRootSlotCompare (slots.getD i (0, 0, 0)) target
  hit.elim false (fun i => bits.getD i false)

abbrev RawRootBitsReadInput := (List RawRootSlot × List Bool) × RawRootSlot
abbrev rawRootBitsReadInputEncoding : RawRootBitsReadInput ↪ List Bool :=
  encProd (encProd rawRootSlotsEncoding encBits) rawRootSlotEncoding

theorem computable_rawRootBitsRead :
    ComputableInPolyTime (fun p : RawRootBitsReadInput => rawRootBitsRead p.1.1 p.1.2 p.2)
      rawRootBitsReadInputEncoding encBool := by
  let p := id' (encIn := encProd rawRootBitsReadInputEncoding encUnary)
  have atSlot := listGetDWithInput p.fst'.fst'.fst' p.snd' (0, 0, 0)
  have guard := computable_rawRootSlotCompare atSlot p.fst'.snd'
  have hit := findWithInput (test := fun (p : RawRootBitsReadInput) i =>
    rawRootSlotCompare (p.1.1.getD i (0, 0, 0)) p.2) (range.comp (const (encIn := rawRootBitsReadInputEncoding) 6)) guard
  exact optionElimWithInput (body := fun p i => p.1.2.getD i false) hit (const false)
    (bitsGetDWithInput p.fst'.fst'.snd' p.snd' false)

def nativeRootBitOutput {q ell W h S : ℕ} (cell : SharingCell (Routing.M q))
    (template : Template q ell W h S) (bits : def_bits 6) :
    OutputMatrix (h + 1) (outputTypeCount q ell W h S) (Routing.M q) :=
  fun u typ j i =>
    let read := (List.finRange 6).find? fun r => templateSlotAt cell (paddedTemplateSlot template r) == (u, typ, i, j)
    read.elim false bits

theorem nativeRootSlotAt_injective {q ell W h S : ℕ} (cell : SharingCell (Routing.M q)) :
    Function.Injective (@templateSlotAt q ell W h S cell) := by
  intro a b eq
  obtain ⟨u, t, off⟩ := a
  obtain ⟨u', t', off'⟩ := b
  have hu := congrArg Prod.fst eq
  have ht := congrArg (fun p => p.2.1) eq
  change u = u' at hu
  change t = t' at ht
  subst u' t'
  have hr := congrArg (fun p => p.2.2.1.val) eq
  have hc := congrArg (fun p => p.2.2.2.val) eq
  let x := applyOffset off (gridSite cell.1 cell.2)
  let y := applyOffset off' (gridSite cell.1 cell.2)
  change x.val / M q = y.val / M q at hr
  change x.val % M q = y.val % M q at hc
  have sites : x = y := Fin.ext (by
    rw [← Nat.mod_add_div x.val (M q), ← Nat.mod_add_div y.val (M q), hr, hc])
  exact congrArg (fun off => (u, t, off)) (applyOffset_injective_at (gridSite cell.1 cell.2) sites)

theorem rawRootBitsRead_eq {q ell W h S : ℕ} (cell : SharingCell (Routing.M q))
    (template : Template q ell W h S) (bits : def_bits 6) (target : TemplateSlot q ell W h S) :
    rawRootBitsRead (List.ofFn fun i : Fin 6 => rawRootSlot (paddedTemplateSlot template i)) (List.ofFn bits)
      (rawRootSlot target) = readTemplateOutput (nativeRootBitOutput cell template bits) (templateSlotAt cell target) := by
  have enum : List.range 6 = (List.finRange 6).map Fin.val := by
    rw [← List.ofFn_eq_map, ofFn_val_eq_range]
  have cmp (i : Fin 6) : rawRootSlotCompare
      ((List.ofFn (fun j : Fin 6 => rawRootSlot (paddedTemplateSlot template j))).getD i.val (0, 0, 0))
      (rawRootSlot target) = (templateSlotAt cell (paddedTemplateSlot template i) == templateSlotAt cell target) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.getD_ofFn, rawRootSlotCompare_true, beq_iff_eq,
      rawRootSlot_injective.eq_iff, (nativeRootSlotAt_injective cell).eq_iff]
  unfold rawRootBitsRead readTemplateOutput nativeRootBitOutput
  rw [enum, List.find?_map]
  dsimp only [Function.comp_apply]
  change ((List.finRange 6).find? (fun i => rawRootSlotCompare
      ((List.ofFn (fun j : Fin 6 => rawRootSlot (paddedTemplateSlot template j))).getD i.val (0, 0, 0))
      (rawRootSlot target)) |>.map Fin.val).elim false (fun i => (List.ofFn bits).getD i false) =
    ((List.finRange 6).find? (fun i => templateSlotAt cell (paddedTemplateSlot template i) == templateSlotAt cell target)).elim false bits
  rw [List.find?_congr rfl (fun i _ => cmp i)]
  cases (List.finRange 6).find? (fun i => templateSlotAt cell (paddedTemplateSlot template i) == templateSlotAt cell target) with
  | none => rfl
  | some i => exact List.getD_ofFn bits i false

theorem nativeRootBitOutput_at_cell {q ell W h S : ℕ} (cell : SharingCell (Routing.M q))
    (template : Template q ell W h S) (bits : def_bits 6) (u : Fin (h + 1))
    (typ : Fin (outputTypeCount q ell W h S)) :
    readTemplateOutput (nativeRootBitOutput cell template bits) (templateSlotAt cell (u, typ, none)) =
      nativeRootBitOutput cell template bits u typ cell.2 cell.1 := by
  have hp : 0 < M q := Nat.two_pow_pos _
  have hr : (gridSite cell.1 cell.2).row = cell.1 := by
    apply Fin.ext
    change (cell.1.val * M q + cell.2.val) / M q = cell.1.val
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt cell.2.isLt, Nat.zero_add]
  have hc : (gridSite cell.1 cell.2).column = cell.2 := by
    apply Fin.ext
    change (cell.1.val * M q + cell.2.val) % M q = cell.2.val
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt cell.2.isLt]
  change nativeRootBitOutput cell template bits u typ (gridSite cell.1 cell.2).column
    (gridSite cell.1 cell.2).row = _
  rw [hr, hc]

end Obfuscation.FE1.PublicWorkNetwork

end
