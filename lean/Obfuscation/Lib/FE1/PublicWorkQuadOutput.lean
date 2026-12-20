module

public import Obfuscation.Lib.FE1.PublicWorkQuadJobLaws
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Ring

/-!
Checks the final quadratic output order, the updated register count, and
lookup of the three base words of any omitted second-list coordinate.
Outside Lean: cslib-frontier's `ComputableInPolyTime.idxOfWithInput`,
`flatMapWithInput`, and natural arithmetic composition rules, and Lean's
`List.Nodup.idxOf_getElem` and `List.map_flatMap`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime

abbrev quadEasyCount (p : QuadJobInput) := p.2.2.1.length
abbrev quadOmittedCount (p : QuadJobInput) := p.2.2.2.length
abbrev quadFirstCount (p : QuadJobInput) := p.1.2.1
abbrev quadOneCount (p : QuadJobInput) := 3 + (2 * quadEasyCount p + (quadFirstCount p * 2 + 2 * quadOmittedCount p))

def quadAfterY1 (C : Configuration) (p : QuadJobInput) : ℕ :=
  p.2.1.1 + quadFirstCount p * quadElement C p.1 .one

def quadAfterOne (C : Configuration) (p : QuadJobInput) : ℕ :=
  quadAfterY1 C p + quadOneCount p * quadElement C p.1 .one

def rawQuadRegisterCount (C : Configuration) (p : QuadJobInput) : ℕ :=
  quadAfterOne C p + (quadEasyCount p + quadOmittedCount p) * quadElement C p.1 .two

theorem computable_quadFirstCount : ComputableInPolyTime quadFirstCount quadJobEncoding encUnary :=
  (id' (encIn := quadJobEncoding)).fst'.snd'.fst'

theorem computable_quadEasyCount : ComputableInPolyTime quadEasyCount quadJobEncoding encUnary :=
  (length_list encUnary).comp (id' (encIn := quadJobEncoding)).snd'.snd'.fst'

theorem computable_quadOmittedCount : ComputableInPolyTime quadOmittedCount quadJobEncoding encUnary :=
  (length_list encUnary).comp (id' (encIn := quadJobEncoding)).snd'.snd'.snd'

theorem computable_quadOneCount : ComputableInPolyTime quadOneCount quadJobEncoding encUnary :=
  unary_add' (const 3) (unary_add' (unary_mul' (const 2) computable_quadEasyCount)
    (unary_add' (unary_mul' computable_quadFirstCount (const 2)) (unary_mul' (const 2) computable_quadOmittedCount)))

theorem computable_quadAfterY1 (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (quadAfterY1 C) quadJobEncoding encNat :=
  binary_add' (id' (encIn := quadJobEncoding)).snd'.fst'.fst'
    (unary_to_binary.comp (unary_mul' computable_quadFirstCount
      ((computable_quadElement C valid .one).comp (id' (encIn := quadJobEncoding)).fst')))

theorem computable_quadAfterOne (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (quadAfterOne C) quadJobEncoding encNat :=
  binary_add' (computable_quadAfterY1 C valid) (unary_to_binary.comp (unary_mul' computable_quadOneCount
    ((computable_quadElement C valid .one).comp (id' (encIn := quadJobEncoding)).fst')))

theorem computable_rawQuadRegisterCount (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawQuadRegisterCount C) quadJobEncoding encNat :=
  binary_add' (computable_quadAfterOne C valid)
    (unary_to_binary.comp (unary_mul' (unary_add' computable_quadEasyCount computable_quadOmittedCount)
      ((computable_quadElement C valid .two).comp (id' (encIn := quadJobEncoding)).fst')))

abbrev quadLeftIndex (p : QuadJobInput) (i j : ℕ) := 3 + (i * quadEasyCount p + j)
abbrev quadRightIndex (p : QuadJobInput) (j i : ℕ) := 3 + (2 * quadEasyCount p + (2 * j + i))
abbrev quadBaseOneIndex (p : QuadJobInput) (i j : ℕ) :=
  3 + (2 * quadEasyCount p + (quadFirstCount p * 2 + (i * quadOmittedCount p + j)))

def quadOneRegisters (C : Configuration) (p : QuadJobInput) (j : ℕ) : List ℕ :=
  registerRun (quadAfterY1 C p + j * quadElement C p.1 .one) (quadElement C p.1 .one)

def quadTwoRegisters (C : Configuration) (p : QuadJobInput) (j : ℕ) : List ℕ :=
  registerRun (quadAfterOne C p + j * quadElement C p.1 .two) (quadElement C p.1 .two)

theorem computable_quadOneRegisters {α : Type} {enc : α ↪ List Bool} {p : α → QuadJobInput} {j : α → ℕ}
    (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc quadJobEncoding)
    (hJ : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => quadOneRegisters C (p a) (j a)) enc wireEncoding := by
  have one := (computable_quadElement C valid .one).comp hp.fst'
  exact computable_registerRun
    (binary_add' ((computable_quadAfterY1 C valid).comp hp) (unary_to_binary.comp (unary_mul' hJ one))) one

theorem computable_quadTwoRegisters {α : Type} {enc : α ↪ List Bool} {p : α → QuadJobInput} {j : α → ℕ}
    (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc quadJobEncoding)
    (hJ : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => quadTwoRegisters C (p a) (j a)) enc wireEncoding := by
  have two := (computable_quadElement C valid .two).comp hp.fst'
  exact computable_registerRun
    (binary_add' ((computable_quadAfterOne C valid).comp hp) (unary_to_binary.comp (unary_mul' hJ two))) two

/-- Addresses in native ciphertext order, excluding the omitted bases. -/
def rawQuadWordWires (C : Configuration) (p : QuadJobInput) : List ℕ :=
  (List.range 3).flatMap (quadOneRegisters C p) ++
    (List.range (quadFirstCount p)).flatMap (quadY1Registers C p.1 p.2.1.1) ++
    (List.range 2).flatMap (fun i => (List.range (quadEasyCount p)).flatMap fun j =>
      quadOneRegisters C p (quadLeftIndex p i j)) ++
    (List.range (quadFirstCount p)).flatMap (fun j => (List.range 2).flatMap fun i =>
      quadOneRegisters C p (quadRightIndex p j i)) ++
    (List.range (quadEasyCount p)).flatMap (quadTwoRegisters C p)

set_option maxHeartbeats 800000 in
theorem computable_rawQuadWordWires (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawQuadWordWires C) quadJobEncoding wireEncoding := by
  let pair := encProd quadJobEncoding encUnary
  have par := fst quadJobEncoding encUnary
  have idx := snd quadJobEncoding encUnary
  have parent := (fst pair encUnary).fst'
  have outside := (fst pair encUnary).snd'
  have inside := snd pair encUnary
  have easy := range.comp computable_quadEasyCount
  have first := range.comp computable_quadFirstCount
  have two : ComputableInPolyTime (fun _ : QuadJobInput => List.range 2) quadJobEncoding (encList encUnary) := const _
  have twoInner : ComputableInPolyTime (fun _ : QuadJobInput × ℕ => List.range 2) pair (encList encUnary) := const _
  have c0 := flatMapWithInput (f := quadOneRegisters C) (const (List.range 3))
    (computable_quadOneRegisters C valid par idx)
  have y1 := flatMapWithInput (f := fun p j => quadY1Registers C p.1 p.2.1.1 j) first
    (computable_quadY1Registers C valid par.fst' par.snd'.fst'.fst' idx)
  have leftIndex := unary_add' (const 3) (unary_add' (unary_mul' outside (computable_quadEasyCount.comp parent)) inside)
  have left := flatMapWithInput (f := fun p i => (List.range (quadEasyCount p)).flatMap fun j =>
    quadOneRegisters C p (quadLeftIndex p i j)) two
    (flatMapWithInput (f := fun p j => quadOneRegisters C p.1 (quadLeftIndex p.1 p.2 j)) (easy.comp par)
      (computable_quadOneRegisters C valid parent leftIndex))
  have rightIndex := unary_add' (const 3)
    (unary_add' (unary_mul' (const 2) (computable_quadEasyCount.comp parent))
      (unary_add' (unary_mul' (const 2) outside) inside))
  have right := flatMapWithInput (f := fun p j => (List.range 2).flatMap fun i =>
    quadOneRegisters C p (quadRightIndex p j i)) first
    (flatMapWithInput (f := fun p i => quadOneRegisters C p.1 (quadRightIndex p.1 p.2 i)) twoInner
      (computable_quadOneRegisters C valid parent rightIndex))
  have y2 := flatMapWithInput (f := quadTwoRegisters C) easy (computable_quadTwoRegisters C valid par idx)
  exact listAppend' (listAppend' (listAppend' (listAppend' c0 y1) left) right) y2

/-- Read addresses by original second-list coordinate, rather than by rank in the omissions. -/
def rawQuadBaseOneAddress (C : Configuration) (p : QuadJobInput) (i j bit : ℕ) : ℕ :=
  quadAfterY1 C p + quadBaseOneIndex p i (p.2.2.2.idxOf j) * quadElement C p.1 .one + bit

def rawQuadBaseTwoAddress (C : Configuration) (p : QuadJobInput) (j bit : ℕ) : ℕ :=
  quadAfterOne C p + (quadEasyCount p + p.2.2.2.idxOf j) * quadElement C p.1 .two + bit

theorem computable_rawQuadBaseOneAddress {α : Type} {enc : α ↪ List Bool} {p : α → QuadJobInput}
    {i j bit : α → ℕ} (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc quadJobEncoding)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hb : ComputableInPolyTime bit enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadBaseOneAddress C (p a) (i a) (j a) (bit a)) enc encNat := by
  have easy := computable_quadEasyCount.comp hp
  have first := computable_quadFirstCount.comp hp
  have omitted := computable_quadOmittedCount.comp hp
  have rank := idxOfWithInput hp.snd'.snd'.snd' hj
  have index := unary_add' (const 3) (unary_add' (unary_mul' (const 2) easy)
    (unary_add' (unary_mul' first (const 2)) (unary_add' (unary_mul' hi omitted) rank)))
  have one := (computable_quadElement C valid .one).comp hp.fst'
  exact binary_add' (binary_add' ((computable_quadAfterY1 C valid).comp hp)
    (unary_to_binary.comp (unary_mul' index one))) (unary_to_binary.comp hb)

theorem computable_rawQuadBaseTwoAddress {α : Type} {enc : α ↪ List Bool} {p : α → QuadJobInput}
    {j bit : α → ℕ} (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc quadJobEncoding)
    (hj : ComputableInPolyTime j enc encUnary) (hb : ComputableInPolyTime bit enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadBaseTwoAddress C (p a) (j a) (bit a)) enc encNat := by
  have rank := idxOfWithInput hp.snd'.snd'.snd' hj
  have index := unary_add' (computable_quadEasyCount.comp hp) rank
  have two := (computable_quadElement C valid .two).comp hp.fst'
  exact binary_add' (binary_add' ((computable_quadAfterOne C valid).comp hp)
    (unary_to_binary.comp (unary_mul' index two))) (unary_to_binary.comp hb)

namespace Quadratic.Input

open Network

variable (C : Configuration) (p : QuadKeyInput) {n : ℕ}
  (Q : Input C.pairing (quadKeyIndex C p) p.2.1 p.2.2 n)

theorem rawQuadRegisterCount_eq : rawQuadRegisterCount C (Q.rawJobInput p) = Q.width := by
  simp only [rawQuadRegisterCount, quadAfterOne, quadAfterY1, rawJobInput, rawRegisters, quadOneCount,
    quadFirstCount, quadEasyCount, quadOmittedCount, List.length_map, batchWidth_eq, quadElement]

private theorem omittedRank (j : Fin Q.omitted.length) :
    (Q.rawJobInput p).2.2.2.idxOf (Q.omitted.get j).val = j.val := by
  have nd : ((Q.rawJobInput p).2.2.2).Nodup := by
    change (Q.omitted.map Fin.val).Nodup
    exact ((List.nodup_finRange p.2.2).filter _).map Fin.val_injective
  simpa only [rawJobInput, List.getElem_map, List.get_eq_getElem] using
    nd.idxOf_getElem j.val (by simpa only [rawJobInput, List.length_map] using j.isLt)

theorem rawQuadBaseOneAddress_eq (i : Fin 2) (j : Fin Q.omitted.length) (bit : Fin (quadElement C p .one)) :
    rawQuadBaseOneAddress C (Q.rawJobInput p) i.val (Q.omitted.get j).val bit.val = (Q.baseOneOut i j bit).val := by
  rw [rawQuadBaseOneAddress, omittedRank C p Q j]
  simp only [quadAfterY1, quadBaseOneIndex, rawJobInput, rawRegisters, quadFirstCount, quadEasyCount, quadOmittedCount,
    List.length_map, val_batchInputWire, val_batchOutputWire, Fin.val_natAdd,
    finProdFinEquiv_apply_val, batchWidth_eq, quadElement]
  ring

theorem rawQuadBaseTwoAddress_eq (j : Fin Q.omitted.length) (bit : Fin (quadElement C p .two)) :
    rawQuadBaseTwoAddress C (Q.rawJobInput p) (Q.omitted.get j).val bit.val = (Q.baseTwoOut j bit).val := by
  rw [rawQuadBaseTwoAddress, omittedRank C p Q j]
  simp only [quadAfterOne, quadAfterY1, rawJobInput, rawRegisters, quadOneCount,
    quadFirstCount, quadEasyCount, quadOmittedCount, List.length_map, val_batchOutputWire,
    Fin.val_natAdd, batchWidth_eq, quadElement]

private theorem range_eq_finRange_val (k : ℕ) : List.range k = (List.finRange k).map Fin.val := by
  apply List.ext_getElem (by simp)
  simp

theorem rawQuadWordWires_eq : rawQuadWordWires C (Q.rawJobInput p) = Q.wordWires.map Fin.val := by
  have left (i : Fin 2) (j : Fin Q.easy.length) :
      i.val * Q.easy.length + j.val = j.val + Q.easy.length * i.val := by ac_rfl
  have right (j : Fin p.2.1) (i : Fin 2) :
      2 * j.val + i.val = i.val + 2 * j.val := Nat.add_comm ..
  unfold rawQuadWordWires wordWires
  simp only [quadLeftIndex, quadRightIndex, rawJobInput, rawRegisters, quadFirstCount, quadEasyCount,
    quadOmittedCount, List.length_map, oneJobsCount,
    range_eq_finRange_val, List.flatMap_map, List.map_append, List.map_flatMap, List.map_ofFn,
    Function.comp_def, quadOneRegisters, quadTwoRegisters, quadY1Registers, quadAfterOne, quadAfterY1,
    quadOneCount, quadElement, registerRun_eq_ofFn, val_batchInputWire, val_batchOutputWire, batchWidth_eq,
    Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val, left, right]

end Quadratic.Input

end Obfuscation.FE1.PublicWorkNetwork

end
