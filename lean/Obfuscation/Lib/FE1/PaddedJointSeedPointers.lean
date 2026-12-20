module

public import Obfuscation.Lib.FE1.PaddedJointRoundTables

/-!
Checks the polynomial-time enumeration of the frozen raw seed pointers in
share, type, column, address, and bit order.
Outside Lean: cslib-frontier's `range`, `flatMapWithInput`, `cons'`,
and `unary_to_binary`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

theorem jointSeedPointer_polyTime {α : Type} {enc : α ↪ List Bool}
    {u a j i : α → ℕ} {b : α → Bool}
    (hu : ComputableInPolyTime u enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun p => (BitPointer.seed (u p) (a p) (j p) (i p) (b p)).raw)
      enc rawPointerEncoding :=
  (cons' (const 0) (cons' (unary_to_binary.comp hu) (cons' (unary_to_binary.comp ha)
    (cons' (unary_to_binary.comp hj) (cons' (unary_to_binary.comp hi) (const [])))))).prod hb

theorem jointRangeFlatMap_polyTime {α β : Type} {inEnc : α ↪ List Bool} {outEnc : β ↪ List Bool}
    {n : α → ℕ} {f : α × ℕ → List β}
    (hn : ComputableInPolyTime n inEnc encUnary)
    (hf : ComputableInPolyTime f (encProd inEnc encUnary) (encList outEnc)) :
    ComputableInPolyTime (fun p => (List.range (n p)).flatMap fun i => f (p, i)) inEnc (encList outEnc) :=
  flatMapWithInput (f := fun p i => f (p, i)) (range.comp hn) hf

theorem jointRangeMap_polyTime {α β : Type} {inEnc : α ↪ List Bool} {outEnc : β ↪ List Bool}
    {n : α → ℕ} {f : α × ℕ → β}
    (hn : ComputableInPolyTime n inEnc encUnary)
    (hf : ComputableInPolyTime f (encProd inEnc encUnary) outEnc) :
    ComputableInPolyTime (fun p => (List.range (n p)).map fun i => f (p, i)) inEnc (encList outEnc) :=
  mapWithInput (f := fun p i => f (p, i)) (range.comp hn) hf

theorem jointSeedPointers_polyTime (C : Configuration) :
    ComputableInPolyTime
      (fun p =>
        let I := instanceOfShape p
        (seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)).map BitPointer.raw)
      shapeEncoding (encList rawPointerEncoding) := by
  let E₁ := encProd shapeEncoding encUnary
  let E₂ := encProd E₁ encUnary
  let E₃ := encProd E₂ encUnary
  let E₄ := encProd E₃ encUnary
  let loc := id' (encIn := E₄)
  let pointer (bit : Bool) := jointSeedPointer_polyTime loc.fst'.fst'.fst'.snd'
    loc.fst'.fst'.snd' loc.fst'.snd' loc.snd' (const bit)
  have pair := cons' (pointer false) (cons' (pointer true) (const []))
  let shape := id' (encIn := E₃)
  have addresses := jointRangeFlatMap_polyTime ((computable_nativeLength C).comp shape.fst'.fst'.fst') pair
  let shape := id' (encIn := E₂)
  have columns := jointRangeFlatMap_polyTime ((computable_matrixSide C).comp shape.fst'.fst') addresses
  let shape := id' (encIn := E₁)
  have types := jointRangeFlatMap_polyTime ((computable_matrixTypes C).comp shape.fst') columns
  refine (jointRangeFlatMap_polyTime (computable_shares C) types).of_enc_eq ?_
  intro p
  simp only [seedPointers, List.map_flatMap, Function.comp_apply, BitPointer.raw, List.map_cons, List.map_nil]

end Obfuscation.FE1

end
