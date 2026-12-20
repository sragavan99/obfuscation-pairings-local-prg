module

public import Obfuscation.Lib.FE1.PublicWorkQuadJobInputs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
Checks the uniform list of raw quadratic jobs with y₁ preceding its use by
right cross terms and with omitted base words retained for the selector.
Outside Lean: cslib-frontier's `range`, `mapWithInput`, `flatMapWithInput`,
`listAppend'`, and polynomial-time product and composition rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

def rawQuadY1Job (C : Configuration) (p : QuadJobInput) (j : ℕ) : RawStep :=
  (quadRowInput p.2.1 1 ++ quadFirstRegisters p.2.1 j, (quadY1 C p.1 j).code)

def rawQuadC0Job (C : Configuration) (p : QuadJobInput) (j : ℕ) : RawStep :=
  (quadRowInput p.2.1 0, (quadC0 C p.1 j).code)

def rawQuadLeftJob (C : Configuration) (p : QuadJobInput) (M : ScalarFamily) (i j : ℕ) : RawStep :=
  (quadRowInput p.2.1 0 ++ (quadRowRegisters p.2.1 1 i ++ quadSecondRegisters p.2.1 j),
    (quadY0Left C p.1 M i j).code)

def rawQuadRightJob (C : Configuration) (p : QuadJobInput) (j i : ℕ) : RawStep :=
  (quadRowInput p.2.1 0 ++ (quadRowRegisters p.2.1 2 i ++ quadY1Registers C p.1 p.2.1.1 j),
    (quadY0Right C p.1 j i).code)

def rawQuadBaseOneJob (C : Configuration) (p : QuadJobInput) (i j : ℕ) : RawStep :=
  (quadRowInput p.2.1 0, (quadLeftBase C p.1 i j).code)

def rawQuadY2Job (C : Configuration) (p : QuadJobInput) (j : ℕ) : RawStep :=
  (quadRowInput p.2.1 2 ++ quadSecondRegisters p.2.1 j, (quadY2 C p.1 j).code)

def rawQuadBaseTwoJob (C : Configuration) (p : QuadJobInput) (j : ℕ) : RawStep :=
  (quadRowInput p.2.1 2, (quadSecondBase C p.1 j).code)

section Local

variable {α : Type} {enc : α ↪ List Bool} {p : α → QuadJobInput} {i j : α → ℕ}
  (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc quadJobEncoding)

include valid hp

private theorem computable_rawQuadY1Job (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadY1Job C (p a) (j a)) enc rawStepEncoding :=
  (listAppend' (computable_quadRowInput hp.snd'.fst' (const 1)) (computable_quadFirstRegisters hp.snd'.fst' hj)).prod
    (computable_quadY1 C valid hp.fst' hj)

private theorem computable_rawQuadC0Job (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadC0Job C (p a) (j a)) enc rawStepEncoding :=
  (computable_quadRowInput hp.snd'.fst' (const 0)).prod (computable_quadC0 C valid hp.fst' hj)

private theorem computable_rawQuadLeftJob (M : ScalarFamily)
    (hM : ComputableInPolyTime (fun a => (M a).code) ScalarArithmetic.parameterEncoding Boolean.encCode)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadLeftJob C (p a) M (i a) (j a)) enc rawStepEncoding :=
  (listAppend' (computable_quadRowInput hp.snd'.fst' (const 0))
    (listAppend' (computable_quadRowRegisters hp.snd'.fst' (const 1) hi) (computable_quadSecondRegisters hp.snd'.fst' hj))).prod
    (computable_quadY0Left C valid hp.fst' M hM hi hj)

private theorem computable_rawQuadRightJob (hj : ComputableInPolyTime j enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadRightJob C (p a) (j a) (i a)) enc rawStepEncoding :=
  (listAppend' (computable_quadRowInput hp.snd'.fst' (const 0))
    (listAppend' (computable_quadRowRegisters hp.snd'.fst' (const 2) hi)
      (computable_quadY1Registers C valid hp.fst' hp.snd'.fst'.fst' hj))).prod
    (computable_quadY0Right C valid hp.fst' hj hi)

private theorem computable_rawQuadBaseOneJob (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadBaseOneJob C (p a) (i a) (j a)) enc rawStepEncoding :=
  (computable_quadRowInput hp.snd'.fst' (const 0)).prod (computable_quadLeftBase C valid hp.fst' hi hj)

private theorem computable_rawQuadY2Job (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadY2Job C (p a) (j a)) enc rawStepEncoding :=
  (listAppend' (computable_quadRowInput hp.snd'.fst' (const 2)) (computable_quadSecondRegisters hp.snd'.fst' hj)).prod
    (computable_quadY2 C valid hp.fst' hj)

private theorem computable_rawQuadBaseTwoJob (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawQuadBaseTwoJob C (p a) (j a)) enc rawStepEncoding :=
  (computable_quadRowInput hp.snd'.fst' (const 2)).prod (computable_quadSecondBase C valid hp.fst' hj)

end Local

/-- First-list ciphertext words are retained for use by the right cross terms. -/
def rawQuadY1Jobs (C : Configuration) (p : QuadJobInput) : List RawStep :=
  (List.range p.1.2.1).map (rawQuadY1Job C p)

/-- Second batch, consisting of the remaining first-side group words. -/
def rawQuadOneJobs (C : Configuration) (p : QuadJobInput) (M : ScalarFamily) : List RawStep :=
  (List.range 3).map (rawQuadC0Job C p) ++
    (List.range 2).flatMap (fun i => p.2.2.1.map (rawQuadLeftJob C p M i)) ++
    (List.range p.1.2.1).flatMap (fun j => (List.range 2).map (rawQuadRightJob C p j)) ++
    (List.range 2).flatMap (fun i => p.2.2.2.map (rawQuadBaseOneJob C p i))

/-- Third batch, consisting of the second-side group words. -/
def rawQuadTwoJobs (C : Configuration) (p : QuadJobInput) : List RawStep :=
  p.2.2.1.map (rawQuadY2Job C p) ++ p.2.2.2.map (rawQuadBaseTwoJob C p)

def rawQuadJobs (C : Configuration) (p : QuadJobInput) (M : ScalarFamily) : List RawStep :=
  rawQuadY1Jobs C p ++ rawQuadOneJobs C p M ++ rawQuadTwoJobs C p

theorem computable_rawQuadY1Jobs (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawQuadY1Jobs C) quadJobEncoding (encList rawStepEncoding) := by
  have count := range.comp (id' (encIn := quadJobEncoding)).fst'.snd'.fst'
  exact mapWithInput count (computable_rawQuadY1Job C valid (fst quadJobEncoding encUnary) (snd quadJobEncoding encUnary))

set_option maxHeartbeats 800000 in
theorem computable_rawQuadOneJobs (C : Configuration) (valid : C.Valid) (M : ScalarFamily)
    (hM : ComputableInPolyTime (fun a => (M a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (fun p => rawQuadOneJobs C p M) quadJobEncoding (encList rawStepEncoding) := by
  let indexInput := encProd quadJobEncoding encUnary
  have par := fst quadJobEncoding encUnary
  have idx := snd quadJobEncoding encUnary
  have parent := (fst indexInput encUnary).fst'
  have outside := (fst indexInput encUnary).snd'
  have inside := snd indexInput encUnary
  have two : ComputableInPolyTime (fun _ : QuadJobInput => List.range 2) quadJobEncoding (encList encUnary) := const _
  have twoInner : ComputableInPolyTime (fun _ : QuadJobInput × ℕ => List.range 2)
      indexInput (encList encUnary) := const _
  have c0 := mapWithInput (const (List.range 3)) (computable_rawQuadC0Job C valid par idx)
  have left := flatMapWithInput (f := fun p i => p.2.2.1.map (rawQuadLeftJob C p M i)) two
    (mapWithInput (f := fun p j => rawQuadLeftJob C p.1 M p.2 j) par.snd'.snd'.fst'
      (computable_rawQuadLeftJob C valid parent M hM outside inside))
  have first := range.comp (id' (encIn := quadJobEncoding)).fst'.snd'.fst'
  have right := flatMapWithInput (f := fun p j => (List.range 2).map (rawQuadRightJob C p j)) first
    (mapWithInput (f := fun p i => rawQuadRightJob C p.1 p.2 i) twoInner
      (computable_rawQuadRightJob C valid parent outside inside))
  have omitted := flatMapWithInput (f := fun p i => p.2.2.2.map (rawQuadBaseOneJob C p i)) two
    (mapWithInput (f := fun p j => rawQuadBaseOneJob C p.1 p.2 j) par.snd'.snd'.snd'
      (computable_rawQuadBaseOneJob C valid parent outside inside))
  exact listAppend' (listAppend' (listAppend' c0 left) right) omitted

theorem computable_rawQuadTwoJobs (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (rawQuadTwoJobs C) quadJobEncoding (encList rawStepEncoding) := by
  have par := fst quadJobEncoding encUnary
  have idx := snd quadJobEncoding encUnary
  have p := id' (encIn := quadJobEncoding)
  exact listAppend' (mapWithInput p.snd'.snd'.fst' (computable_rawQuadY2Job C valid par idx))
    (mapWithInput p.snd'.snd'.snd' (computable_rawQuadBaseTwoJob C valid par idx))

theorem computable_rawQuadJobs (C : Configuration) (valid : C.Valid) (M : ScalarFamily)
    (hM : ComputableInPolyTime (fun a => (M a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (fun p => rawQuadJobs C p M) quadJobEncoding (encList rawStepEncoding) :=
  listAppend' (listAppend' (computable_rawQuadY1Jobs C valid) (computable_rawQuadOneJobs C valid M hM))
    (computable_rawQuadTwoJobs C valid)

end Obfuscation.FE1.PublicWorkNetwork

end
