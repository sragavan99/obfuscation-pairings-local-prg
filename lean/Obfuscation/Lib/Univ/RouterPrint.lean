module

public import Obfuscation.Lib.Univ.AssemblyTime
public import Obfuscation.Lib.Univ.AssemblySchedule
public import Obfuscation.Lib.Univ.ShapeTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount benesSwitchCount_succ)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Order, number of port pairs, switch offset, bypass offset, and bypass flag. -/
abbrev RouterPosition := ℕ × ℕ × ℕ × ℕ × Bool

abbrev encRouterPosition : RouterPosition ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encBool)))

def RouterPosition.spec (order sw bp : ℕ) (allow : Bool) : RouterPosition :=
  (order, 2 ^ (order - 1), sw, bp, allow)

abbrev RouterPosition.order (p : RouterPosition) : ℕ := p.1
abbrev RouterPosition.pairs (p : RouterPosition) : ℕ := p.2.1
abbrev RouterPosition.switches (p : RouterPosition) : ℕ := p.2.2.1
abbrev RouterPosition.bypasses (p : RouterPosition) : ℕ := p.2.2.2.1
abbrev RouterPosition.allowBypass (p : RouterPosition) : Bool := p.2.2.2.2

/-- Reversal in a unary port interval. The interval bounds intermediate values on all inputs. -/
def reversePortWithin (pairs width port : ℕ) : ℕ :=
  reversePort (min width (Nat.log 2 pairs)) port

theorem reversePortWithin_eq (width port : ℕ) :
    reversePortWithin (2 ^ width) width port = reversePort width port := by
  simp [reversePortWithin, Nat.log_pow (by decide : 1 < 2)]

theorem reversePortWithin_polyTime {α : Type} {enc : α ↪ List Bool} {pairs width port : α → ℕ}
    (hPairs : ComputableInPolyTime pairs enc encUnary)
    (hWidth : ComputableInPolyTime width enc encUnary)
    (hPort : ComputableInPolyTime port enc encUnary) :
    ComputableInPolyTime (fun a => reversePortWithin (pairs a) (width a) (port a)) enc encUnary := by
  have hLog := unary_log_two.comp hPairs
  have hMin : ComputableInPolyTime (fun a => min (width a) (Nat.log 2 (pairs a))) enc encUnary := by
    have h := ite_decide (unary_le.comp (hWidth.prod hLog)) hWidth hLog
    simpa only [Function.comp_def, Nat.min_def] using h
  apply reversePort_polyTime hMin hPort (unary_add' hPairs (const 1))
  intro a
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_right (width a) (Nat.log 2 (pairs a)))
  by_cases hz : pairs a = 0
  · simp [hz]
  · exact h.trans ((Nat.pow_log_le_self 2 hz).trans (Nat.le_succ _))

/-- Control counts for one child. The parent has order at least two when it has children. -/
def RouterPosition.childSwitchCount (p : RouterPosition) : ℕ :=
  (2 * (p.order - 1) - 1) * (p.pairs / 2)

def RouterPosition.childBypassWidth (p : RouterPosition) : ℕ :=
  (p.order - 1) * (p.pairs / 2)

private theorem childSwitchCount_spec (order sw bp : ℕ) (allow : Bool) :
    (RouterPosition.spec (order + 2) sw bp allow).childSwitchCount = benesSwitchCount (order + 1) := by
  rw [RouterPosition.childSwitchCount, benesSwitchCount_succ]
  simp only [RouterPosition.spec, RouterPosition.order, RouterPosition.pairs]
  rw [show order + 2 - 1 = order + 1 by omega, pow_succ]
  congr 1
  omega

private theorem childBypassWidth_spec (order sw bp : ℕ) (allow : Bool) :
    (RouterPosition.spec (order + 2) sw bp allow).childBypassWidth = bypassWidth (order + 1) := by
  rw [RouterPosition.childBypassWidth, bypassWidth_eq]
  simp only [RouterPosition.spec, RouterPosition.order, RouterPosition.pairs]
  rw [show order + 2 - 1 = order + 1 by omega, pow_succ]
  congr 1
  omega

/-- One child position in the depth-first enumeration. -/
def RouterPosition.child (p : RouterPosition) (arm : ℕ) : RouterPosition :=
  (p.order - 1, p.pairs / 2, p.switches + p.pairs + arm * p.childSwitchCount,
    p.bypasses + p.pairs + arm * p.childBypassWidth, true)

private theorem child_spec (order sw bp : ℕ) (allow : Bool) (arm : ℕ) :
    (RouterPosition.spec (order + 2) sw bp allow).child arm =
      RouterPosition.spec (order + 1)
        (sw + 2 ^ (order + 1) + arm * benesSwitchCount (order + 1))
        (bp + 2 ^ (order + 1) + arm * bypassWidth (order + 1)) true := by
  rw [RouterPosition.child, childSwitchCount_spec, childBypassWidth_spec]
  simp only [RouterPosition.spec, RouterPosition.order, RouterPosition.pairs,
    RouterPosition.switches, RouterPosition.bypasses]
  rw [show order + 2 - 1 = order + 1 by omega, show order + 1 - 1 = order by omega]
  have h : 2 ^ (order + 1) / 2 = 2 ^ order := by rw [pow_succ]; omega
  rw [h]

/-- Output switches follow the two middle switch arrays. -/
def RouterPosition.outSwitch (p : RouterPosition) : ℕ :=
  p.switches + (p.pairs + 2 * p.childSwitchCount)

private theorem outSwitch_spec (order sw bp : ℕ) (allow : Bool) :
    (RouterPosition.spec (order + 2) sw bp allow).outSwitch = sw + outSwitchOffset (order + 1) := by
  rw [RouterPosition.outSwitch, childSwitchCount_spec]
  simp [RouterPosition.spec, outSwitchOffset]

def blockNumber (control arm : ℕ) : ℕ := 2 * (2 * control + arm) + 2

theorem blockNumber_eq (c arm : ℕ) : (blockOutput c arm).number = blockNumber c arm := rfl

/-- The numbered operand produced by a router port. -/
def RouterPosition.output (p : RouterPosition) (port : ℕ) : ℕ :=
  if p.allowBypass && port % 2 == 1 then blockNumber (p.bypasses + port / 2) 0
  else if p.order ≤ 1 then 0
  else blockNumber (p.outSwitch + reversePortWithin p.pairs (p.order - 1) (port / 2)) (port % 2)

theorem RouterPosition.output_spec (order sw bp : ℕ) (allow : Bool) (port : ℕ) :
    (RouterPosition.spec order sw bp allow).output port =
      (routedInput order sw bp allow port).number := by
  have hBit : (port % 2 == 1) = port.testBit 0 := by
    rw [Nat.testBit_zero]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [RouterPosition.output, hBit]
  unfold routedInput
  cases order with
  | zero =>
    simp only [RouterPosition.spec, RouterPosition.allowBypass, RouterPosition.bypasses,
      RouterPosition.order, Nat.zero_le, ite_true]
    split <;> rfl
  | succ order =>
    cases order with
    | zero =>
      simp only [RouterPosition.spec, RouterPosition.allowBypass, RouterPosition.bypasses,
        RouterPosition.order, Nat.le_refl, ite_true]
      split <;> rfl
    | succ k =>
      rw [outSwitch_spec]
      simp only [RouterPosition.spec, RouterPosition.allowBypass, RouterPosition.bypasses,
        RouterPosition.order, RouterPosition.pairs, show k + 1 + 1 - 1 = k + 1 by omega,
        reversePortWithin_eq, show ¬ k + 1 + 1 ≤ 1 by omega, ite_false]
      split <;> rfl

theorem position_output_polyTime :
    ComputableInPolyTime (fun p : RouterPosition × ℕ => p.1.output p.2)
      (encProd encRouterPosition encUnary) encUnary := by
  let hp := fst encRouterPosition encUnary
  let hw := snd encRouterPosition encUnary
  let horder := hp.fst'
  let hpairs := hp.snd'.fst'
  let hsw := hp.snd'.snd'.fst'
  let hbp := hp.snd'.snd'.snd'.fst'
  let hallow := hp.snd'.snd'.snd'.snd'
  let half := unary_div' hw (const 2)
  let bit := unary_mod' hw (const 2)
  let hlocal := unary_add' hbp half
  let hchild := unary_sub' horder (const 1)
  let hC := unary_mul' (unary_sub' (unary_mul' (const 2) hchild) (const 1))
    (unary_div' hpairs (const 2))
  let hOut := unary_add' hsw (unary_add' hpairs (unary_mul' (const 2) hC))
  let hIndex := reversePortWithin_polyTime hpairs hchild half
  let hNumber {f g : RouterPosition × ℕ → ℕ}
      (hf : ComputableInPolyTime f (encProd encRouterPosition encUnary) encUnary)
      (hg : ComputableInPolyTime g (encProd encRouterPosition encUnary) encUnary) :=
    unary_add' (unary_mul' (const 2) (unary_add' (unary_mul' (const 2) hf) hg)) (const 2)
  have h := ite' (bool_and' hallow (unary_beq bit (const 1))) (hNumber hlocal (const 0))
    (ite_decide (unary_le.comp (horder.prod (const 1))) (const 0)
      (hNumber (unary_add' hOut hIndex) bit))
  exact h.of_enc_eq fun p => by
    simp only [RouterPosition.output, RouterPosition.childSwitchCount, RouterPosition.outSwitch,
      blockNumber]

private theorem position_child_polyTime :
    ComputableInPolyTime (fun p : RouterPosition × ℕ => p.1.child p.2)
      (encProd encRouterPosition encUnary) encRouterPosition := by
  let hp := fst encRouterPosition encUnary
  let hArm := snd encRouterPosition encUnary
  let hOrder := unary_sub' hp.fst' (const 1)
  let hPairs := hp.snd'.fst'
  let hHalf := unary_div' hPairs (const 2)
  let hSwitchCount := unary_mul' (unary_sub' (unary_mul' (const 2) hOrder) (const 1)) hHalf
  let hBypassWidth := unary_mul' hOrder hHalf
  exact hOrder.prod (hHalf.prod
    ((unary_add' (unary_add' hp.snd'.snd'.fst' hPairs) (unary_mul' hArm hSwitchCount)).prod
      ((unary_add' (unary_add' hp.snd'.snd'.snd'.fst' hPairs)
        (unary_mul' hArm hBypassWidth)).prod (const true))))

/-- Root sources are numbered sites. Child sources are numbered outputs of the parent's switches. -/
abbrev RouterSource := (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ)

abbrev encRouterSource : RouterSource ↪ List Bool :=
  encSum (encProd encUnary encUnary) encBlockData

def siteNumber (n tableStart site : ℕ) : ℕ :=
  if site < n then 2 * site + 1 else blockNumber (tableStart + 4 * site) 0

def RouterSource.read (src : RouterSource) (port : ℕ) : ℕ :=
  src.elim (fun p => siteNumber p.1 p.2 (port / 2))
    (fun p => blockNumber (p.2.2.1 + reversePortWithin p.2.1 p.1 port) p.2.2.2)

private theorem blockNumber_polyTime {α : Type} {enc : α ↪ List Bool} {c arm : α → ℕ}
    (hc : ComputableInPolyTime c enc encUnary) (ha : ComputableInPolyTime arm enc encUnary) :
    ComputableInPolyTime (fun a => blockNumber (c a) (arm a)) enc encUnary :=
  unary_add' (unary_mul' (const 2) (unary_add' (unary_mul' (const 2) hc) ha)) (const 2)

theorem siteNumber_polyTime {α : Type} {enc : α ↪ List Bool} {n tableStart site : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime tableStart enc encUnary)
    (hs : ComputableInPolyTime site enc encUnary) :
    ComputableInPolyTime (fun a => siteNumber (n a) (tableStart a) (site a)) enc encUnary :=
  ite_decide (unary_lt' hs hn) (unary_add' (unary_mul' (const 2) hs) (const 1))
    (blockNumber_polyTime (unary_add' ht (unary_mul' (const 4) hs)) (const 0))

private theorem source_read_polyTime :
    ComputableInPolyTime (fun p : RouterSource × ℕ => p.1.read p.2)
      (encProd encRouterSource encUnary) encUnary := by
  let er := encProd encUnary encUnary
  let el := encProd encUnary er
  let hb := snd encUnary encBlockData
  have hRoot : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => siteNumber p.2.1 p.2.2 (p.1 / 2)) el encUnary :=
    siteNumber_polyTime (snd _ _).fst' (snd _ _).snd' (unary_div' (fst _ _) (const 2))
  have hBranch : ComputableInPolyTime (fun p : ℕ × BlockData =>
      blockNumber (p.2.2.2.1 + reversePortWithin p.2.2.1 p.2.1 p.1) p.2.2.2.2)
      (encProd encUnary encBlockData) encUnary :=
    blockNumber_polyTime (unary_add' hb.snd'.snd'.fst'
      (reversePortWithin_polyTime hb.snd'.fst' hb.fst' (fst _ _))) hb.snd'.snd'.snd'
  exact (sumElimSnd (left := fun port fields => siteNumber fields.1 fields.2 (port / 2))
    (right := fun port fields =>
      blockNumber (fields.2.2.1 + reversePortWithin fields.2.1 fields.1 port) fields.2.2.2)
    hRoot hBranch).comp
    ((snd encRouterSource encUnary).prod (fst encRouterSource encUnary))

abbrev RouterNode := RouterPosition × RouterSource

abbrev encRouterNode : RouterNode ↪ List Bool := encProd encRouterPosition encRouterSource

def RouterNode.child (node : RouterNode) (arm : ℕ) : RouterNode :=
  let p := node.1
  (p.child arm, .inr (p.order - 1, p.pairs, p.switches, arm))

private theorem node_child_polyTime (arm : ℕ) :
    ComputableInPolyTime (fun node : RouterNode => node.child arm) encRouterNode encRouterNode := by
  let hp := fst encRouterPosition encRouterSource
  let hFields := (unary_sub' hp.fst' (const 1)).prod
    (hp.snd'.fst'.prod (hp.snd'.snd'.fst'.prod (const (encOut := encUnary) arm)))
  exact (position_child_polyTime.comp (hp.prod (const arm))).prod
    ((sumInr _ encBlockData).comp hFields)

def RouterPosition.inAt (p : RouterPosition) (pair : ℕ) : ℕ :=
  p.switches + reversePortWithin p.pairs (p.order - 1) pair

def RouterPosition.outAt (p : RouterPosition) (pair : ℕ) : ℕ :=
  p.outSwitch + reversePortWithin p.pairs (p.order - 1) pair

private theorem inAt_polyTime : ComputableInPolyTime
    (fun p : RouterPosition × ℕ => p.1.inAt p.2) (encProd encRouterPosition encUnary) encUnary := by
  let hp := fst encRouterPosition encUnary
  exact unary_add' hp.snd'.snd'.fst'
    (reversePortWithin_polyTime hp.snd'.fst' (unary_sub' hp.fst' (const 1)) (snd _ _))

private theorem outAt_polyTime : ComputableInPolyTime
    (fun p : RouterPosition × ℕ => p.1.outAt p.2) (encProd encRouterPosition encUnary) encUnary := by
  let hp := fst encRouterPosition encUnary
  let hPairs := hp.snd'.fst'
  let hOrder := unary_sub' hp.fst' (const 1)
  let hCount := unary_mul' (unary_sub' (unary_mul' (const 2) hOrder) (const 1))
    (unary_div' hPairs (const 2))
  exact unary_add' (unary_add' hp.snd'.snd'.fst' (unary_add' hPairs (unary_mul' (const 2) hCount)))
    (reversePortWithin_polyTime hPairs hOrder (snd _ _))

def RouterNode.entry (node : RouterNode) (pair : ℕ) : BlockData :=
  let p := node.1
  (0, p.outAt pair, (p.child 0).output pair, (p.child 1).output pair)

def RouterNode.exit (node : RouterNode) (pair : ℕ) : BlockData :=
  (0, node.1.inAt pair, node.2.read (2 * pair), node.2.read (2 * pair + 1))

def RouterNode.bypass (node : RouterNode) (pair : ℕ) : BlockData :=
  (1, node.1.bypasses + pair, blockNumber (node.1.outAt pair) 1, node.2.read (2 * pair))

def RouterNode.baseBypass (node : RouterNode) : BlockData :=
  (1, node.1.bypasses, 0, node.2.read 0)

private theorem entry_polyTime : ComputableInPolyTime (fun p : RouterNode × ℕ => p.1.entry p.2)
    (encProd encRouterNode encUnary) encBlockData := by
  let hp := (fst encRouterNode encUnary).fst'
  let hi := snd encRouterNode encUnary
  let child (arm : ℕ) := position_child_polyTime.comp (hp.prod (const arm))
  exact (const 0).prod ((outAt_polyTime.comp (hp.prod hi)).prod
    ((position_output_polyTime.comp ((child 0).prod hi)).prod
      (position_output_polyTime.comp ((child 1).prod hi))))

private theorem exit_polyTime : ComputableInPolyTime (fun p : RouterNode × ℕ => p.1.exit p.2)
    (encProd encRouterNode encUnary) encBlockData := by
  let hn := fst encRouterNode encUnary
  let hi := snd encRouterNode encUnary
  let hEven := unary_mul' (const 2) hi
  exact (const 0).prod ((inAt_polyTime.comp (hn.fst'.prod hi)).prod
    ((source_read_polyTime.comp (hn.snd'.prod hEven)).prod
      (source_read_polyTime.comp (hn.snd'.prod (unary_add' hEven (const 1))))))

private theorem bypass_polyTime : ComputableInPolyTime (fun p : RouterNode × ℕ => p.1.bypass p.2)
    (encProd encRouterNode encUnary) encBlockData := by
  let hn := fst encRouterNode encUnary
  let hi := snd encRouterNode encUnary
  exact (const 1).prod ((unary_add' hn.fst'.snd'.snd'.snd'.fst' hi).prod
    ((blockNumber_polyTime (outAt_polyTime.comp (hn.fst'.prod hi)) (const 1)).prod
      (source_read_polyTime.comp (hn.snd'.prod (unary_mul' (const 2) hi)))))

private theorem baseBypass_polyTime : ComputableInPolyTime RouterNode.baseBypass
    encRouterNode encBlockData := by
  let hp := fst encRouterPosition encRouterSource
  exact (const 1).prod (hp.snd'.snd'.snd'.fst'.prod
    ((const 0).prod (source_read_polyTime.comp ((snd _ _).prod (const 0)))))

/-- This node's blocks in the frozen list order, before its child subtrees. -/
def RouterNode.localBlocks (node : RouterNode) : List BlockData :=
  let p := node.1
  if p.order = 0 then [] else
  if p.order = 1 then if p.allowBypass then [node.baseBypass] else []
  else
    let indices := List.range p.pairs
    indices.map node.entry ++ indices.map node.exit ++
      if p.allowBypass then indices.map node.bypass else []

private theorem localBlocks_polyTime : ComputableInPolyTime RouterNode.localBlocks
    encRouterNode (encList encBlockData) := by
  let hp := fst encRouterPosition encRouterSource
  let hAllow := hp.snd'.snd'.snd'.snd'
  let hIndices := range.comp hp.snd'.fst'
  let hEntries := mapWith entry_polyTime id' hIndices
  let hExits := mapWith exit_polyTime id' hIndices
  let hBypasses := mapWith bypass_polyTime id' hIndices
  have h := ite' (unary_beq hp.fst' (const 0)) (const [])
    (ite' (unary_beq hp.fst' (const 1))
      (ite' hAllow (cons' baseBypass_polyTime (const [])) (const []))
      (listAppend' (listAppend' hEntries hExits) (ite' hAllow hBypasses (const []))))
  exact h.of_enc_eq fun p => by simp [RouterNode.localBlocks, beq_iff_eq]

abbrev RouterItem := BlockData ⊕ RouterNode

abbrev encRouterItem : RouterItem ↪ List Bool := encSum encBlockData encRouterNode

def expandRouterItem : RouterItem → List RouterItem
  | .inl block => [.inl block]
  | .inr node =>
    node.localBlocks.map Sum.inl ++
      if node.1.order ≤ 1 then [] else [.inr (node.child 0), .inr (node.child 1)]

private theorem expandRouterItem_polyTime :
    ComputableInPolyTime expandRouterItem encRouterItem (encList encRouterItem) := by
  have hLeft : ComputableInPolyTime (fun block : BlockData => [Sum.inl block])
      encBlockData (encList encRouterItem) :=
    cons' (sumInl encBlockData encRouterNode) (const [])
  let hOrder := (fst encRouterPosition encRouterSource).fst'
  let hTag := sumInr encBlockData encRouterNode
  have hRight : ComputableInPolyTime (fun node : RouterNode => expandRouterItem (.inr node))
      encRouterNode (encList encRouterItem) :=
    listAppend' (mapWith ((sumInl encBlockData encRouterNode).comp (snd encBool encBlockData))
      (const false) localBlocks_polyTime)
      (ite_decide (unary_le.comp (hOrder.prod (const 1))) (const [])
        (cons' (hTag.comp (node_child_polyTime 0))
          (cons' (hTag.comp (node_child_polyTime 1)) (const []))))
  exact (sumElim hLeft hRight).of_enc_eq fun p => by cases p <;> rfl

def expandRouter : List RouterItem → List RouterItem := List.flatMap expandRouterItem

private theorem expandRouter_polyTime :
    ComputableInPolyTime expandRouter (encList encRouterItem) (encList encRouterItem) :=
  flatMapWith (expandRouterItem_polyTime.comp (snd encBool encRouterItem)) (const false) id'

private theorem expandRouter_iterate_append (fuel : ℕ) (a b : List RouterItem) :
    expandRouter^[fuel] (a ++ b) = expandRouter^[fuel] a ++ expandRouter^[fuel] b := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h : expandRouter (a ++ b) = expandRouter a ++ expandRouter b := List.flatMap_append
    rw [h, ih]

private theorem expandRouter_iterate_inl (fuel : ℕ) (bs : List BlockData) :
    expandRouter^[fuel] (bs.map Sum.inl) = bs.map Sum.inl := by
  have hOne : expandRouter (bs.map Sum.inl) = bs.map Sum.inl := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, show expandRouter (Sum.inl b :: bs.map Sum.inl) =
        Sum.inl b :: expandRouter (bs.map Sum.inl) from rfl, ih]
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply, hOne, ih]

private theorem expandRouter_spec (order sw bp : ℕ) (hOrder : 0 < order) (allow : Bool)
    (src : RouterSource) (source : ℕ → Signal) (hRead : ∀ port, src.read port = (source port).number) :
    expandRouter^[order] [Sum.inr (RouterPosition.spec order sw bp allow, src)] =
      (routerBlocks order sw bp allow source).map (Sum.inl ∘ Block.data) := by
  induction order generalizing sw bp allow src source with
  | zero => omega
  | succ order ih =>
    cases order with
    | zero =>
      cases allow <;> simp [expandRouter, expandRouterItem, RouterNode.localBlocks,
        RouterPosition.spec, RouterNode.baseBypass, hRead, routerBlocks, Block.data, Signal.number]
    | succ k =>
      let childOrder := k + 1
      let pairs := 2 ^ childOrder
      let c := benesSwitchCount childOrder
      let firstSw := sw + pairs
      let secondSw := firstSw + c
      let outSw := sw + outSwitchOffset childOrder
      let firstBp := bp + pairs
      let secondBp := firstBp + bypassWidth childOrder
      let childSource := fun arm pair => blockOutput (sw + reversePort childOrder pair) arm
      let node : RouterNode := (RouterPosition.spec (k + 2) sw bp allow, src)
      have hFirst : node.child 0 =
          (RouterPosition.spec childOrder firstSw firstBp true, Sum.inr (childOrder, pairs, sw, 0)) := by
        unfold RouterNode.child
        change (RouterPosition.child (RouterPosition.spec (k + 2) sw bp allow) 0, _) = _
        rw [child_spec]
        simp [node, RouterPosition.spec, RouterPosition.pairs, childOrder, firstSw, firstBp, pairs]
      have hSecond : node.child 1 =
          (RouterPosition.spec childOrder secondSw secondBp true, Sum.inr (childOrder, pairs, sw, 1)) := by
        unfold RouterNode.child
        change (RouterPosition.child (RouterPosition.spec (k + 2) sw bp allow) 1, _) = _
        rw [child_spec]
        simp [node, RouterPosition.spec, RouterPosition.pairs, childOrder, firstSw, secondSw, firstBp, secondBp, pairs, c]
      have hSrcChild (arm port : ℕ) :
          RouterSource.read (.inr (childOrder, pairs, sw, arm)) port = (childSource arm port).number := by
        simp [RouterSource.read, pairs, reversePortWithin_eq, childSource, blockNumber_eq]
      have hIn (pair : ℕ) : node.1.inAt pair = sw + reversePort childOrder pair := by
        change sw + reversePortWithin (2 ^ childOrder) childOrder pair = _
        rw [reversePortWithin_eq]
      have hOut (pair : ℕ) : node.1.outAt pair = outSw + reversePort childOrder pair := by
        change (RouterPosition.spec (k + 2) sw bp allow).outSwitch +
          reversePortWithin (2 ^ childOrder) childOrder pair = _
        rw [outSwitch_spec, reversePortWithin_eq]
      let entries := (List.range pairs).map fun pair =>
        Block.mk .switch (outSw + reversePort childOrder pair)
          (routedInput childOrder firstSw firstBp true pair)
          (routedInput childOrder secondSw secondBp true pair)
      let exits := (List.range pairs).map fun pair =>
        Block.mk .switch (sw + reversePort childOrder pair) (source (2 * pair)) (source (2 * pair + 1))
      let bypasses := if allow then (List.range pairs).map fun pair =>
        Block.mk .bypass (bp + pair) (blockOutput (outSw + reversePort childOrder pair) 1)
          (source (2 * pair))
        else []
      have hEntries : (List.range pairs).map node.entry = entries.map Block.data := by
        simp only [entries, List.map_map]
        apply List.map_congr_left
        intro pair _
        simp only [Function.comp_apply, Block.data, RouterNode.entry, hOut,
          ← show (node.child 0).1 = node.1.child 0 from rfl,
          ← show (node.child 1).1 = node.1.child 1 from rfl,
          hFirst, hSecond, RouterPosition.output_spec]
      have hExits : (List.range pairs).map node.exit = exits.map Block.data := by
        simp only [exits, List.map_map]
        apply List.map_congr_left
        intro pair _
        simp only [Function.comp_apply, Block.data, RouterNode.exit, hIn,
          show node.2 = src from rfl, hRead]
      have hBypasses : (if allow then (List.range pairs).map node.bypass else []) =
          bypasses.map Block.data := by
        cases allow with
        | false => rfl
        | true =>
          simp only [bypasses, ite_true, List.map_map]
          apply List.map_congr_left
          intro pair _
          simp only [Function.comp_apply, Block.data, RouterNode.bypass, hOut, blockNumber_eq,
            show node.1.bypasses = bp from rfl, show node.2 = src from rfl, hRead]
      have hLocal : node.localBlocks = (entries ++ exits ++ bypasses).map Block.data := by
        unfold RouterNode.localBlocks
        simp only [show node.1.order = k + 2 from rfl, show node.1.pairs = pairs from rfl,
          show node.1.allowBypass = allow from rfl, show k + 2 ≠ 0 by omega,
          show k + 2 ≠ 1 by omega, ite_false, hEntries, hExits, hBypasses, List.map_append]
      have hExpand : expandRouter [.inr node] =
          node.localBlocks.map Sum.inl ++ ([.inr (node.child 0)] ++ [.inr (node.child 1)]) := by
        simp [expandRouter, expandRouterItem, show node.1.order = k + 2 from rfl,
          show ¬ k + 2 ≤ 1 by omega]
      change expandRouter^[childOrder + 1] [.inr node] =
        (routerBlocks (k + 2) sw bp allow source).map (Sum.inl ∘ Block.data)
      rw [Function.iterate_succ_apply, hExpand, expandRouter_iterate_append,
        expandRouter_iterate_append, expandRouter_iterate_inl, hFirst, hSecond,
        ih _ _ (by omega) _ _ _ (hSrcChild 0), ih _ _ (by omega) _ _ _ (hSrcChild 1), hLocal]
      change _ =
        (entries ++ exits ++ bypasses ++
          routerBlocks childOrder firstSw firstBp true (childSource 0) ++
          routerBlocks childOrder secondSw secondBp true (childSource 1)).map (Sum.inl ∘ Block.data)
      simp only [List.map_append, List.map_map, List.append_assoc, childOrder]

/-- Bounds carry the ends of the two control intervals, so they pass to both child nodes. -/
private structure RouterPosition.Fits (cap : ℕ) (p : RouterPosition) : Prop where
  positive : 0 < p.order
  order_le : p.order ≤ cap
  pairs_eq : p.pairs = 2 ^ (p.order - 1)
  pairs_le : p.pairs ≤ cap
  switches_le : p.switches + benesSwitchCount p.order ≤ cap
  bypasses_le : p.bypasses + bypassWidth p.order ≤ cap

private theorem RouterPosition.Fits.spec_eq {cap : ℕ} {p : RouterPosition} (h : p.Fits cap) :
    p = RouterPosition.spec p.order p.switches p.bypasses p.allowBypass := by
  rcases p with ⟨order, pairs, sw, bp, allow⟩
  exact congrArg (fun v => (order, v, sw, bp, allow)) h.pairs_eq

private theorem RouterPosition.Fits.pairs_pos {cap : ℕ} {p : RouterPosition} (h : p.Fits cap) :
    0 < p.pairs := h.pairs_eq ▸ Nat.two_pow_pos (p.order - 1)

private theorem RouterPosition.Fits.child_fits {cap : ℕ} {p : RouterPosition}
    (h : p.Fits cap) (hk : 1 < p.order) {arm : ℕ} (ha : arm ≤ 1) : (p.child arm).Fits cap := by
  obtain ⟨k, hk'⟩ : ∃ k, p.order = k + 2 := ⟨p.order - 2, by omega⟩
  have hp := h.spec_eq
  rw [hk'] at hp
  rw [hp] at h ⊢
  rw [child_spec]
  have hPower : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hC := Nat.mul_le_mul_right (benesSwitchCount (k + 1)) ha
  have hB := Nat.mul_le_mul_right (bypassWidth (k + 1)) ha
  have hSw := h.switches_le
  change p.switches + benesSwitchCount (k + 2) ≤ cap at hSw
  rw [benesSwitchCount] at hSw
  have hBps := h.bypasses_le
  change p.bypasses + bypassWidth (k + 2) ≤ cap at hBps
  rw [bypassWidth] at hBps
  have hOrder : k + 2 ≤ cap := h.order_le
  have hPairs : 2 ^ (k + 1) ≤ cap := h.pairs_le
  refine ⟨by change 0 < k + 1; omega, by change k + 1 ≤ cap; omega, rfl,
    hPower.trans hPairs, ?_, ?_⟩
  · change p.switches + 2 ^ (k + 1) + arm * benesSwitchCount (k + 1) +
      benesSwitchCount (k + 1) ≤ cap
    omega
  · change p.bypasses + 2 ^ (k + 1) + arm * bypassWidth (k + 1) +
      bypassWidth (k + 1) ≤ cap
    omega

private theorem RouterPosition.Fits.inAt_le {cap pair : ℕ} {p : RouterPosition}
    (h : p.Fits cap) (hk : 1 < p.order) : p.inAt pair ≤ cap := by
  obtain ⟨k, hk'⟩ : ∃ k, p.order = k + 2 := ⟨p.order - 2, by omega⟩
  have hp := h.spec_eq
  rw [hk'] at hp
  rw [hp] at h ⊢
  change p.switches + reversePortWithin (2 ^ (k + 1)) (k + 1) pair ≤ cap
  rw [reversePortWithin_eq]
  have hIndex := reversePort_lt (k + 1) pair
  have hSw := h.switches_le
  change p.switches + benesSwitchCount (k + 2) ≤ cap at hSw
  rw [benesSwitchCount] at hSw
  omega

private theorem RouterPosition.Fits.outAt_le {cap pair : ℕ} {p : RouterPosition}
    (h : p.Fits cap) (hk : 1 < p.order) : p.outAt pair ≤ cap := by
  obtain ⟨k, hk'⟩ : ∃ k, p.order = k + 2 := ⟨p.order - 2, by omega⟩
  have hp := h.spec_eq
  rw [hk'] at hp
  rw [hp] at h ⊢
  change (RouterPosition.spec (k + 2) p.switches p.bypasses p.allowBypass).outSwitch +
    reversePortWithin (2 ^ (k + 1)) (k + 1) pair ≤ cap
  rw [reversePortWithin_eq, outSwitch_spec]
  unfold outSwitchOffset
  have hIndex := reversePort_lt (k + 1) pair
  have hSw := h.switches_le
  change p.switches + benesSwitchCount (k + 2) ≤ cap at hSw
  rw [benesSwitchCount] at hSw
  omega

private theorem RouterPosition.Fits.output_le {cap port : ℕ} {p : RouterPosition}
    (h : p.Fits cap) (hw : port < 2 * p.pairs) : p.output port ≤ 4 * cap + 4 := by
  have hSector : p.pairs ≤ bypassWidth p.order := by
    cases he : p.order with
    | zero => have := h.positive; omega
    | succ d =>
      rw [h.pairs_eq, he, bypassWidth]
      change 2 ^ d ≤ 2 ^ d + 2 * bypassWidth d
      omega
  have hBypass := h.bypasses_le
  have hBound : p.bypasses + port / 2 ≤ cap := by omega
  have hParity : port % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold RouterPosition.output
  split
  · unfold blockNumber
    omega
  · split
    · omega
    · rename_i hk
      have hOut : p.outAt (port / 2) ≤ cap := h.outAt_le (by omega)
      change blockNumber (p.outAt (port / 2)) (port % 2) ≤ _
      unfold blockNumber
      omega

private def RouterSource.Fits (cap : ℕ) : RouterSource → Prop
  | .inl p => p.1 ≤ cap ∧ p.2 ≤ cap
  | .inr p => p.1 ≤ cap ∧ 0 < p.2.1 ∧ p.2.1 ≤ cap ∧ p.2.2.1 ≤ cap ∧ p.2.2.2 ≤ 1

private theorem RouterSource.Fits.read_le {cap port : ℕ} {src : RouterSource}
    (h : src.Fits cap) (hw : port < 2 * cap) : src.read port ≤ 24 * cap + 4 := by
  rcases src with p | p
  · obtain ⟨hn, ht⟩ := h
    change siteNumber p.1 p.2 (port / 2) ≤ _
    unfold siteNumber
    split
    · omega
    · unfold blockNumber
      omega
  · obtain ⟨_, hpos, hp, hs, ha⟩ := h
    have hIndex : reversePortWithin p.2.1 p.1 port < p.2.1 + 1 := by
      unfold reversePortWithin
      apply (reversePort_lt _ _).trans_le
      exact ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_right _ _)).trans
        (Nat.pow_log_le_self 2 (by omega))).trans (Nat.le_succ _)
    change blockNumber (p.2.2.1 + reversePortWithin p.2.1 p.1 port) p.2.2.2 ≤ _
    unfold blockNumber
    omega

private def RouterItem.Fits (cap : ℕ) : RouterItem → Prop
  | .inl b => b.1 ≤ 1 ∧ b.2.1 ≤ cap ∧ b.2.2.1 ≤ 24 * cap + 4 ∧ b.2.2.2 ≤ 24 * cap + 4
  | .inr node => node.1.Fits cap ∧ node.2.Fits cap

private theorem RouterItem.Fits.enc_length {cap : ℕ} {item : RouterItem} (h : item.Fits cap) :
    (encRouterItem item).length ≤ 512 * (cap + 1) := by
  rcases item with b | ⟨p, src⟩
  · obtain ⟨hk, hc, h1, h2⟩ := h
    simp only [encRouterItem, encBlockData, length_encSum, Cslib.Encoding.length_encProd,
      encUnary_apply, List.length_replicate, Sum.elim_inl]
    omega
  · obtain ⟨hp, hs⟩ := h
    have hOrder : p.1 ≤ cap := hp.order_le
    have hPairs : p.2.1 ≤ cap := hp.pairs_le
    have hSw : p.2.2.1 ≤ cap := (Nat.le_add_right _ _).trans hp.switches_le
    have hBp : p.2.2.2.1 ≤ cap := (Nat.le_add_right _ _).trans hp.bypasses_le
    rcases src with root | child
    · obtain ⟨hn, ht⟩ := hs
      simp only [encRouterItem, encRouterNode, encRouterPosition, encRouterSource, length_encSum,
        Cslib.Encoding.length_encProd, encUnary_apply, encBool_apply, List.length_replicate,
        List.length_cons, List.length_nil, Sum.elim_inl, Sum.elim_inr]
      omega
    · obtain ⟨hk, _, hw, hc, ha⟩ := hs
      simp only [encRouterItem, encRouterNode, encRouterPosition, encRouterSource, encBlockData,
        length_encSum, Cslib.Encoding.length_encProd, encUnary_apply, encBool_apply,
        List.length_replicate, List.length_cons, List.length_nil, Sum.elim_inr]
      omega

private theorem RouterNode.localBlocks_fits {cap : ℕ} {node : RouterNode}
    (hp : node.1.Fits cap) (hs : node.2.Fits cap) :
    ∀ b ∈ node.localBlocks, RouterItem.Fits cap (.inl b) := by
  intro b hb
  have hPos := hp.positive
  have hCap := hp.pairs_le
  have hBp := hp.bypasses_le
  have hAll port (hport : port < 2 * cap) := hs.read_le hport
  unfold RouterNode.localBlocks at hb
  dsimp only at hb
  split at hb
  · contradiction
  · split at hb
    · split at hb
      · simp only [List.mem_singleton] at hb
        subst b
        change 1 ≤ 1 ∧ node.1.bypasses ≤ cap ∧ 0 ≤ 24 * cap + 4 ∧
          node.2.read 0 ≤ 24 * cap + 4
        have hCapPos := hp.pairs_pos
        exact ⟨le_rfl, by omega, Nat.zero_le _, hAll 0 (by omega)⟩
      · contradiction
    · rename_i hn₀ hn₁
      have hk : 1 < node.1.order := by omega
      have hPair (pair : ℕ) (hi : pair < node.1.pairs) :
          pair < 2 * (node.1.child 0).pairs ∧ pair < 2 * (node.1.child 1).pairs := by
        obtain ⟨k, hk'⟩ : ∃ k, node.1.order = k + 2 := ⟨node.1.order - 2, by omega⟩
        have hpairs := hp.pairs_eq
        rw [hk', show k + 2 - 1 = k + 1 by omega, pow_succ] at hpairs
        change pair < 2 * (node.1.pairs / 2) ∧ pair < 2 * (node.1.pairs / 2)
        omega
      have hBypass (pair : ℕ) (hi : pair < node.1.pairs) :
          RouterItem.Fits cap (.inl (node.bypass pair)) := by
        have hCount : node.1.pairs ≤ bypassWidth node.1.order := by
          cases he : node.1.order with
          | zero => omega
          | succ d =>
            rw [hp.pairs_eq, he, bypassWidth]
            change 2 ^ d ≤ 2 ^ d + 2 * bypassWidth d
            omega
        have hOut := hp.outAt_le (pair := pair) hk
        change 1 ≤ 1 ∧ node.1.bypasses + pair ≤ cap ∧
          blockNumber (node.1.outAt pair) 1 ≤ 24 * cap + 4 ∧
          node.2.read (2 * pair) ≤ 24 * cap + 4
        exact ⟨le_rfl, by omega, by unfold blockNumber; omega, hAll _ (by omega)⟩
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · obtain ⟨pair, hi, rfl⟩ := List.mem_map.mp hb
        have ⟨h0, h1⟩ := hPair pair (List.mem_range.mp hi)
        have h0 := (hp.child_fits hk (by decide : 0 ≤ 1)).output_le h0
        have h1 := (hp.child_fits hk (by decide : 1 ≤ 1)).output_le h1
        exact ⟨Nat.zero_le _, hp.outAt_le hk, h0.trans (by omega), h1.trans (by omega)⟩
      · obtain ⟨pair, hi, rfl⟩ := List.mem_map.mp hb
        have hPair : pair < node.1.pairs := List.mem_range.mp hi
        exact ⟨Nat.zero_le _, hp.inAt_le hk, hAll _ (by omega), hAll _ (by omega)⟩
      · split at hb
        · obtain ⟨pair, hi, rfl⟩ := List.mem_map.mp hb
          exact hBypass pair (List.mem_range.mp hi)
        · contradiction

private theorem expandRouterItem_fits {cap : ℕ} {item item' : RouterItem}
    (h : item.Fits cap) (hm : item' ∈ expandRouterItem item) : item'.Fits cap := by
  rcases item with b | node
  · have he : item' = .inl b := List.mem_singleton.mp hm
    rwa [he]
  · obtain ⟨hp, hs⟩ := h
    simp only [expandRouterItem, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      exact RouterNode.localBlocks_fits hp hs b hb
    · split at hm
      · contradiction
      · rename_i hOrder
        have hPos := hp.pairs_pos
        have hK := hp.order_le
        have hW := hp.pairs_le
        have hSw := hp.switches_le
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨hp.child_fits (by omega) (by decide), by
            change node.1.order - 1 ≤ cap ∧ 0 < node.1.pairs ∧ node.1.pairs ≤ cap ∧
              node.1.switches ≤ cap ∧ 0 ≤ 1
            omega⟩
        · exact ⟨hp.child_fits (by omega) (by decide), by
            change node.1.order - 1 ≤ cap ∧ 0 < node.1.pairs ∧ node.1.pairs ≤ cap ∧
              node.1.switches ≤ cap ∧ 1 ≤ 1
            omega⟩

/-- A node reserves space for its local blocks and all remaining levels of its subtree. -/
private def RouterItem.weight : RouterItem → ℕ
  | .inl _ => 1
  | .inr node => (4 * node.1.order + 1) * node.1.pairs

private def routerWeight (items : List RouterItem) : ℕ := (items.map RouterItem.weight).sum

private theorem routerWeight_map_inl (bs : List BlockData) :
    routerWeight (bs.map Sum.inl) = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, routerWeight, List.sum_cons, RouterItem.weight, List.length_cons] at *
    omega

private theorem localBlocks_length_le (node : RouterNode) (hp : 0 < node.1.pairs) :
    node.localBlocks.length ≤ 3 * node.1.pairs := by
  simp only [RouterNode.localBlocks]
  split
  · simp
  · split
    · split
      · simp; omega
      · simp
    · split <;> simp <;> omega

private theorem expandRouterItem_weight_le {cap : ℕ} {item : RouterItem}
    (h : item.Fits cap) : routerWeight (expandRouterItem item) ≤ item.weight := by
  rcases item with b | node
  · exact le_rfl
  · obtain ⟨hp, _⟩ := h
    let p := node.1
    have hLocal := localBlocks_length_le node hp.pairs_pos
    have hOrder : 0 < p.order := hp.positive
    have hAppend (xs ys : List RouterItem) :
        routerWeight (xs ++ ys) = routerWeight xs + routerWeight ys := by
      simp [routerWeight]
    rw [expandRouterItem, hAppend, routerWeight_map_inl]
    change node.localBlocks.length + _ ≤ (4 * p.order + 1) * p.pairs
    split
    · change node.localBlocks.length + 0 ≤ _
      have hThree : 3 ≤ 4 * p.order + 1 := by omega
      exact (by simpa using hLocal : node.localBlocks.length + 0 ≤ 3 * p.pairs).trans
        (Nat.mul_le_mul_right _ hThree)
    · rename_i hk
      have hTwice : 2 * (p.pairs / 2) ≤ p.pairs := by omega
      have hEq (arm : ℕ) : RouterItem.weight (.inr (node.child arm)) =
          (4 * (p.order - 1) + 1) * (p.pairs / 2) := rfl
      simp only [routerWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, hEq]
      calc
        _ = node.localBlocks.length + (4 * (p.order - 1) + 1) * (2 * (p.pairs / 2)) := by ring
        _ ≤ 3 * p.pairs + (4 * (p.order - 1) + 1) * p.pairs :=
          Nat.add_le_add hLocal (Nat.mul_le_mul_left _ hTwice)
        _ = (3 + (4 * (p.order - 1) + 1)) * p.pairs := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem routerWeight_expand_le (cap : ℕ) (items : List RouterItem)
    (h : ∀ item ∈ items, item.Fits cap) : routerWeight (expandRouter items) ≤ routerWeight items := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    have hHead := expandRouterItem_weight_le (h item List.mem_cons_self)
    have hTail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa only [expandRouter, List.flatMap_cons, routerWeight, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append] using Nat.add_le_add hHead hTail

private theorem routerList_length_le (cap : ℕ) (items : List RouterItem)
    (h : ∀ item ∈ items, item.Fits cap) :
    (encList encRouterItem items).length ≤ routerWeight items * (1024 * (cap + 1) + 1) := by
  induction items with
  | nil => simp [routerWeight]
  | cons item items ih =>
    have hx := h item List.mem_cons_self
    have hSize := hx.enc_length
    have hWeight : 1 ≤ item.weight := by
      cases item with
      | inl b => exact le_rfl
      | inr node =>
        have hp : node.1.Fits cap := hx.1
        change 1 ≤ (4 * node.1.order + 1) * node.1.pairs
        exact Nat.mul_pos (by omega) hp.pairs_pos
    have hLead : 2 * (encRouterItem item).length + 1 ≤
        item.weight * (1024 * (cap + 1) + 1) := by
      exact (by omega : 2 * (encRouterItem item).length + 1 ≤ 1024 * (cap + 1) + 1).trans
        (by simpa using Nat.mul_le_mul_right (1024 * (cap + 1) + 1) hWeight)
    have hTail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit, routerWeight,
      List.map_cons, List.sum_cons, Nat.add_mul] at *
    exact Nat.add_le_add hLead hTail

/-- Starting at the root, expanding one depth at a time preserves the frozen preorder. -/
def rootRouterNode (p : UnivParameters) : RouterNode :=
  let s := p.1
  let order := bridgeDepth s + 1
  let pairs := bridgeSiteCount s
  let switches := (2 * bridgeDepth s + 1) * pairs
  let tableStart := (3 * bridgeDepth s + 2) * pairs
  ((order, pairs, 0, switches, false), .inl (p.2.1, tableStart))

theorem rootRouterNode_polyTime :
    ComputableInPolyTime rootRouterNode univParameterEncoding encRouterNode := by
  let hd := univParameters_depth_polyTime
  let hs := univParameters_sites_polyTime
  let hn := (snd encUnary (encProd encUnary encUnary)).fst'
  let hSw := unary_mul' (unary_add' (unary_mul' (const 2) hd) (const 1)) hs
  let hTable := unary_mul' (unary_add' (unary_mul' (const 3) hd) (const 2)) hs
  exact ((unary_add' hd (const 1)).prod (hs.prod ((const 0).prod (hSw.prod (const false))))).prod
    ((sumInl (encProd encUnary encUnary) encBlockData).comp (hn.prod hTable))

theorem rootRouterNode_position (p : UnivParameters) :
    (rootRouterNode p).1 = RouterPosition.spec (bridgeDepth p.1 + 1) 0
      (benesSwitchCount (bridgeDepth p.1 + 1)) false := by
  rw [rootRouterNode, benesSwitchCount_succ]
  simp [RouterPosition.spec, bridgeSiteCount]

def rootRouterItems (p : UnivParameters) : List RouterItem :=
  expandRouter^[(rootRouterNode p).1.order] [.inr (rootRouterNode p)]

private theorem rootRouterItems_polyTime : ComputableInPolyTime rootRouterItems
    univParameterEncoding (encList encRouterItem) := by
  let hNode := rootRouterNode_polyTime
  let hOrder := hNode.fst'.fst'
  let hPairs := hNode.fst'.snd'.fst'
  let hN := (snd encUnary (encProd encUnary encUnary)).fst'
  let cap := fun p : UnivParameters =>
    bridgeProgramWidth p.1 + p.2.1 + (rootRouterNode p).1.order + (rootRouterNode p).1.pairs
  have hCap : ComputableInPolyTime cap univParameterEncoding encUnary :=
    unary_add' (unary_add' (unary_add' univParameters_rawProgramWidth_polyTime hN) hOrder) hPairs
  let hWeight := unary_mul' (unary_add' (unary_mul' (const 4) hOrder) (const 1)) hPairs
  let hLength := unary_mul' hWeight (unary_add' (unary_mul' (const 1024)
    (unary_add' hCap (const 1))) (const 1))
  have hInit := cons' ((sumInr encBlockData encRouterNode).comp hNode) (const [])
  have hBase (p : UnivParameters) : RouterItem.Fits (cap p) (.inr (rootRouterNode p)) := by
    have hWidth : bridgeProgramWidth p.1 = routerControlWidth (bridgeDepth p.1) +
        4 * bridgeSiteCount p.1 := rfl
    have hCtrl : routerControlWidth (bridgeDepth p.1) =
        benesSwitchCount (bridgeDepth p.1 + 1) + bypassWidth (bridgeDepth p.1 + 1) := rfl
    constructor
    · rw [rootRouterNode_position]
      refine ⟨by change 0 < bridgeDepth p.1 + 1; omega, ?_, rfl, ?_, ?_, ?_⟩
      · rw [← rootRouterNode_position]
        dsimp only [cap]
        omega
      · rw [← rootRouterNode_position]
        dsimp only [cap]
        omega
      · change 0 + benesSwitchCount (bridgeDepth p.1 + 1) ≤ cap p
        dsimp only [cap]
        omega
      · change benesSwitchCount (bridgeDepth p.1 + 1) + bypassWidth (bridgeDepth p.1 + 1) ≤ cap p
        dsimp only [cap]
        omega
    · rw [rootRouterNode]
      change p.2.1 ≤ cap p ∧ (3 * bridgeDepth p.1 + 2) * bridgeSiteCount p.1 ≤ cap p
      have h := routerControlWidth_eq (bridgeDepth p.1)
      change routerControlWidth (bridgeDepth p.1) = _ * bridgeSiteCount p.1 at h
      dsimp only [cap]
      omega
  refine (iterate_spec hOrder hInit expandRouter_polyTime
    (fun p _ items => (∀ item ∈ items, RouterItem.Fits (cap p) item) ∧
      routerWeight items ≤ RouterItem.weight (.inr (rootRouterNode p)))
    (fun p => ?_) (fun p _ items _ h => ?_) hLength.polyBounded
    (fun p _ items _ h => ?_)).1
  · refine ⟨fun item hi => ?_, ?_⟩
    · have he := List.mem_singleton.mp hi
      rw [he]
      exact hBase p
    · simp [routerWeight]
  · refine ⟨fun item hi => ?_, (routerWeight_expand_le _ _ h.1).trans h.2⟩
    obtain ⟨parent, hp, hmem⟩ := List.mem_flatMap.mp hi
    exact expandRouterItem_fits (h.1 parent hp) hmem
  · exact (routerList_length_le _ _ h.1).trans (Nat.mul_le_mul_right _ h.2)

def rootRouterBlocks (p : UnivParameters) : List BlockData :=
  (rootRouterItems p).flatMap (Sum.elim (fun b => [b]) (fun _ => []))

theorem rootRouterBlocks_polyTime :
    ComputableInPolyTime rootRouterBlocks univParameterEncoding (encList encBlockData) := by
  have hPiece : ComputableInPolyTime (Sum.elim (fun b : BlockData => [b]) (fun _ : RouterNode => []))
      encRouterItem (encList encBlockData) := sumElim (cons' id' (const [])) (const [])
  exact flatMapWith (hPiece.comp (snd encBool encRouterItem)) (const false) rootRouterItems_polyTime

theorem rootRouterBlocks_spec (p : UnivParameters) :
    rootRouterBlocks p =
      (routerBlocks (bridgeDepth p.1 + 1) 0 (benesSwitchCount (bridgeDepth p.1 + 1)) false
        ((evaluatorSource (bridgeDepth p.1) p.2.1) ∘ (· / 2))).map Block.data := by
  have hSource : ∀ port, (rootRouterNode p).2.read port =
      (evaluatorSource (bridgeDepth p.1) p.2.1 (port / 2)).number := by
    intro port
    have hTable := routerControlWidth_eq (bridgeDepth p.1)
    change routerControlWidth (bridgeDepth p.1) =
      (3 * bridgeDepth p.1 + 2) * bridgeSiteCount p.1 at hTable
    rw [rootRouterNode]
    change siteNumber p.2.1 ((3 * bridgeDepth p.1 + 2) * bridgeSiteCount p.1) (port / 2) = _
    rw [← hTable]
    simp only [siteNumber, evaluatorSource]
    split <;> rfl
  have hNode : rootRouterNode p =
      (RouterPosition.spec (bridgeDepth p.1 + 1) 0 (benesSwitchCount (bridgeDepth p.1 + 1)) false,
        (rootRouterNode p).2) := Prod.ext (rootRouterNode_position p) rfl
  have hItems : rootRouterItems p =
      (routerBlocks (bridgeDepth p.1 + 1) 0 (benesSwitchCount (bridgeDepth p.1 + 1)) false
        ((evaluatorSource (bridgeDepth p.1) p.2.1) ∘ (· / 2))).map (Sum.inl ∘ Block.data) := by
    unfold rootRouterItems
    rw [show (rootRouterNode p).1.order = bridgeDepth p.1 + 1 from rfl, hNode]
    exact expandRouter_spec _ _ _ (by omega) _ _ _ hSource
  rw [rootRouterBlocks, hItems, List.flatMap_map]
  simp only [Function.comp_apply, Sum.elim_inl]
  induction (routerBlocks (bridgeDepth p.1 + 1) 0 (benesSwitchCount (bridgeDepth p.1 + 1)) false
      ((evaluatorSource (bridgeDepth p.1) p.2.1) ∘ (· / 2))) with
  | nil => rfl
  | cons b rest ih => simp [List.flatMap_cons, ih]

end Obfuscation.Universal

end
