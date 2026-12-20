module

public import Obfuscation.Lib.Routing.LayoutTimeInput
public import Obfuscation.Lib.Univ.ProgramCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
Checks the polynomial-time gate compaction pass of `Routing.normalize`.
The truth tables preserve the native little-endian argument order, and
constant gates update only the map to the two reserved sources.
Outside Lean: cslib-frontier's `foldlWith_spec`, `length_encList_unary_le`,
`length_encList_le_mul`, `listSetWithInput`, `listGetDWithInput`, `of_finite`,
Mathlib's `List.getD_eq_getElem`, and Lean's `Array.toList_setIfInBounds`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Routing Turing.MultiTapeTM ComputableInPolyTime

abbrev JointNormalizeGateState := List ℕ × List NormalGateData × ℕ

abbrev jointNormalizeGateStateEncoding : JointNormalizeGateState ↪ List Bool :=
  encProd (encList encUnary) (encProd (encList encUnaryGateData) encUnary)

def jointNormalizeGateStep (inputCount : ℕ) (acc : JointNormalizeGateState) (line : Boolean.Op × List ℕ) :
    JointNormalizeGateState :=
  let (wireMap, gates, oldWire) := acc
  let first := wireMap.getD (line.2.getD 0 0) 0
  let second := wireMap.getD (line.2.getD 1 0) 0
  let newWire := inputCount + 2 + gates.length
  match line.1 with
  | .const bit => (wireMap.set oldWire (inputCount + bit.toNat), gates, oldWire + 1)
  | .not => (wireMap.set oldWire newWire, gates ++ [([first], [true, false])], oldWire + 1)
  | .and => (wireMap.set oldWire newWire, gates ++ [([first, second], [false, false, false, true])], oldWire + 1)
  | .or => (wireMap.set oldWire newWire, gates ++ [([first, second], [false, true, true, true])], oldWire + 1)

private def jointGateTag : Boolean.Op → ℕ
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4

private theorem jointNormalizeGateStep_polyTime :
    ComputableInPolyTime (fun p : (ℕ × JointNormalizeGateState) × (Boolean.Op × List ℕ) =>
      jointNormalizeGateStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary jointNormalizeGateStateEncoding) Universal.encAssemblyGate)
      jointNormalizeGateStateEncoding := by
  let env := fst (encProd encUnary jointNormalizeGateStateEncoding) Universal.encAssemblyGate
  let line := snd (encProd encUnary jointNormalizeGateStateEncoding) Universal.encAssemblyGate
  let tag := (of_finite (encIn := circuitGateEncoding) (encOut := encUnary) jointGateTag).comp line.fst'
  let I := env.fst'
  let W := env.snd'.fst'
  let G := env.snd'.snd'.fst'
  let old := env.snd'.snd'.snd'
  let next := unary_add' old (const 1)
  let read (j : ℕ) := listGetDWithInput W (listGetDWithInput line.snd' (const j) 0) 0
  let first := cons' (read 0) (const [])
  let both := cons' (read 0) (cons' (read 1) (const []))
  let update := listSetWithInput encUnary W old (unary_add' (unary_add' I (const 2)) ((length_list encUnaryGateData).comp G))
  let keepConst (bit : Bool) := (listSetWithInput encUnary W old (unary_add' I (const bit.toNat))).prod (G.prod next)
  let appendNot := update.prod ((listAppend' G (cons' (first.prod (const [true, false])) (const []))).prod next)
  let appendAnd := update.prod ((listAppend' G (cons' (both.prod (const [false, false, false, true])) (const []))).prod next)
  let appendOr := update.prod ((listAppend' G (cons' (both.prod (const [false, true, true, true])) (const []))).prod next)
  refine ((unary_beq tag (const 0)).ite' (keepConst false)
    ((unary_beq tag (const 1)).ite' (keepConst true)
      ((unary_beq tag (const 2)).ite' appendNot ((unary_beq tag (const 3)).ite' appendAnd appendOr)))).of_enc_eq ?_
  rintro ⟨⟨I, W, G, old⟩, op, args⟩
  cases op with
  | const bit => cases bit <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

abbrev JointNormalizeGates := (ℕ × ℕ × List ℕ) × List (Boolean.Op × List ℕ)

abbrev jointNormalizeGatesEncoding : JointNormalizeGates ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary (encList encUnary))) (encList Universal.encAssemblyGate)

def jointNormalizeGates (p : JointNormalizeGates) : JointNormalizeGateState :=
  p.2.foldl (jointNormalizeGateStep p.1.1) (p.1.2.2, [], p.1.2.1)

private theorem jointNormalizeWireBound {list : List ℕ} {x : ℕ} (h : x ∈ list) :
    x ≤ (encList encUnary list).length := by
  induction list with
  | nil => contradiction
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit, encUnary_apply, List.length_replicate]
    rcases List.mem_cons.mp h with rfl | hy
    · omega
    · have := ih hy
      omega

private theorem getD_le_bound {xs : List ℕ} {b : ℕ} (h : ∀ x ∈ xs, x ≤ b) (i : ℕ) : xs.getD i 0 ≤ b := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi)]

private def jointGateStateBound (p : JointNormalizeGates) (count : ℕ) (acc : JointNormalizeGateState) : Prop :=
  let b := p.1.1 + 2 + (encList encUnary p.1.2.2).length + count
  acc.1.length = p.1.2.2.length ∧ (∀ x ∈ acc.1, x ≤ b) ∧ acc.2.1.length ≤ count ∧
    acc.2.2 = p.1.2.1 + count ∧
    ∀ g ∈ acc.2.1, g.1.length ≤ 2 ∧ (∀ x ∈ g.1, x ≤ b) ∧ g.2.length ≤ 4

private theorem jointGateStateBound_step (p : JointNormalizeGates) (k : ℕ) (acc : JointNormalizeGateState)
    (line : Boolean.Op × List ℕ) (h : jointGateStateBound p k acc) :
    jointGateStateBound p (k + 1) (jointNormalizeGateStep p.1.1 acc line) := by
  let b := p.1.1 + 2 + (encList encUnary p.1.2.2).length + k
  obtain ⟨hWLen, hW, hGLen, hNext, hG⟩ := h
  have grow : b ≤ b + 1 := Nat.le_succ _
  have oldGate (g : NormalGateData) (hg : g ∈ acc.2.1) :
      g.1.length ≤ 2 ∧ (∀ x ∈ g.1, x ≤ b + 1) ∧ g.2.length ≤ 4 := by
    obtain ⟨h1, h2, h3⟩ := hG g hg
    exact ⟨h1, fun x hx => (h2 x hx).trans grow, h3⟩
  have wire (w : ℕ) (hw : w ≤ b + 1) : ∀ x ∈ acc.1.set acc.2.2 w, x ≤ b + 1 := by
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact (hW x hx).trans grow
    · exact hw
  have newWire : p.1.1 + 2 + acc.2.1.length ≤ b + 1 := by dsimp only [b]; omega
  have read (i : ℕ) : acc.1.getD (line.2.getD i 0) 0 ≤ b + 1 := (getD_le_bound hW _).trans grow
  have one (args : List ℕ) (table : List Bool) (argsLen : args.length ≤ 2)
      (argsBound : ∀ x ∈ args, x ≤ b + 1) (tableLen : table.length ≤ 4) :
      jointGateStateBound p (k + 1)
        (acc.1.set acc.2.2 (p.1.1 + 2 + acc.2.1.length), acc.2.1 ++ [(args, table)], acc.2.2 + 1) := by
    refine ⟨by rw [List.length_set, hWLen], wire _ newWire, ?_, ?_, ?_⟩
    · simpa only [List.length_append, List.length_singleton] using Nat.succ_le_succ hGLen
    · change acc.2.2 + 1 = p.1.2.1 + (k + 1)
      omega
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact oldGate g hg
      · obtain rfl := List.mem_singleton.mp hg
        exact ⟨argsLen, argsBound, tableLen⟩
  unfold jointNormalizeGateStep
  dsimp only
  have both : ∀ x ∈ [acc.1.getD (line.2.getD 0 0) 0, acc.1.getD (line.2.getD 1 0) 0], x ≤ b + 1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact read 0
    · obtain rfl := List.mem_singleton.mp hx
      exact read 1
  split
  · rename_i bit _
    exact ⟨by rw [List.length_set, hWLen], wire _ (by cases bit <;> simp [b] <;> omega),
      hGLen.trans (Nat.le_succ _), by change acc.2.2 + 1 = p.1.2.1 + (k + 1); omega, oldGate⟩
  · exact one _ _ (by simp) (by simpa only [List.mem_singleton, forall_eq] using read 0) (by decide)
  · exact one _ _ (by simp) both (by decide)
  · exact one _ _ (by simp) both (by decide)

theorem jointNormalizeGates_polyTime :
    ComputableInPolyTime jointNormalizeGates jointNormalizeGatesEncoding jointNormalizeGateStateEncoding := by
  let p := id' (encIn := jointNormalizeGatesEncoding)
  let count := (length_list Universal.encAssemblyGate).comp p.snd'
  let wireList := p.fst'.snd'.snd'
  let initial := wireList.prod ((const (encOut := encList encUnaryGateData) []).prod p.fst'.snd'.fst')
  let bound := unary_add' (unary_add' (unary_add' p.fst'.fst' (const 2)) ((encoding_length (encList encUnary)).comp wireList)) count
  let wireSize := unary_mul' ((length_list encUnary).comp wireList) (unary_add' (unary_mul' (const 2) bound) (const 1))
  let gateSize := unary_mul' count (unary_add' (unary_mul' (const 16) bound) (const 19))
  let nextSize := unary_add' p.fst'.snd'.fst' count
  let size := unary_add' (unary_add' (unary_mul' (const 2) wireSize) (const 1))
    (unary_add' (unary_add' (unary_mul' (const 2) gateSize) (const 1)) nextSize)
  refine (foldlWith_spec p.fst'.fst' p.snd' initial jointNormalizeGateStep_polyTime
    (fun a pref acc => jointGateStateBound a pref.length acc) ?_ ?_ size.polyBounded ?_).1
  · intro a
    refine ⟨rfl, ?_, by simp, by simp, by simp⟩
    intro x hx
    have h : x ≤ (encList encUnary a.1.2.2).length := jointNormalizeWireBound hx
    change x ≤ a.1.1 + 2 + (encList encUnary a.1.2.2).length + 0
    omega
  · intro a pref acc line _ h
    simpa only [List.length_append, List.length_singleton] using jointGateStateBound_step a pref.length acc line h
  · intro a pref acc hPref h
    let b := a.1.1 + 2 + (encList encUnary a.1.2.2).length + a.2.length
    obtain ⟨hWLen, hW, hGLen, hNext, hG⟩ := h
    have hLen := hPref.length_le
    have hb : a.1.1 + 2 + (encList encUnary a.1.2.2).length + pref.length ≤ b := Nat.add_le_add_left hLen _
    have hWireSize := length_encList_unary_le hWLen.le (fun x hx => (hW x hx).trans hb)
    have hGateEntry (g : NormalGateData) (hg : g ∈ acc.2.1) : (encUnaryGateData g).length ≤ 8 * b + 9 := by
      obtain ⟨hArgs, hVals, hTable⟩ := hG g hg
      have hArgsSize := length_encList_unary_le hArgs (fun x hx => (hVals x hx).trans hb)
      change (encProd (encList encUnary) encBits g).length ≤ 8 * b + 9
      rw [Cslib.Encoding.length_encProd]
      change _ + _ + g.2.length ≤ _
      omega
    have hGateSize : (encList encUnaryGateData acc.2.1).length ≤ a.2.length * (16 * b + 19) := by
      have hh := length_encList_le_mul encUnaryGateData (hGLen.trans hLen) hGateEntry
      simpa only [show 2 * (8 * b + 9) + 1 = 16 * b + 19 by omega] using hh
    have hNextSize : acc.2.2 ≤ a.1.2.1 + a.2.length := by rw [hNext]; exact Nat.add_le_add_left hLen _
    simp only [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
    exact add_le_add (add_le_add (Nat.mul_le_mul_left 2 hWireSize) le_rfl)
      (add_le_add (add_le_add (Nat.mul_le_mul_left 2 hGateSize) le_rfl) hNextSize)

theorem jointNormalizeGates_eq (inputCount n : ℕ) (wireMap : Array ℕ) (lines : List (Boolean.Op × List ℕ)) :
    let run := lines.foldl (Routing.recordGate inputCount) (wireMap, #[], n)
    jointNormalizeGates ((inputCount, n, wireMap.toList), lines) = (run.1.toList, run.2.1.toList.map NormalGate.asData, run.2.2) := by
  intro run
  let data (state : Array ℕ × Array NormalGate × ℕ) := (state.1.toList, state.2.1.toList.map NormalGate.asData, state.2.2)
  have step (acc : Array ℕ × Array NormalGate × ℕ) (line : Boolean.Op × List ℕ) :
      jointNormalizeGateStep inputCount (data acc) line = data (Routing.recordGate inputCount acc line) := by
    obtain ⟨wires, gates, next⟩ := acc
    obtain ⟨op, args⟩ := line
    have get (i : ℕ) : wires.toList.getD i 0 = wires.getD i 0 := by
      simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    cases op <;>
      simp only [jointNormalizeGateStep, Routing.recordGate, data, get, List.getD_eq_getElem?_getD, List.length_map,
        Array.length_toList, Array.toList_setIfInBounds, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
        NormalGate.asData, NormalGate.arguments] <;> rfl
  have fold (xs : List (Boolean.Op × List ℕ)) (acc : Array ℕ × Array NormalGate × ℕ) :
      xs.foldl (jointNormalizeGateStep inputCount) (data acc) = data (xs.foldl (Routing.recordGate inputCount) acc) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons line rest ih => simp only [List.foldl_cons, step, ih]
  exact fold lines (wireMap, #[], n)

end Obfuscation.FE1

end
