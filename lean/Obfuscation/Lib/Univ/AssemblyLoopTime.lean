module

public import Obfuscation.Lib.Univ.AssemblyTime
public import Obfuscation.Lib.Univ.EvaluatorSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Bound the length of each intermediate assembly state during the printing pass. -/
def AssemblyData.cappedEmit (cap : ℕ) (a : AssemblyData) (b : BlockData) : AssemblyData :=
  if (encAssemblyData (a.emitReady b)).length ≤ cap then a.emitReady b else a

private theorem assemblyData_cappedEmit_polyTime :
    ComputableInPolyTime (fun p : (ℕ × AssemblyData) × BlockData =>
      AssemblyData.cappedEmit p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encAssemblyData) encBlockData) encAssemblyData := by
  let h := fst (encProd encUnary encAssemblyData) encBlockData
  let hRun := assemblyData_emitReady_polyTime.comp (h.snd'.prod (snd _ encBlockData))
  have hLen := (encoding_length encAssemblyData).comp hRun
  exact ite_decide (unary_le.comp (hLen.prod h.fst')) hRun h.snd'

private theorem cappedEmit_length_le (cap bound : ℕ) (a : AssemblyData) (b : BlockData)
    (hInit : (encAssemblyData a).length ≤ bound) (hCap : cap ≤ bound) :
    (encAssemblyData (AssemblyData.cappedEmit cap a b)).length ≤ bound := by
  unfold AssemblyData.cappedEmit
  split
  · exact (by assumption : (encAssemblyData (a.emitReady b)).length ≤ cap).trans hCap
  · exact hInit

private theorem cappedFold_length_le (cap bound : ℕ) (a : AssemblyData) (bs : List BlockData)
    (hInit : (encAssemblyData a).length ≤ bound) (hCap : cap ≤ bound) :
    (encAssemblyData (bs.foldl (AssemblyData.cappedEmit cap) a)).length ≤ bound := by
  induction bs generalizing a with
  | nil => exact hInit
  | cons b bs ih => exact ih _ (cappedEmit_length_le cap bound a b hInit hCap)

abbrev AssemblyPass := AssemblyData × List BlockData

abbrev encAssemblyPass : AssemblyPass ↪ List Bool :=
  encProd encAssemblyData (encList encBlockData)

private theorem cappedFold_polyTime :
    ComputableInPolyTime (fun p : ℕ × AssemblyPass =>
      p.2.2.foldl (AssemblyData.cappedEmit p.1) p.2.1)
        (encProd encUnary encAssemblyPass) encAssemblyData := by
  let h1 := fst encUnary encAssemblyPass
  let h2 := snd encUnary encAssemblyPass
  let ha := h2.fst'
  let hs := h2.snd'
  have hBudget := unary_add' ((encoding_length encAssemblyData).comp ha) h1
  refine foldlWith h1 hs ha assemblyData_cappedEmit_polyTime hBudget.polyBounded ?_
  intro x i _
  exact cappedFold_length_le x.1 _ x.2.1 _ (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- Partition the pending blocks by current readiness, then emit the ready list in order. -/
def assemblyPass (cap : ℕ) (state : AssemblyPass) : AssemblyPass :=
  let ready := state.2.filter (state.1.ready ·)
  let waiting := state.2.filter (!state.1.ready ·)
  (ready.foldl (AssemblyData.cappedEmit cap) state.1, waiting)

private theorem assemblyPass_polyTime :
    ComputableInPolyTime (fun p : ℕ × AssemblyPass => assemblyPass p.1 p.2)
      (encProd encUnary encAssemblyPass) encAssemblyPass := by
  let hcap := fst encUnary encAssemblyPass
  let hState := snd encUnary encAssemblyPass
  let ha := hState.fst'
  let hs := hState.snd'
  have hReady := filterWith assemblyData_ready_polyTime ha hs
  have hNotReady := (bool_not.comp assemblyData_ready_polyTime)
  have hWaiting := filterWith hNotReady ha hs
  exact (cappedFold_polyTime.comp (hcap.prod (ha.prod hReady))).prod hWaiting

private theorem length_encList_filter_le {α : Type} (enc : α ↪ List Bool) (p : α → Bool)
    (xs : List α) : (encList enc (xs.filter p)).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ite_false, encList_cons, List.length_append]
      exact ih.trans (Nat.le_add_left _ _)
    · simp only [List.filter_cons, hp, ite_true, encList_cons, List.length_append]
      exact Nat.add_le_add_left ih _

/-- A polynomially bounded pass loop on encoded block lists. -/
def assemblyPasses (cap : ℕ) (state : AssemblyPass) : AssemblyPass :=
  (assemblyPass cap)^[state.2.length] state

theorem assemblyPasses_polyTime :
    ComputableInPolyTime (fun p : ℕ × AssemblyPass => assemblyPasses p.1 p.2)
      (encProd encUnary encAssemblyPass) encAssemblyPass := by
  let hcap := fst encUnary encAssemblyPass
  let hInput := snd encUnary encAssemblyPass
  let hCount := (length_list encBlockData).comp hInput.snd'
  let hBudget := unary_add'
    (unary_add' (unary_mul' (const 2)
      (unary_add' ((encoding_length encAssemblyData).comp hInput.fst') hcap)) (const 1))
    ((encoding_length (encList encBlockData)).comp hInput.snd')
  obtain ⟨hTime, _⟩ := iterateWith_spec hcap hCount hInput assemblyPass_polyTime
    (fun p _ state =>
      (encAssemblyData state.1).length ≤ (encAssemblyData p.2.1).length + p.1 ∧
        (encList encBlockData state.2).length ≤ (encList encBlockData p.2.2).length)
    (fun p => ⟨Nat.le_add_right _ _, le_rfl⟩) (fun p _ a _ h => by
      refine ⟨cappedFold_length_le p.1 _ _ _ h.1 (Nat.le_add_left _ _), ?_⟩
      exact (length_encList_filter_le encBlockData _ _).trans h.2)
    hBudget.polyBounded (fun p _ a _ h => by
      rw [show (encAssemblyPass a).length =
        2 * (encAssemblyData a.1).length + 1 + (encList encBlockData a.2).length from
          Cslib.Encoding.length_encProd encAssemblyData (encList encBlockData) a]
      change 2 * (encAssemblyData a.1).length + 1 + (encList encBlockData a.2).length ≤
        2 * ((encAssemblyData p.2.1).length + p.1) + 1 + (encList encBlockData p.2.2).length
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h.1) 1) h.2)
  exact hTime

/-- Unary storage budget for an assembly with the indicated ports and maximum gate count. -/
def assemblyStorageBound (programWidth dataWidth gates : ℕ) : ℕ :=
  128 * (programWidth + dataWidth + gates + 1) ^ 2

private theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (xs : List α)
    (bound : ℕ) (h : ∀ x ∈ xs, (enc x).length ≤ bound) :
    (encList enc xs).length ≤ xs.length * (2 * bound + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem Assembly.Consistent.data_length_le {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (G : ℕ) (hg : a.gates.size ≤ G) :
    (encAssemblyData a.data).length ≤ assemblyStorageBound a.programWidth a.dataWidth G := by
  let W := a.programWidth + a.dataWidth + G + 1
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hBound : a.zeroWire + a.gates.size ≤ W := by dsimp [W, Assembly.zeroWire]; omega
  have hCode : Program.IsCodeFrom Boolean.signature a.zeroWire 0 a.gates.toList :=
    Program.isSome_ofCode_iff.mp (by rw [← h.code.code_eq, Program.ofCode_code]; rfl)
  have hGate (gate : Boolean.Op × List ℕ) (hMem : gate ∈ a.gates.toList) :
      (encAssemblyGate gate).length ≤ 4 * W + 9 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hMem
    obtain ⟨hArity, hWire⟩ := hCode.getElem i hi
    let gate := a.gates.toList[i]
    have hTwo : gate.2.length ≤ 2 := hArity.trans_le (by
      cases gate.1 <;> simp)
    have hArgs : (encList encUnary gate.2).length ≤ gate.2.length * (2 * W + 1) := by
      apply length_encList_le
      intro j hj
      have hw := hWire j hj
      simp only [encUnary_apply, List.length_replicate]
      have hi' : i < a.gates.size := by simpa using hi
      rw [Nat.add_zero] at hw
      omega
    have hTag : (circuitGateEncoding gate.1).length = 3 := by cases gate.1 <;> rfl
    change (encAssemblyGate gate).length ≤ _
    rw [Cslib.Encoding.length_encProd, hTag]
    have hProduct := Nat.mul_le_mul_right (2 * W + 1) hTwo
    omega
  have hGatesBound : (encList encAssemblyGate a.gates.toList).length ≤ G * (8 * W + 19) := by
    have hList := length_encList_le encAssemblyGate a.gates.toList (4 * W + 9) hGate
    rw [Array.length_toList, show 2 * (4 * W + 9) + 1 = 8 * W + 19 by omega] at hList
    exact hList.trans (Nat.mul_le_mul_right _ hg)
  have hWire (stored : Option ℕ) (hMem : stored ∈ a.blockWires.toList) :
      (encSilentOption encUnary stored).length ≤ W + 1 := by
    cases stored with
    | none => simp [encSilentOption_none]
    | some wire =>
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hMem
      have hi' : i < a.blockWires.size := by simpa using hi
      have hLookup : a.lookup (.block i) = some wire := by
        have hAt : a.blockWires[i] = some wire := he
        simp [Assembly.lookup, Array.getElem?_eq_getElem hi', hAt]
      have hw := (h.block i wire hLookup).1
      simp only [encSilentOption_some, encUnary_apply, List.length_cons, List.length_replicate]
      omega
  have hSlotsBound : (encList (encSilentOption encUnary) a.blockWires.toList).length ≤
      2 * a.programWidth * (2 * W + 3) := by
    have hList := length_encList_le (encSilentOption encUnary) a.blockWires.toList (W + 1) hWire
    have hl : a.blockWires.toList.length = 2 * a.programWidth :=
      Array.length_toList.trans h.capacity
    rwa [hl, show 2 * (W + 1) + 1 = 2 * W + 3 by omega] at hList
  have hWidth : a.programWidth + a.dataWidth ≤ W := by dsimp [W]; omega
  have hG : G ≤ W := by dsimp [W]; omega
  have hP : a.programWidth ≤ W := by dsimp [W]; omega
  have hGates' : (encList encAssemblyGate a.gates.toList).length ≤ W * (8 * W + 19) :=
    hGatesBound.trans (Nat.mul_le_mul_right _ hG)
  have hSlots' : (encList (encSilentOption encUnary) a.blockWires.toList).length ≤
      2 * W * (2 * W + 3) :=
    hSlotsBound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hP))
  change (encAssemblyData a.data).length ≤ 128 * W ^ 2
  simp only [encAssemblyData, Assembly.data, Cslib.Encoding.length_encProd, encUnary_apply,
    List.length_replicate]
  nlinarith only [hW, hWidth, hGates', hSlots', Nat.mul_le_mul_left W hW]

private theorem cappedFold_eq_emit {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (G : ℕ) (bs : List Block)
    (hSize : a.gates.size + 24 * bs.length ≤ G)
    (hReady : ∀ b ∈ bs, b.ready a)
    (hFits : ∀ b ∈ bs, b.controlFits a.programWidth)
    (hEq : ∀ b ∈ bs, b.Equations a.programWidth bits blocks) :
    ∃ final, bs.foldlM Block.emit a = some final ∧
      (bs.map Block.data).foldl
        (AssemblyData.cappedEmit (assemblyStorageBound a.programWidth a.dataWidth G)) a.data =
          final.data ∧
      a.sameInputs final ∧ Nonempty (final.Consistent bits blocks) ∧
      final.gates.size ≤ a.gates.size + 24 * bs.length ∧
      ∀ s, (a.lookup s).isSome → (final.lookup s).isSome := by
  induction bs generalizing a with
  | nil =>
    exact ⟨a, rfl, rfl, ⟨rfl, rfl⟩, ⟨h⟩, by simp, fun _ h' => h'⟩
  | cons b rest ih =>
    obtain ⟨next, hEmit, hInputs, ⟨hNext⟩, hKeep, _⟩ :=
      b.emit_consistent h (hReady _ List.mem_cons_self) (hFits _ List.mem_cons_self)
        (hEq _ List.mem_cons_self)
    have hStepSize : next.gates.size ≤ a.gates.size + 24 :=
      (emitBlock_gates_size b hEmit).trans (Nat.add_le_add_left (blockGateBudget_le b) _)
    have hSizeRest : next.gates.size + 24 * rest.length ≤ G := by
      simp only [List.length_cons] at hSize
      omega
    have hGate := hNext.data_length_le G (by omega)
    have hCapEq : assemblyStorageBound next.programWidth next.dataWidth G =
        assemblyStorageBound a.programWidth a.dataWidth G := by rw [← hInputs.1, ← hInputs.2]
    rw [hCapEq] at hGate
    have hReadyRest (c : Block) (hc : c ∈ rest) : c.ready next := by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp (hReady c (List.mem_cons_of_mem _ hc))
      exact Bool.and_eq_true_iff.mpr ⟨hKeep _ h₁, hKeep _ h₂⟩
    have hFitsRest (c : Block) (hc : c ∈ rest) : c.controlFits next.programWidth :=
      hInputs.1 ▸ hFits c (List.mem_cons_of_mem _ hc)
    have hEqRest (c : Block) (hc : c ∈ rest) : c.Equations next.programWidth bits blocks :=
      hInputs.1 ▸ hEq c (List.mem_cons_of_mem _ hc)
    obtain ⟨final, hFold, hFoldData, hFinalInputs, hFinal, hFinalSize, hFinalKeep⟩ :=
      ih hNext hSizeRest hReadyRest hFitsRest hEqRest
    rw [hCapEq] at hFoldData
    have hData := Assembly.data_emitReady_of_emit hEmit
    refine ⟨final, by simp [hEmit, hFold], ?_, hInputs.trans hFinalInputs, hFinal,
      by simpa only [List.length_cons] using
        (hFinalSize.trans (by omega : next.gates.size + 24 * rest.length ≤
          a.gates.size + 24 * (rest.length + 1))),
      fun s hs => hFinalKeep s (hKeep s hs)⟩
    simp only [List.map_cons, List.foldl_cons, AssemblyData.cappedEmit, hData, hGate, ite_true]
    exact hFoldData

private theorem length_partition_sum {α : Type} (p : α → Bool) (xs : List α) :
    (xs.partition p).1.length + (xs.partition p).2.length = xs.length := by
  simp only [List.partition_eq_filter_filter]
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp, Function.comp_apply] <;> omega

/-- On a successful frozen assembly, the explicitly bounded pass loop returns that same code. -/
theorem assemblyPass_iterate_of_emitBlocks {a final : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (G fuel : ℕ) (bs : List Block)
    (hSize : a.gates.size + 24 * bs.length ≤ G)
    (hFits : ∀ b ∈ bs, b.controlFits a.programWidth)
    (hEq : ∀ b ∈ bs, b.Equations a.programWidth bits blocks)
    (hEmit : emitBlocks fuel bs a = some final) :
    (assemblyPass (assemblyStorageBound a.programWidth a.dataWidth G))^[fuel]
        (a.data, bs.map Block.data) = (final.data, []) := by
  induction fuel generalizing a bs with
  | zero =>
    cases bs with
    | nil => cases hEmit; rfl
    | cons b bs => contradiction
  | succ fuel ih =>
    cases bs with
    | nil =>
      cases hEmit
      rw [Function.iterate_succ_apply, show assemblyPass
        (assemblyStorageBound final.programWidth final.dataWidth G) (final.data, [].map Block.data) =
          (final.data, []) by rfl]
      exact ih h [] hSize hFits hEq (by cases fuel <;> rfl)
    | cons b rest =>
      let bs := b :: rest
      let parts := bs.partition (Block.ready a)
      have hReady : ∀ c, c ∈ parts.1 ↔ c ∈ bs ∧ c.ready a := by
        intro c
        simp [parts, List.partition_eq_filter_filter]
      have hWaiting : ∀ c, c ∈ parts.2 ↔ c ∈ bs ∧ ¬ c.ready a := by
        intro c
        simp [parts, List.partition_eq_filter_filter]
      have hLength : parts.1.length + parts.2.length = bs.length :=
        length_partition_sum (Block.ready a) bs
      have hReadySize : a.gates.size + 24 * parts.1.length ≤ G := by
        change a.gates.size + 24 * bs.length ≤ G at hSize
        omega
      obtain ⟨mid, hReadyEmit, hReadyData, hInputs, ⟨hMid⟩, hMidSize, _⟩ :=
        cappedFold_eq_emit h G parts.1 hReadySize (fun c hc => ((hReady c).mp hc).2)
          (fun c hc => hFits c ((hReady c).mp hc).1)
          (fun c hc => hEq c ((hReady c).mp hc).1)
      change (if parts.1.isEmpty then none else
        (parts.1.foldlM Block.emit a).bind (emitBlocks fuel parts.2)) = some final at hEmit
      have hTailEmit : emitBlocks fuel parts.2 mid = some final := by
        split at hEmit
        · contradiction
        · simpa only [hReadyEmit, Option.bind_some] using hEmit
      have hTailSize : mid.gates.size + 24 * parts.2.length ≤ G := by
        change a.gates.size + 24 * bs.length ≤ G at hSize
        omega
      have hTailFits (b : Block) (hb : b ∈ parts.2) : b.controlFits mid.programWidth :=
        hInputs.1 ▸ hFits b ((hWaiting b).mp hb).1
      have hTailEq (b : Block) (hb : b ∈ parts.2) : b.Equations mid.programWidth bits blocks :=
        hInputs.1 ▸ hEq b ((hWaiting b).mp hb).1
      have hAfter := ih hMid parts.2 hTailSize hTailFits hTailEq hTailEmit
      rw [← hInputs.1, ← hInputs.2] at hAfter
      have hPartReady : (bs.map Block.data).filter (a.data.ready ·) = parts.1.map Block.data := by
        rw [List.filter_map]
        simp [parts, List.partition_eq_filter_filter, Function.comp_def, Assembly.data_ready]
      have hPartWaiting : (bs.map Block.data).filter (!a.data.ready ·) = parts.2.map Block.data := by
        rw [List.filter_map]
        simp [parts, List.partition_eq_filter_filter, Function.comp_def, Assembly.data_ready]
      rw [Function.iterate_succ_apply]
      change (assemblyPass (assemblyStorageBound a.programWidth a.dataWidth G))^[fuel]
        (assemblyPass (assemblyStorageBound a.programWidth a.dataWidth G) (a.data, bs.map Block.data)) = _
      simp only [assemblyPass, hPartReady, hPartWaiting, hReadyData]
      exact hAfter

end Obfuscation.Universal

end
