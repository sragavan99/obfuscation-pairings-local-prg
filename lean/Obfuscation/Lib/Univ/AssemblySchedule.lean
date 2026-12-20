module

public import Obfuscation.Lib.Univ.AssemblyEmission
import Mathlib.Data.Nat.Find

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)

/-- A block can use a currently available signal or an output of a lower-ranked pending block. -/
def Assembly.Schedulable (a : Assembly) (pending : List Block) (rank : Block → ℕ) : Prop :=
  ∀ b ∈ pending, ∀ s : Signal, s = b.first ∨ s = b.second →
    (a.lookup s).isSome ∨
      ∃ producer ∈ pending, ∃ key, s = .block key ∧ producer.produces key ∧ rank producer < rank b

private theorem Block.ready_of_lookup {a : Assembly} {b : Block}
    (h : ∀ s : Signal, s = b.first ∨ s = b.second → (a.lookup s).isSome) : b.ready a :=
  Bool.and_eq_true_iff.mpr ⟨h _ (.inl rfl), h _ (.inr rfl)⟩

private theorem Assembly.Schedulable.exists_ready {a : Assembly} {pending : List Block}
    {rank : Block → ℕ} (h : a.Schedulable pending rank) (hne : pending ≠ []) :
    ∃ b ∈ pending, b.ready a := by
  classical
  have hx : ∃ r, ∃ b ∈ pending, rank b = r := by
    cases pending with
    | nil => contradiction
    | cons b pending => exact ⟨rank b, b, List.mem_cons_self, rfl⟩
  obtain ⟨b, hb, hrank⟩ := Nat.find_spec hx
  refine ⟨b, hb, Block.ready_of_lookup fun s hs => ?_⟩
  rcases h b hb s hs with hAvailable | ⟨producer, hp, _, _, _, hr⟩
  · exact hAvailable
  · have hMin := Nat.find_min' hx ⟨producer, hp, rfl⟩
    omega

private theorem emitReady_consistent {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (ready : List Block)
    (hReady : ∀ b ∈ ready, b.ready a)
    (hFits : ∀ b ∈ ready, b.controlFits a.programWidth)
    (hEq : ∀ b ∈ ready, b.Equations a.programWidth bits blocks) :
    ∃ next, ready.foldlM Block.emit a = some next ∧ a.sameInputs next ∧
      Nonempty (next.Consistent bits blocks) ∧
      (∀ s, (a.lookup s).isSome → (next.lookup s).isSome) ∧
      ∀ b ∈ ready, ∀ k, b.produces k → (next.lookup (.block k)).isSome := by
  induction ready generalizing a with
  | nil => exact ⟨a, rfl, ⟨rfl, rfl⟩, ⟨h⟩, fun _ h' => h', fun _ h' => by cases h'⟩
  | cons b rest ih =>
    obtain ⟨next, hEmit, hInputs, ⟨hNext⟩, hKeep, hProduce⟩ :=
      b.emit_consistent h (hReady _ List.mem_cons_self) (hFits _ List.mem_cons_self)
        (hEq _ List.mem_cons_self)
    have hTailReady (c : Block) (hc : c ∈ rest) : c.ready next := by
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp (hReady c (List.mem_cons_of_mem _ hc))
      exact Bool.and_eq_true_iff.mpr ⟨hKeep _ h₁, hKeep _ h₂⟩
    have hTailFits (c : Block) (hc : c ∈ rest) : c.controlFits next.programWidth :=
      hInputs.1 ▸ hFits c (List.mem_cons_of_mem _ hc)
    have hTailEq (c : Block) (hc : c ∈ rest) : c.Equations next.programWidth bits blocks :=
      hInputs.1 ▸ hEq c (List.mem_cons_of_mem _ hc)
    obtain ⟨final, hFold, hFinalInputs, hFinal, hFinalKeep, hFinalProduce⟩ :=
      ih hNext hTailReady hTailFits hTailEq
    refine ⟨final, by simp [hEmit, hFold], hInputs.trans hFinalInputs, hFinal,
      fun s hs => hFinalKeep s (hKeep s hs), ?_⟩
    intro c hc k hk
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hFinalKeep _ (hProduce k hk)
    · exact hFinalProduce c hc k hk

private theorem length_filter_add_complement {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (not ∘ p)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, Function.comp_apply] <;> omega

/-- The partition-based scheduler emits a ranked block list using at most one pass per block. -/
theorem emitBlocks_consistent {a : Assembly} {bits blocks : ℕ → Bool}
    (h : a.Consistent bits blocks) (fuel : ℕ) (pending : List Block)
    (hFuel : pending.length ≤ fuel) (rank : Block → ℕ)
    (hSchedule : a.Schedulable pending rank)
    (hFits : ∀ b ∈ pending, b.controlFits a.programWidth)
    (hEq : ∀ b ∈ pending, b.Equations a.programWidth bits blocks) :
    ∃ final, emitBlocks fuel pending a = some final ∧ a.sameInputs final ∧
      Nonempty (final.Consistent bits blocks) ∧
      (∀ s, (a.lookup s).isSome → (final.lookup s).isSome) ∧
      ∀ b ∈ pending, ∀ k, b.produces k → (final.lookup (.block k)).isSome := by
  induction fuel generalizing pending a with
  | zero =>
    have hn : pending = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hFuel)
    subst pending
    exact ⟨a, rfl, ⟨rfl, rfl⟩, ⟨h⟩, fun _ h' => h', fun _ h' => by cases h'⟩
  | succ fuel ih =>
    cases pending with
    | nil =>
      exact ⟨a, rfl, ⟨rfl, rfl⟩, ⟨h⟩, fun _ h' => h', fun _ h' => by cases h'⟩
    | cons b rest =>
      let pending := b :: rest
      let parts := pending.partition (Block.ready a)
      have hReady : ∀ c, c ∈ parts.1 ↔ c ∈ pending ∧ c.ready a := by
        intro c
        simp [parts, List.partition_eq_filter_filter]
      have hWaiting : ∀ c, c ∈ parts.2 ↔ c ∈ pending ∧ ¬ c.ready a := by
        intro c
        simp [parts, List.partition_eq_filter_filter]
      have hNonempty : parts.1 ≠ [] := by
        obtain ⟨c, hc, hcr⟩ := hSchedule.exists_ready (List.cons_ne_nil _ _)
        have hIn := (hReady c).mpr ⟨hc, hcr⟩
        exact fun he => by simp [he] at hIn
      have hSome : parts.1.isEmpty = false := by
        simpa only [List.isEmpty_eq_false_iff] using hNonempty
      obtain ⟨next, hReadyEmit, hInputs, ⟨hNext⟩, hKeep, hProduce⟩ :=
        emitReady_consistent h parts.1 (fun c hc => ((hReady c).mp hc).2)
          (fun c hc => hFits c ((hReady c).mp hc).1)
          (fun c hc => hEq c ((hReady c).mp hc).1)
      have hWaitingLen : parts.2.length ≤ fuel := by
        have hLen : parts.1.length + parts.2.length = pending.length := by
          simpa only [parts, List.partition_eq_filter_filter] using
            length_filter_add_complement (Block.ready a) pending
        have hPos : 0 < parts.1.length := List.length_pos_iff.mpr hNonempty
        change pending.length ≤ fuel + 1 at hFuel
        omega
      have hWaitingSchedule : next.Schedulable parts.2 rank := by
        intro c hc s hs
        rcases hSchedule c ((hWaiting c).mp hc).1 s hs with hav | ⟨d, hd, k, rfl, hp, hr⟩
        · exact .inl (hKeep s hav)
        · by_cases hdReady : d.ready a
          · exact .inl (hProduce d ((hReady d).mpr ⟨hd, hdReady⟩) k hp)
          · exact .inr ⟨d, (hWaiting d).mpr ⟨hd, hdReady⟩, k, rfl, hp, hr⟩
      have hWaitingFits (c : Block) (hc : c ∈ parts.2) : c.controlFits next.programWidth :=
        hInputs.1 ▸ hFits c ((hWaiting c).mp hc).1
      have hWaitingEq (c : Block) (hc : c ∈ parts.2) : c.Equations next.programWidth bits blocks :=
        hInputs.1 ▸ hEq c ((hWaiting c).mp hc).1
      obtain ⟨final, hWaitingEmit, hFinalInputs, hFinal, hFinalKeep, hFinalProduce⟩ :=
        ih hNext parts.2 hWaitingLen hWaitingSchedule hWaitingFits hWaitingEq
      refine ⟨final, ?_, hInputs.trans hFinalInputs, hFinal, fun s hs => hFinalKeep s (hKeep s hs), ?_⟩
      · change (if parts.1.isEmpty then none else
          (parts.1.foldlM Block.emit a).bind (emitBlocks fuel parts.2)) = some final
        simp [hSome, hReadyEmit, hWaitingEmit]
      · intro c hc k hk
        by_cases hcr : c.ready a
        · exact hFinalKeep _ (hProduce c ((hReady c).mpr ⟨hc, hcr⟩) k hk)
        · exact hFinalProduce c ((hWaiting c).mpr ⟨hc, hcr⟩) k hk

/-- The signal which carries the assigned value of a site of the evaluator. -/
def evaluatorSource (depth n site : ℕ) : Signal :=
  if site < n then .input site else blockOutput (routerControlWidth depth + 4 * site)

/-- The router and site tables supplied to the evaluator's assembler. -/
def evaluatorBlocks (depth n : ℕ) : List Block :=
  routerBlocks (depth + 1) 0 (benesSwitchCount (depth + 1)) false
      (evaluatorSource depth n ∘ (· / 2)) ++
    (List.range' n (2 ^ depth - n)).map fun site =>
      Block.mk .table (routerControlWidth depth + 4 * site)
        (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site))
        (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site + 1))

private theorem mapM_range'_ofFn {α : Type} (f : ℕ → Option α) (start count : ℕ)
    (v : Fin count → α) (h : ∀ i : Fin count, f (start + i.val) = some (v i)) :
    (List.range' start count).mapM f = some (List.ofFn v) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.ofFn_succ, List.mapM_cons]
    have hHead := h 0
    simp only [Fin.val_zero, Nat.add_zero] at hHead
    rw [hHead]
    have hTail (i : Fin count) : f (start + 1 + i.val) = some (v i.succ) := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h i.succ
    rw [ih (start + 1) (v ∘ Fin.succ) hTail]
    rfl

private theorem ofCode_mapInputs_cast {w w' o : ℕ} (hw : w = w') {C : def_circuit w o}
    {code : List (Boolean.Op × List ℕ) × List ℕ} (h : Circuit.ofCode w o code = some C) :
    Circuit.ofCode w' o code = some (C.mapInputs (Fin.cast hw)) := by
  subst w'
  simpa using h

/-- Any solution to a schedulable evaluator's Boolean block equations gives its output bits. -/
theorem evaluatorAtDepth_of_equations {depth n o : ℕ} (hPorts : n + o ≤ 2 ^ depth)
    (bits blocks : ℕ → Bool) (rank : Block → ℕ)
    (hSchedule : (Assembly.start (programWidthAtDepth depth) n).Schedulable
      (evaluatorBlocks depth n) rank)
    (hFits : ∀ b ∈ evaluatorBlocks depth n, b.controlFits (programWidthAtDepth depth))
    (hEq : ∀ b ∈ evaluatorBlocks depth n, b.Equations (programWidthAtDepth depth) bits blocks) :
    ∃ C, evaluatorAtDepth depth n o = some C ∧
      ∀ j : Fin o, evalCircuit C (fun i => bits i.val) j =
        (evaluatorSource depth n (2 ^ depth - o + j.val)).value
          (programWidthAtDepth depth) bits blocks := by
  let start := Assembly.start (programWidthAtDepth depth) n
  let bs := evaluatorBlocks depth n
  obtain ⟨final, hEmit, hInputs, ⟨hFinal⟩, _, hProduces⟩ :=
    emitBlocks_consistent (Assembly.Consistent.start _ _ bits blocks)
      bs.length bs le_rfl rank hSchedule hFits hEq
  have hOut (j : Fin o) :
      (final.lookup (evaluatorSource depth n (2 ^ depth - o + j.val))).isSome := by
    let site := 2 ^ depth - o + j.val
    have hj := j.isLt
    have hSiteLower : n ≤ site := by dsimp [site]; omega
    have hSiteUpper : site < 2 ^ depth := by dsimp [site]; omega
    let b := Block.mk .table (routerControlWidth depth + 4 * site)
      (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site))
      (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site + 1))
    have hMem : b ∈ bs := by
      apply List.mem_append_right
      apply List.mem_map_of_mem
      exact List.mem_range'.mpr ⟨site - n, by omega, by omega⟩
    have hProduced := hProduces b hMem (2 * b.control) (.inl rfl)
    change (final.lookup (evaluatorSource depth n site)).isSome
    simpa [evaluatorSource, Nat.not_lt.mpr hSiteLower, b, blockOutput] using hProduced
  let outputs : Fin o → ℕ :=
    fun j => (final.lookup (evaluatorSource depth n (2 ^ depth - o + j.val))).get (hOut j)
  have hLookup (j : Fin o) :
      final.lookup (evaluatorSource depth n (2 ^ depth - o + j.val)) = some (outputs j) :=
    (Option.some_get (hOut j)).symm
  have hOutputBound (j : Fin o) : outputs j < final.zeroWire + final.gates.size :=
    (hFinal.lookup (hLookup j)).1
  obtain ⟨C, hCode, hValue⟩ := hFinal.code.ofCode outputs hOutputBound
  have hWidth : final.zeroWire = programWidthAtDepth depth + n := hInputs.zeroWire.symm
  have hProgramWidth : final.programWidth = programWidthAtDepth depth := hInputs.1.symm
  refine ⟨C.mapInputs (Fin.cast hWidth), ?_, ?_⟩
  · unfold evaluatorAtDepth
    simp only [Nat.not_lt.mpr hPorts, ite_false]
    change (emitBlocks bs.length bs start).bind (fun final =>
      ((List.range' (2 ^ depth - o) o).mapM
        (fun site => final.lookup (evaluatorSource depth n site))).bind
          (fun outputs => Circuit.ofCode (σ := Boolean.signature) (programWidthAtDepth depth + n) o
            (final.gates.toList, outputs))) = _
    rw [hEmit, Option.bind_some, mapM_range'_ofFn _ _ _ outputs hLookup, Option.bind_some]
    exact ofCode_mapInputs_cast hWidth hCode
  · intro j
    simp only [evalCircuit, Circuit.eval_mapInputs, Function.comp_def, Fin.val_cast]
    exact (hValue bits j).trans (by rw [← hProgramWidth]; exact (hFinal.lookup (hLookup j)).2)

end Obfuscation.Universal

end
