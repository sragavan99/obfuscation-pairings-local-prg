module

public import Obfuscation.Lib.Univ.EvaluatorSchedule
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)

def Block.valueAt (b : Block) (width : ℕ) (bits previous : ℕ → Bool) (key : ℕ) : Bool :=
  let x := b.first.value width bits previous
  let y := b.second.value width bits previous
  match b.kind with
  | .switch => evalCircuit benesSwitch ![x, y, bits b.control] ⟨key % 2, Nat.mod_lt _ (by decide)⟩
  | .bypass => if bits b.control then y else x
  | .table => bits (b.control + (if x then 1 else 0) + (if y then 2 else 0))

theorem Block.equations_iff_valueAt {b : Block} {width : ℕ} {bits blocks : ℕ → Bool} :
    b.Equations width bits blocks ↔ ∀ key, b.produces key → blocks key = b.valueAt width bits blocks key := by
  cases hk : b.kind
  · simp only [Block.Equations, Block.produces, Block.valueAt, hk, true_and]
    refine ⟨?_, ?_⟩
    · intro h key hk
      rcases hk with rfl | rfl
      · have h0 : (⟨2 * b.control % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
          Fin.ext (by simp)
        rw [h0]
        simpa only [Fin.val_zero, Nat.add_zero] using h 0
      · have h1 : (⟨(2 * b.control + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 :=
          Fin.ext (by change (2 * b.control + 1) % 2 = 1; omega)
        rw [h1]
        exact h 1
    · intro h a
      have ha : a.val < 2 := a.isLt
      have hkey : 2 * b.control + a.val = 2 * b.control ∨
          2 * b.control + a.val = 2 * b.control + 1 := by omega
      have he : (⟨(2 * b.control + a.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = a :=
        Fin.ext (by change (2 * b.control + a.val) % 2 = a.val; omega)
      simpa only [he] using h _ hkey
  · simp only [Block.Equations, Block.produces, Block.valueAt, hk, false_and, or_false,
      forall_eq]
  · simp only [Block.Equations, Block.produces, Block.valueAt, hk, false_and, or_false,
      forall_eq]

theorem Block.valueAt_congr {b : Block} {width : ℕ} {bits previous current : ℕ → Bool} {key : ℕ}
    (h : ∀ s, s = b.first ∨ s = b.second →
      s.value width bits previous = s.value width bits current) :
    b.valueAt width bits previous key = b.valueAt width bits current key := by
  unfold Block.valueAt
  rw [h b.first (.inl rfl), h b.second (.inr rfl)]

def UniqueProducers (bs : List Block) : Prop :=
  ∀ a ∈ bs, ∀ b ∈ bs, ∀ key, a.produces key → b.produces key → a = b

private noncomputable def updateBlocks (bs : List Block) (width : ℕ) (bits previous : ℕ → Bool)
    (key : ℕ) : Bool := by
  classical
  exact if h : ∃ b ∈ bs, b.produces key then
    (Classical.choose h).valueAt width bits previous key else false

private theorem updateBlocks_valueAt {bs : List Block} {b : Block} {width : ℕ} {bits previous : ℕ → Bool}
    {key : ℕ} (hUnique : UniqueProducers bs) (hb : b ∈ bs) (hk : b.produces key) :
    updateBlocks bs width bits previous key = b.valueAt width bits previous key := by
  classical
  have h : ∃ b ∈ bs, b.produces key := ⟨b, hb, hk⟩
  rw [updateBlocks, dite_eq_left h]
  obtain ⟨hm, kp⟩ := Classical.choose_spec h
  rw [hUnique _ hm b hb key kp hk]

private theorem start_lookup_not_block (w n i : ℕ) :
    (Assembly.start w n).lookup (.block i) = none := by
  simp [Assembly.lookup, Assembly.start, Array.getElem?_replicate]
  split <;> rfl

private theorem Signal.value_eq_of_start_lookup {w n : ℕ} {s : Signal} {bits a b : ℕ → Bool}
    (h : ((Assembly.start w n).lookup s).isSome) :
    s.value w bits a = s.value w bits b := by
  cases s
  · rfl
  · rfl
  · simp [start_lookup_not_block] at h

private noncomputable def iteratedBlockValues (bs : List Block) (width : ℕ) (bits : ℕ → Bool)
    (t : ℕ) : ℕ → Bool := (updateBlocks bs width bits)^[t] (fun _ => false)

private theorem iteratedBlockValues_succ {bs : List Block} {width : ℕ} {bits : ℕ → Bool} (t : ℕ) :
    iteratedBlockValues bs width bits (t + 1) =
      updateBlocks bs width bits (iteratedBlockValues bs width bits t) := by
  exact Function.iterate_succ_apply' _ _ _

private theorem iteratedBlockValues_stable {bs : List Block} {width n : ℕ} {bits : ℕ → Bool}
    (hUnique : UniqueProducers bs) {rank : Block → ℕ} (hSched : (Assembly.start width n).Schedulable bs rank)
    (b : Block) (hb : b ∈ bs) (key : ℕ) (hk : b.produces key) {t u : ℕ}
    (ht : rank b < t) (hu : rank b < u) :
    iteratedBlockValues bs width bits t key = iteratedBlockValues bs width bits u key := by
  generalize he : rank b = r at ht hu
  induction r using Nat.strong_induction_on generalizing b key t u with
  | ind r ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rw [iteratedBlockValues_succ, iteratedBlockValues_succ,
      updateBlocks_valueAt hUnique hb hk, updateBlocks_valueAt hUnique hb hk]
    apply Block.valueAt_congr
    intro s hs
    rcases hSched b hb s hs with hReady | ⟨p, hp, pk, rfl, hpk, hr⟩
    · exact Signal.value_eq_of_start_lookup hReady
    · exact ih (rank p) (by omega) p hp pk hpk rfl (by omega) (by omega)

/-- Every bit assignment to a ranked block list extends to a solution of the block equations. -/
theorem solveBlockEquations {bs : List Block} {width n : ℕ}
    (hUnique : UniqueProducers bs) {rank : Block → ℕ} (hSched : (Assembly.start width n).Schedulable bs rank)
    (bits : ℕ → Bool) :
    ∃ values : ℕ → Bool, ∀ b ∈ bs, b.Equations width bits values := by
  let bound := (bs.map rank).sum + 1
  let values := iteratedBlockValues bs width bits bound
  refine ⟨values, ?_⟩
  intro b hb
  apply Block.equations_iff_valueAt.mpr
  intro key hk
  have hRank : rank b < bound := by
    have hm := List.mem_map_of_mem (f := rank) hb
    have hsum := List.single_le_sum (fun i _ => Nat.zero_le i) (rank b) hm
    exact Nat.lt_succ_of_le hsum
  change iteratedBlockValues bs width bits bound key = _
  rw [iteratedBlockValues_stable hUnique hSched b hb key hk hRank (by omega : rank b < bound + 1),
    iteratedBlockValues_succ]
  exact updateBlocks_valueAt hUnique hb hk

def firstChildSwitches (k sw : ℕ) : ℕ := sw + 2 ^ k

def secondChildSwitches (k sw : ℕ) : ℕ := firstChildSwitches k sw + benesSwitchCount k

def firstChildBypasses (k bp : ℕ) : ℕ := bp + 2 ^ k

def secondChildBypasses (k bp : ℕ) : ℕ := firstChildBypasses k bp + bypassWidth k

def childRouterSource (k sw arm pair : ℕ) : Signal :=
  blockOutput (sw + reversePort k pair) arm

def routerEntry (k sw bp pair : ℕ) : Block :=
  ⟨.switch, sw + outSwitchOffset k + reversePort k pair,
    routedInput k (firstChildSwitches k sw) (firstChildBypasses k bp) true pair,
    routedInput k (secondChildSwitches k sw) (secondChildBypasses k bp) true pair⟩

def routerExit (k sw : ℕ) (src : ℕ → Signal) (pair : ℕ) : Block :=
  ⟨.switch, sw + reversePort k pair, src (2 * pair), src (2 * pair + 1)⟩

def routerBypass (k sw bp : ℕ) (src : ℕ → Signal) (pair : ℕ) : Block :=
  ⟨.bypass, bp + pair, blockOutput (sw + outSwitchOffset k + reversePort k pair) 1, src (2 * pair)⟩

theorem routerBlocks_step {k : ℕ} (hk : 0 < k) (sw bp : ℕ) (allow : Bool) (src : ℕ → Signal) :
    routerBlocks (k + 1) sw bp allow src =
      (List.range (2 ^ k)).map (routerEntry k sw bp) ++
      (List.range (2 ^ k)).map (routerExit k sw src) ++
      (if allow then (List.range (2 ^ k)).map (routerBypass k sw bp src) else []) ++
      routerBlocks k (firstChildSwitches k sw) (firstChildBypasses k bp) true (childRouterSource k sw 0) ++
      routerBlocks k (secondChildSwitches k sw) (secondChildBypasses k bp) true (childRouterSource k sw 1) := by
  cases k with
  | zero => omega
  | succ k => rw [routerBlocks]; rfl

theorem benesSwitchCount_step {k : ℕ} (hk : 0 < k) :
    benesSwitchCount (k + 1) = 2 ^ k + (benesSwitchCount k + benesSwitchCount k) + 2 ^ k := by
  cases k with
  | zero => omega
  | succ _ => rfl

theorem routerBlocks_control {k sw bp : ℕ} {allow : Bool} {src : ℕ → Signal}
    (hSep : sw + benesSwitchCount k ≤ bp) {b : Block} (hb : b ∈ routerBlocks k sw bp allow src) :
    routerControl k sw bp b.control := by
  let time := fun p : ℕ => (p + 1) * (2 * k + 1)
  have hT : RouterTimes k time time := by
    refine ⟨fun _ _ => le_rfl, ?_, ?_⟩
    · intro p _
      have hm := Nat.mul_le_mul_right (2 * k + 1) (show 1 ≤ p + 1 by omega)
      simp only [Nat.one_mul] at hm
      exact (by omega : k ≤ 2 * k + 1).trans hm
    · intro p _
      change (p + 1) * (2 * k + 1) + 2 * k ≤ ((p + 1) + 1) * (2 * k + 1)
      rw [Nat.add_mul (p + 1) 1, Nat.one_mul]
      omega
  obtain ⟨rank, hRank⟩ := routerTiming k sw bp allow src time time hT hSep
  exact hRank.control b hb

private theorem eq_of_mem_local {k : ℕ} {f : ℕ → Block}
    (hf : ∀ i j, (f i).control = (f j).control → reversePort k i = reversePort k j)
    {a b : Block} (ha : a ∈ (List.range (2 ^ k)).map f) (hb : b ∈ (List.range (2 ^ k)).map f)
    (hEq : a.control = b.control) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  rw [reversePort_inj (List.mem_range.mp hi) (List.mem_range.mp hj) (hf _ _ hEq)]

private theorem eq_of_mem_bypass {k sw bp : ℕ} {src : ℕ → Signal} {a b : Block}
    (ha : a ∈ (List.range (2 ^ k)).map (routerBypass k sw bp src))
    (hb : b ∈ (List.range (2 ^ k)).map (routerBypass k sw bp src))
    (hEq : a.control = b.control) : a = b := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  change bp + i = bp + j at hEq
  rw [Nat.add_left_cancel hEq]

set_option maxHeartbeats 1200000 in
/-- The two child control fields and the two switch layers have distinct addresses. -/
theorem routerBlocks_controls_unique (order sw bp : ℕ) (allow : Bool) (src : ℕ → Signal)
    (hSep : sw + benesSwitchCount order ≤ bp) {a b : Block}
    (ha : a ∈ routerBlocks order sw bp allow src) (hb : b ∈ routerBlocks order sw bp allow src)
    (he : a.control = b.control) : a = b := by
  induction order generalizing sw bp allow src with
  | zero => simp [routerBlocks] at ha
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      cases allow <;> simp [routerBlocks] at ha hb
      exact ha.trans hb.symm
    · have hK : 0 < k := by omega
      have hPow := Nat.two_pow_pos k
      let E := (List.range (2 ^ k)).map (routerEntry k sw bp)
      let X := (List.range (2 ^ k)).map (routerExit k sw src)
      let B := (List.range (2 ^ k)).map (routerBypass k sw bp src)
      let top := routerBlocks k (firstChildSwitches k sw) (firstChildBypasses k bp) true (childRouterSource k sw 0)
      let bot := routerBlocks k (secondChildSwitches k sw) (secondChildBypasses k bp) true (childRouterSource k sw 1)
      have hFull : routerBlocks (k + 1) sw bp allow src =
          E ++ X ++ (if allow then B else []) ++ top ++ bot := routerBlocks_step hK ..
      have hSep' : sw + (2 ^ k + (benesSwitchCount k + benesSwitchCount k) + 2 ^ k) ≤ bp := by
        rwa [← benesSwitchCount_step hK]
      have hFirst : firstChildSwitches k sw + benesSwitchCount k ≤ firstChildBypasses k bp := by
        unfold firstChildSwitches firstChildBypasses
        omega
      have hSecond : secondChildSwitches k sw + benesSwitchCount k ≤ secondChildBypasses k bp := by
        unfold secondChildSwitches secondChildBypasses firstChildSwitches firstChildBypasses
        omega
      have hPos (c : Block) (hc : c ∈ routerBlocks (k + 1) sw bp allow src) :
          c ∈ E ∨ c ∈ X ∨ c ∈ B ∨ c ∈ top ∨ c ∈ bot := by
        rw [hFull] at hc
        simp only [List.mem_append] at hc
        rcases hc with (((h | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (by cases allow <;> simp_all)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hE (c : Block) (hc : c ∈ E) :
          sw + outSwitchOffset k ≤ c.control ∧ c.control < sw + outSwitchOffset k + 2 ^ k := by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (reversePort_lt _ _) _⟩
      have hX (c : Block) (hc : c ∈ X) : sw ≤ c.control ∧ c.control < sw + 2 ^ k := by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (reversePort_lt _ _) _⟩
      have hB (c : Block) (hc : c ∈ B) : bp ≤ c.control ∧ c.control < bp + 2 ^ k := by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp hq) _⟩
      have hT (c : Block) (hc : c ∈ top) :
          (sw + 2 ^ k ≤ c.control ∧ c.control < sw + 2 ^ k + benesSwitchCount k) ∨
            (bp + 2 ^ k ≤ c.control ∧ c.control < bp + 2 ^ k + bypassWidth k) :=
        routerBlocks_control hFirst hc
      have hD (c : Block) (hc : c ∈ bot) :
          (sw + 2 ^ k + benesSwitchCount k ≤ c.control ∧
            c.control < sw + 2 ^ k + benesSwitchCount k + benesSwitchCount k) ∨
            (bp + 2 ^ k + bypassWidth k ≤ c.control ∧
            c.control < bp + 2 ^ k + bypassWidth k + bypassWidth k) :=
        routerBlocks_control hSecond hc
      have hE' (u v : Block) (hu : u ∈ E) (hv : v ∈ E) (h : u.control = v.control) : u = v :=
        eq_of_mem_local (fun _ _ h => Nat.add_left_cancel h) hu hv h
      have hX' (u v : Block) (hu : u ∈ X) (hv : v ∈ X) (h : u.control = v.control) : u = v :=
        eq_of_mem_local (fun _ _ h => Nat.add_left_cancel h) hu hv h
      have hOffset : outSwitchOffset k = 2 ^ k + 2 * benesSwitchCount k := rfl
      rcases hPos a ha with H | H | H | H | H <;> rcases hPos b hb with H' | H' | H' | H' | H'
      all_goals first | exact hE' _ _ H H' he | exact hX' _ _ H H' he |
        exact eq_of_mem_bypass H H' he | exact ih _ _ _ _ hFirst H H' |
        exact ih _ _ _ _ hSecond H H' |
        (have A := hE _ H; have B := hX _ H'; omega) |
        (have A := hE _ H; have B := hB _ H'; omega) |
        (have A := hE _ H; have B := hT _ H'; omega) |
        (have A := hE _ H; have B := hD _ H'; omega) |
        (have A := hX _ H; have B := hE _ H'; omega) |
        (have A := hX _ H; have B := hB _ H'; omega) |
        (have A := hX _ H; have B := hT _ H'; omega) |
        (have A := hX _ H; have B := hD _ H'; omega) |
        (have A := hB _ H; have B := hE _ H'; omega) |
        (have A := hB _ H; have B := hX _ H'; omega) |
        (have A := hB _ H; have B := hT _ H'; omega) |
        (have A := hB _ H; have B := hD _ H'; omega) |
        (have A := hT _ H; have B := hE _ H'; omega) |
        (have A := hT _ H; have B := hX _ H'; omega) |
        (have A := hT _ H; have B := hB _ H'; omega) |
        (have A := hT _ H; have B := hD _ H'; omega) |
        (have A := hD _ H; have B := hE _ H'; omega) |
        (have A := hD _ H; have B := hX _ H'; omega) |
        (have A := hD _ H; have B := hB _ H'; omega) |
        (have A := hD _ H; have B := hT _ H'; omega)

private theorem Block.produces_control {b : Block} {key : ℕ} (h : b.produces key) :
    key / 2 = b.control := by
  rcases h with h | ⟨_, h⟩ <;> omega

theorem evaluatorTableBlock_mem {depth n site : ℕ} (hN : n ≤ site) (hU : site < 2 ^ depth) :
    (⟨.table, routerControlWidth depth + 4 * site,
        routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site),
        routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site + 1)⟩ : Block) ∈
      evaluatorBlocks depth n := by
  apply List.mem_append_right
  apply List.mem_map_of_mem
  exact List.mem_range'.mpr ⟨site - n, by omega, by omega⟩

theorem evaluatorBlocks_uniqueProducers (depth n : ℕ) : UniqueProducers (evaluatorBlocks depth n) := by
  let k := depth + 1
  let bp := benesSwitchCount k
  let table := routerControlWidth depth
  let src := evaluatorSource depth n ∘ (· / 2)
  intro a ha b hb key hpa hpb
  have he := (Block.produces_control hpa).symm.trans (Block.produces_control hpb)
  have hSep : 0 + benesSwitchCount k ≤ bp := by simp [bp]
  have hRouter (p : Block) (hp : p ∈ routerBlocks k 0 bp false src) : p.control < table := by
    have h := routerBlocks_control hSep hp
    change 0 ≤ p.control ∧ p.control < 0 + bp ∨ bp ≤ p.control ∧ p.control < bp + bypassWidth k at h
    change p.control < bp + bypassWidth k
    omega
  let t (s : ℕ) : Block :=
    ⟨.table, table + 4 * s, routedInput k 0 bp false (2 * s),
      routedInput k 0 bp false (2 * s + 1)⟩
  change a ∈ routerBlocks k 0 bp false src ++ (List.range' n (2 ^ depth - n)).map t at ha
  change b ∈ routerBlocks k 0 bp false src ++ (List.range' n (2 ^ depth - n)).map t at hb
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact routerBlocks_controls_unique k 0 bp false src hSep ha hb he
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
    have h := hRouter a ha
    change a.control = table + 4 * s at he
    omega
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    have h := hRouter b hb
    change table + 4 * s = b.control at he
    omega
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
    change table + 4 * s = table + 4 * p at he
    rw [show s = p by omega]

theorem evaluatorAtDepth_eval_blocks {depth n o : ℕ} (hPorts : n + o ≤ 2 ^ depth)
    (bits : ℕ → Bool) :
    ∃ (blocks : ℕ → Bool) (C : def_circuit (programWidthAtDepth depth + n) o),
      (∀ b ∈ evaluatorBlocks depth n, b.Equations (programWidthAtDepth depth) bits blocks) ∧
      evaluatorAtDepth depth n o = some C ∧
      ∀ j : Fin o, evalCircuit C (fun i => bits i.val) j =
        (evaluatorSource depth n (2 ^ depth - o + j.val)).value (programWidthAtDepth depth) bits blocks := by
  obtain ⟨rank, hSchedule, hFits⟩ := evaluatorBlocks_schedulable depth n
  obtain ⟨blocks, hEq⟩ := solveBlockEquations (evaluatorBlocks_uniqueProducers depth n) hSchedule bits
  obtain ⟨C, hC, hEval⟩ := evaluatorAtDepth_of_equations hPorts bits blocks rank hSchedule hFits hEq
  exact ⟨blocks, C, hEq, hC, hEval⟩

end Obfuscation.Universal

end
