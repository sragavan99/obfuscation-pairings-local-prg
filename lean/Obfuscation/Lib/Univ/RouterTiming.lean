module

public import Obfuscation.Lib.Univ.AssemblySchedule
public import Obfuscation.Lib.Univ.Ports

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)

/-- The disjoint control fields assigned to a subtree by the frozen router. -/
def routerControl (order switches bypasses control : ℕ) : Prop :=
  switches ≤ control ∧ control < switches + benesSwitchCount order ∨
    bypasses ≤ control ∧ control < bypasses + bypassWidth order

/-- An arrival and departure time for every port, with enough room for the child switches. -/
structure RouterTimes (order : ℕ) (receive send : ℕ → ℕ) : Prop where
  receive_le_send : ∀ p < 2 ^ order, receive p ≤ send p
  receive_ge_order : ∀ p < 2 ^ order, order ≤ receive p
  gap : ∀ p, p + 1 < 2 ^ order → send p + 2 * order ≤ receive (p + 1)

private theorem RouterTimes.monotone_receive {order : ℕ} {receive send : ℕ → ℕ}
    (h : RouterTimes order receive send) {p : ℕ} (hp : p + 1 < 2 ^ order) :
    receive p ≤ receive (p + 1) :=
  (h.receive_le_send p (by omega)).trans ((Nat.le_add_right _ _).trans (h.gap p hp))

private def childReceive (receive : ℕ → ℕ) (p : ℕ) : ℕ := receive (2 * p) - 1

private def childSend (send : ℕ → ℕ) (p : ℕ) : ℕ := send (2 * p + 1) + 1

private theorem RouterTimes.child {order : ℕ} {receive send : ℕ → ℕ}
    (h : RouterTimes (order + 1) receive send) :
    RouterTimes order (childReceive receive) (childSend send) := by
  have hm : 2 ^ (order + 1) = 2 ^ order * 2 := pow_succ _ _
  constructor
  · intro p hp
    have pp : 2 * p + 1 < 2 ^ (order + 1) := by omega
    have h₁ := h.monotone_receive pp
    have h₂ := h.receive_le_send _ pp
    dsimp [childReceive, childSend]
    omega
  · intro p hp
    have hp' : 2 * p < 2 ^ (order + 1) := by omega
    have h₁ := h.receive_ge_order _ hp'
    simp only [childReceive]
    omega
  · intro p hp
    have hp' : 2 * p + 1 + 1 < 2 ^ (order + 1) := by omega
    have h₁ := h.gap _ hp'
    dsimp [childReceive, childSend]
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega]
    omega

/-- The timing conditions required of router blocks and the output signals they provide. -/
structure RouterTiming (order switches bypasses : ℕ) (allowBypass : Bool)
    (source : ℕ → Signal) (receive send rank : ℕ → ℕ) : Prop where
  control : ∀ b ∈ routerBlocks order switches bypasses allowBypass source,
    routerControl order switches bypasses b.control
  depends : ∀ b ∈ routerBlocks order switches bypasses allowBypass source,
    ∀ s : Signal, s = b.first ∨ s = b.second →
      s = .zero ∨ (∃ p < 2 ^ order, s = source p ∧ send p < rank b.control) ∨
        ∃ producer ∈ routerBlocks order switches bypasses allowBypass source,
          ∃ k, s = .block k ∧ producer.produces k ∧ rank producer.control < rank b.control
  returns : ∀ p < 2 ^ order,
    let signal := routedInput order switches bypasses allowBypass p
    signal = .zero ∨
      ∃ producer ∈ routerBlocks order switches bypasses allowBypass source,
        ∃ k, signal = .block k ∧ producer.produces k ∧ rank producer.control ≤
          receive (if allowBypass && p.testBit 0 then p else 2 * (p / 2))

theorem RouterTiming.returns_before_receive {order sw bp : ℕ} {allow : Bool}
    {source : ℕ → Signal} {receive send rank : ℕ → ℕ}
    (h : RouterTiming order sw bp allow source receive send rank)
    (times : RouterTimes order receive send) (p : ℕ) (hp : p < 2 ^ order) :
    let signal := routedInput order sw bp allow p
    signal = .zero ∨ ∃ producer ∈ routerBlocks order sw bp allow source,
      ∃ key, signal = .block key ∧ producer.produces key ∧ rank producer.control ≤ receive p := by
  rcases h.returns p hp with hs | ⟨producer, hb, key, hs, hkey, ht⟩
  · exact .inl hs
  · refine .inr ⟨producer, hb, key, hs, hkey, ht.trans ?_⟩
    split
    · exact le_rfl
    · have hPair : p = 2 * (p / 2) ∨ p = 2 * (p / 2) + 1 := by omega
      rcases hPair with hPair | hPair
      · conv_rhs => rw [hPair]
      · have hNext : 2 * (p / 2) + 1 < 2 ^ order := by omega
        exact (times.monotone_receive hNext).trans_eq (congrArg receive hPair.symm)

private theorem producer_switch (b : Block) (hb : b.kind = .switch) {arm : ℕ} (ha : arm < 2) :
    b.produces (2 * b.control + arm) := by
  have h : arm = 0 ∨ arm = 1 := by omega
  rcases h with rfl | rfl <;> simp [Block.produces, hb]

private theorem routed_zero (sw bp p : ℕ) (allow : Bool) (hp : p < 1) :
    routedInput 0 sw bp allow p = .zero := by
  have hp' : p = 0 := by omega
  subst p
  simp [routedInput]

/-- Compute the starting position of either outer switch on a particular adjacent pair. -/
private noncomputable def logicalPair (order offset index : ℕ) : ℕ :=
  if h : index - offset < 2 ^ order then
    ((reversePortEquiv order).symm ⟨index - offset, h⟩).val
  else 0

private theorem logicalPair_rev (order offset p : ℕ) (hp : p < 2 ^ order) :
    logicalPair order offset (offset + reversePort order p) = p := by
  have h : offset + reversePort order p - offset < 2 ^ order := by
    simpa using reversePort_lt order p
  simp only [logicalPair, dite_eq_left h]
  have hx : (⟨offset + reversePort order p - offset, h⟩ : Fin (2 ^ order)) =
      reversePortEquiv order ⟨p, hp⟩ := by
    apply Fin.ext
    simp only [reversePortEquiv_apply, Nat.add_sub_cancel_left]
  rw [hx, Equiv.symm_apply_apply]

private theorem routerControl_left {k sw bp index : ℕ} (h : index < 2 ^ k) :
    routerControl (k + 1) sw bp (sw + index) := by
  cases k with
  | zero => simp [routerControl, benesSwitchCount] at h ⊢; omega
  | succ k =>
    simp only [routerControl, benesSwitchCount]
    exact .inl ⟨Nat.le_add_right _ _, by omega⟩

private theorem routedInput_base (sw bp : ℕ) (allow : Bool) (p : ℕ) (hp : p < 2) :
    routedInput 1 sw bp allow p = if allow ∧ p = 1 then blockOutput bp else .zero := by
  have hp' : p = 0 ∨ p = 1 := by omega
  rcases hp' with rfl | rfl <;> cases allow <;> rfl

private theorem routerTiming_zero (sw bp : ℕ) (allow : Bool) (src : ℕ → Signal)
    (receive send : ℕ → ℕ) : RouterTiming 0 sw bp allow src receive send (fun _ => 0) := by
  constructor
  · intro b hb
    simp [routerBlocks] at hb
  · intro b hb
    simp [routerBlocks] at hb
  · intro p hp
    exact .inl (routed_zero sw bp p allow hp)

private theorem routerTiming_one (sw bp : ℕ) (allow : Bool) (src : ℕ → Signal)
    (receive send : ℕ → ℕ) (h : RouterTimes 1 receive send) :
    RouterTiming 1 sw bp allow src receive send (fun _ => receive 1) := by
  cases allow with
  | false =>
    constructor
    · intro b hb
      simp [routerBlocks] at hb
    · intro b hb
      simp [routerBlocks] at hb
    · intro p hp
      exact .inl (by rw [routedInput_base _ _ _ _ hp]; simp)
  | true =>
    constructor
    · intro b hb
      simp only [routerBlocks, ite_true, List.mem_singleton] at hb
      subst b
      exact .inr ⟨le_rfl, Nat.lt_add_of_pos_right Nat.zero_lt_one⟩
    · intro b hb s hs
      simp only [routerBlocks, ite_true, List.mem_singleton] at hb
      subst b
      rcases hs with rfl | rfl
      · exact .inl rfl
      · have hg := h.gap 0 (by decide)
        simp only [Nat.zero_add] at hg
        exact .inr (.inl ⟨0, by decide, rfl, by omega⟩)
    · intro p hp
      rw [routedInput_base _ _ _ _ hp]
      by_cases hP : p = 1
      · subst p
        exact .inr ⟨⟨.bypass, bp, .zero, src 0⟩, by simp [routerBlocks], 2 * bp,
          by simp [blockOutput], .inl rfl, by simp⟩
      · exact .inl (by simp [hP])

/-- For every depth, the router blocks admit a schedule independent of the program bits. -/
theorem routerTiming (order sw bp : ℕ) (allow : Bool) (src : ℕ → Signal)
    (receive send : ℕ → ℕ) (times : RouterTimes order receive send)
    (hSeparate : sw + benesSwitchCount order ≤ bp) :
    ∃ rank, RouterTiming order sw bp allow src receive send rank := by
  induction order generalizing sw bp allow src receive send with
  | zero => exact ⟨_, routerTiming_zero sw bp allow src receive send⟩
  | succ order ih =>
    cases order with
    | zero => exact ⟨_, routerTiming_one sw bp allow src receive send times⟩
    | succ k =>
      let order := k + 1
      let m := 2 ^ order
      let c := benesSwitchCount order
      let bypassCount := bypassWidth order
      let firstSwitch := sw + m
      let secondSwitch := firstSwitch + c
      let outSwitch := sw + outSwitchOffset order
      let firstBypass := bp + m
      let secondBypass := firstBypass + bypassCount
      let childSource := fun arm pair => blockOutput (sw + reversePort order pair) arm
      let entries := fun p => Block.mk .switch (outSwitch + reversePort order p)
        (routedInput order firstSwitch firstBypass true p)
        (routedInput order secondSwitch secondBypass true p)
      let exits := fun p => Block.mk .switch (sw + reversePort order p) (src (2 * p)) (src (2 * p + 1))
      let locals := fun p => Block.mk .bypass (bp + p)
        (blockOutput (outSwitch + reversePort order p) 1) (src (2 * p))
      let firstBlocks := routerBlocks order firstSwitch firstBypass true (childSource 0)
      let secondBlocks := routerBlocks order secondSwitch secondBypass true (childSource 1)
      let main := routerBlocks (order + 1) sw bp allow src
      have hWidth : 2 ^ (order + 1) = m * 2 := pow_succ _ _
      have hOutPos : outSwitch = sw + (m + 2 * c) := rfl
      have hSwitchWidth : benesSwitchCount (order + 1) = m + (c + c) + m := rfl
      have hBypassWidth : bypassWidth (order + 1) = m + 2 * bypassCount := rfl
      have hMainEnd : sw + (m + (c + c) + m) ≤ bp := by
        rw [← hSwitchWidth]
        exact hSeparate
      have hMain (b : Block) :
          b ∈ main ↔ (∃ p < m, b = entries p) ∨ (∃ p < m, b = exits p) ∨
            (allow = true ∧ ∃ p < m, b = locals p) ∨ b ∈ firstBlocks ∨ b ∈ secondBlocks := by
        dsimp only [main]
        rw [routerBlocks]
        change b ∈ (List.range m).map entries ++ (List.range m).map exits ++
          (if allow then (List.range m).map locals else []) ++ firstBlocks ++ secondBlocks ↔ _
        cases allow <;>
          simp [List.mem_map, eq_comm]
      have hControlFirst : firstSwitch + c ≤ firstBypass := by
        dsimp only [firstSwitch, firstBypass]
        change sw + benesSwitchCount (order + 1) ≤ bp at hSeparate
        omega
      have hControlSecond : secondSwitch + c ≤ secondBypass := by
        dsimp only [secondSwitch, firstSwitch, secondBypass, firstBypass]
        omega
      obtain ⟨firstRank, hFirst⟩ :=
        ih firstSwitch firstBypass true (childSource 0) _ _ times.child hControlFirst
      obtain ⟨secondRank, hSecond⟩ :=
        ih secondSwitch secondBypass true (childSource 1) _ _ times.child hControlSecond
      classical
      let rank := fun index =>
        if routerControl order firstSwitch firstBypass index then firstRank index
        else if routerControl order secondSwitch secondBypass index then secondRank index
        else if index < firstSwitch then send (2 * logicalPair order sw index + 1) + 1
        else if index < bp then receive (2 * logicalPair order outSwitch index)
        else receive (2 * (index - bp) + 1)
      have hRankFirst {index : ℕ} (h : routerControl order firstSwitch firstBypass index) :
          rank index = firstRank index := by simp [rank, h]
      have hRankSecond {index : ℕ} (h : routerControl order secondSwitch secondBypass index) :
          rank index = secondRank index := by
        have hd : ¬ routerControl order firstSwitch firstBypass index := by
          simp only [routerControl, ← show c = benesSwitchCount order from rfl,
            ← show bypassCount = bypassWidth order from rfl] at h ⊢
          dsimp only [secondSwitch, secondBypass] at h
          dsimp only [firstSwitch, firstBypass] at *
          intro hl
          rcases h with h | h <;> rcases hl with hl | hl <;> omega
        simp [rank, h, hd]
      have hRankExit (p : ℕ) (hp : p < m) :
          rank (exits p).control = childSend send p := by
        have hRev : reversePort order p < m := reversePort_lt _ _
        have hNotFirst : ¬ routerControl order firstSwitch firstBypass (sw + reversePort order p) := by
          unfold routerControl
          dsimp only [firstSwitch, firstBypass]
          omega
        have hNotSecond : ¬ routerControl order secondSwitch secondBypass (sw + reversePort order p) := by
          unfold routerControl
          dsimp only [secondSwitch, firstSwitch, secondBypass, firstBypass]
          omega
        have hBelow : sw + reversePort order p < firstSwitch := by dsimp [firstSwitch]; omega
        simp [rank, exits, hNotFirst, hNotSecond, hBelow, logicalPair_rev order sw p hp, childSend]
      have hRankEntry (p : ℕ) (hp : p < m) :
          rank (entries p).control = receive (2 * p) := by
        have hRev : reversePort order p < m := reversePort_lt _ _
        have hb : outSwitch + reversePort order p < bp := by
          change sw + benesSwitchCount (order + 1) ≤ bp at hSeparate
          omega
        have hNotFirst : ¬ routerControl order firstSwitch firstBypass (outSwitch + reversePort order p) := by
          unfold routerControl
          change ¬ (firstSwitch ≤ _ ∧ _ < firstSwitch + c ∨ firstBypass ≤ _ ∧ _ < firstBypass + bypassCount)
          dsimp only [firstSwitch, firstBypass]
          omega
        have hNotSecond : ¬ routerControl order secondSwitch secondBypass (outSwitch + reversePort order p) := by
          unfold routerControl
          change ¬ (secondSwitch ≤ _ ∧ _ < secondSwitch + c ∨ secondBypass ≤ _ ∧ _ < secondBypass + bypassCount)
          dsimp only [secondSwitch, firstSwitch, secondBypass, firstBypass]
          omega
        have hAbove : ¬ outSwitch + reversePort order p < firstSwitch := by dsimp [firstSwitch]; omega
        simp [rank, entries, hNotFirst, hNotSecond, hAbove, hb, logicalPair_rev order outSwitch p hp]
      have hRankLocal (p : ℕ) (hp : p < m) :
          rank (locals p).control = receive (2 * p + 1) := by
        have hNotFirst : ¬ routerControl order firstSwitch firstBypass (bp + p) := by
          unfold routerControl
          change ¬ (firstSwitch ≤ _ ∧ _ < firstSwitch + c ∨ firstBypass ≤ _ ∧ _ < firstBypass + bypassCount)
          dsimp only [firstSwitch, firstBypass]
          omega
        have hNotSecond : ¬ routerControl order secondSwitch secondBypass (bp + p) := by
          unfold routerControl
          change ¬ (secondSwitch ≤ _ ∧ _ < secondSwitch + c ∨ secondBypass ≤ _ ∧ _ < secondBypass + bypassCount)
          dsimp only [secondSwitch, firstSwitch, secondBypass, firstBypass]
          omega
        have hAbove : ¬ bp + p < firstSwitch := by dsimp [firstSwitch]; omega
        have hAboveBypass : ¬ bp + p < bp := by omega
        simp [rank, locals, hNotFirst, hNotSecond, hAbove, hAboveBypass]
      let dependency := fun (b : Block) (s : Signal) =>
        s = .zero ∨ (∃ p < 2 ^ (order + 1), s = src p ∧ send p < rank b.control) ∨
          ∃ producer ∈ main, ∃ key, s = .block key ∧ producer.produces key ∧
            rank producer.control < rank b.control
      have hLiftChild (arm childSwitch childBypass : ℕ) (hArm : arm < 2)
          (localRank : ℕ → ℕ)
          (hChild : RouterTiming order childSwitch childBypass true (childSource arm)
            (childReceive receive) (childSend send) localRank)
          (hRank : ∀ index, routerControl order childSwitch childBypass index →
            rank index = localRank index)
          (hChildMem : ∀ b ∈ routerBlocks order childSwitch childBypass true (childSource arm), b ∈ main)
          (b : Block) (hb : b ∈ routerBlocks order childSwitch childBypass true (childSource arm))
          (s : Signal) (hs : s = b.first ∨ s = b.second) : dependency b s := by
        have hbrank := hRank _ (hChild.control b hb)
        rcases hChild.depends b hb s hs with hs | ⟨p, hp, hs, hlt⟩ | ⟨d, hd, key, hs, hdkey, hlt⟩
        · exact .inl hs
        · have hExit : exits p ∈ main := (hMain _).mpr (.inr (.inl ⟨p, hp, rfl⟩))
          have hKey : (exits p).produces (2 * (exits p).control + arm) :=
            producer_switch _ rfl hArm
          have hExitRank := hRankExit p hp
          exact .inr (.inr ⟨exits p, hExit, _, hs, hKey, by rwa [hExitRank, hbrank]⟩)
        · have hdrank := hRank _ (hChild.control d hd)
          exact .inr (.inr ⟨d, hChildMem d hd, key, hs, hdkey, by rwa [hdrank, hbrank]⟩)
      have hEntryChild (arm childSwitch childBypass : ℕ)
          (localRank : ℕ → ℕ)
          (hChild : RouterTiming order childSwitch childBypass true (childSource arm)
            (childReceive receive) (childSend send) localRank)
          (hRank : ∀ index, routerControl order childSwitch childBypass index →
            rank index = localRank index)
          (hChildMem : ∀ b ∈ routerBlocks order childSwitch childBypass true (childSource arm), b ∈ main)
          (p : ℕ) (hp : p < m) :
          dependency (entries p) (routedInput order childSwitch childBypass true p) := by
        rcases hChild.returns_before_receive times.child p hp with hs | ⟨d, hd, key, hs, hkey, ht⟩
        · exact .inl hs
        · have hdRank := hRank _ (hChild.control d hd)
          have hEntryRank := hRankEntry p hp
          have hp' : 2 * p < 2 ^ (order + 1) := by omega
          have hRecv := times.receive_ge_order (2 * p) hp'
          change localRank d.control ≤ receive (2 * p) - 1 at ht
          exact .inr (.inr ⟨d, hChildMem d hd, key, hs, hkey, by rw [hdRank, hEntryRank]; omega⟩)
      have hFirstMem : ∀ b ∈ firstBlocks, b ∈ main :=
        fun b hb => (hMain b).mpr (.inr (.inr (.inr (.inl hb))))
      have hSecondMem : ∀ b ∈ secondBlocks, b ∈ main :=
        fun b hb => (hMain b).mpr (.inr (.inr (.inr (.inr hb))))
      refine ⟨rank, ?_⟩
      change RouterTiming (order + 1) sw bp allow src receive send rank
      constructor
      · intro b hb
        rcases (hMain b).mp hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨_, p, hp, rfl⟩ | hb | hb
        · have hRev : reversePort order p < m := reversePort_lt _ _
          unfold routerControl
          left
          change sw ≤ outSwitch + _ ∧ outSwitch + _ < sw + benesSwitchCount (order + 1)
          omega
        · have hRev : reversePort order p < m := reversePort_lt _ _
          unfold routerControl
          left
          change sw ≤ sw + _ ∧ sw + _ < sw + benesSwitchCount (order + 1)
          omega
        · unfold routerControl
          right
          change bp ≤ bp + p ∧ bp + p < bp + bypassWidth (order + 1)
          omega
        · have h := hFirst.control b hb
          unfold routerControl at h ⊢
          change (firstSwitch ≤ _ ∧ _ < firstSwitch + c ∨ firstBypass ≤ _ ∧ _ < firstBypass + bypassCount) at h
          dsimp only [firstSwitch, firstBypass] at h
          rcases h with h | h
          · exact .inl (by omega)
          · exact .inr (by omega)
        · have h := hSecond.control b hb
          unfold routerControl at h ⊢
          change (secondSwitch ≤ _ ∧ _ < secondSwitch + c ∨ secondBypass ≤ _ ∧ _ < secondBypass + bypassCount) at h
          dsimp only [secondSwitch, firstSwitch, secondBypass, firstBypass] at h
          rcases h with h | h
          · exact .inl (by omega)
          · exact .inr (by omega)
      · intro b hb s hs
        change dependency b s
        rcases (hMain b).mp hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨ha, p, hp, rfl⟩ | hb | hb
        · rcases hs with rfl | rfl
          · exact hEntryChild 0 firstSwitch firstBypass firstRank hFirst (fun _ => hRankFirst)
              hFirstMem p hp
          · exact hEntryChild 1 secondSwitch secondBypass secondRank hSecond (fun _ => hRankSecond)
              hSecondMem p hp
        · have hp₁ : 2 * p + 1 < 2 ^ (order + 1) := by omega
          have hp₀ : 2 * p < 2 ^ (order + 1) := by omega
          have hr := hRankExit p hp
          rcases hs with rfl | rfl
          · have hgap := times.gap (2 * p) hp₁
            have hsnd := times.receive_le_send (2 * p + 1) hp₁
            exact .inr (.inl ⟨2 * p, hp₀, rfl, by rw [hr]; unfold childSend; omega⟩)
          · exact .inr (.inl ⟨2 * p + 1, hp₁, rfl, by rw [hr]; unfold childSend; omega⟩)
        · have hp₁ : 2 * p + 1 < 2 ^ (order + 1) := by omega
          have hp₀ : 2 * p < 2 ^ (order + 1) := by omega
          have hr := hRankLocal p hp
          have hg := times.gap (2 * p) hp₁
          have hl := times.receive_le_send (2 * p) hp₀
          rcases hs with rfl | rfl
          · have he : entries p ∈ main := (hMain _).mpr (.inl ⟨p, hp, rfl⟩)
            have hKey : (entries p).produces (2 * (entries p).control + 1) :=
              producer_switch _ rfl (by decide)
            exact .inr (.inr ⟨entries p, he, _, rfl, hKey, by rw [hr, hRankEntry p hp]; omega⟩)
          · exact .inr (.inl ⟨2 * p, hp₀, rfl, by rw [hr]; omega⟩)
        · exact hLiftChild 0 firstSwitch firstBypass (by decide) firstRank hFirst
            (fun _ => hRankFirst) hFirstMem b hb s hs
        · exact hLiftChild 1 secondSwitch secondBypass (by decide) secondRank hSecond
            (fun _ => hRankSecond) hSecondMem b hb s hs
      · intro p hp
        let pair := p / 2
        have hPair : pair < m := by dsimp [pair]; omega
        dsimp only [routedInput]
        by_cases hbypass : allow && p.testBit 0
        · simp only [hbypass, ite_true]
          have hAllow := (Bool.and_eq_true_iff.mp hbypass).1
          have hOdd := Nat.mod_two_eq_one_iff_testBit_zero.mpr (Bool.and_eq_true_iff.mp hbypass).2
          have hP : p = 2 * pair + 1 := by dsimp [pair]; omega
          have hB : locals pair ∈ main := (hMain _).mpr (.inr (.inr (.inl ⟨hAllow, pair, hPair, rfl⟩)))
          exact .inr ⟨locals pair, hB, 2 * (bp + pair),
            by simp [blockOutput, pair], .inl rfl, by rw [hRankLocal pair hPair, ← hP]⟩
        · simp only [hbypass]
          have hB : entries pair ∈ main := (hMain _).mpr (.inl ⟨pair, hPair, rfl⟩)
          have hArm : p % 2 < 2 := Nat.mod_lt _ (by decide)
          refine .inr ⟨entries pair, hB, 2 * (entries pair).control + p % 2, rfl,
            producer_switch _ rfl hArm, ?_⟩
          rw [hRankEntry pair hPair]
          exact le_rfl

end Obfuscation.Universal

end
