module

public import Obfuscation.Lib.Univ.RouterTiming
public import Obfuscation.Defs.UnivConstruction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount universalBenesCircuit benesNetwork
  eval_universalBenesCircuit)

private theorem routerBlocks_not_table (order sw bp : ℕ) (allow : Bool) (src : ℕ → Signal)
    (b : Block) (h : b ∈ routerBlocks order sw bp allow src) : b.kind ≠ .table := by
  induction order generalizing sw bp allow src with
  | zero => simp [routerBlocks] at h
  | succ order ih =>
    cases order with
    | zero =>
      cases allow <;> simp [routerBlocks] at h
      subst b
      simp
    | succ k =>
      rw [routerBlocks] at h
      simp only [List.mem_append] at h
      rcases h with (((h | h) | h) | h) | h
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
        rw [← hi]
        exact BlockKind.noConfusion
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
        rw [← hi]
        exact BlockKind.noConfusion
      · cases allow <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
        · contradiction
        · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
          rw [← hi]
          exact BlockKind.noConfusion
      · exact ih _ _ _ _ h
      · exact ih _ _ _ _ h

private def evaluatorTableBlock (depth site : ℕ) : Block :=
  Block.mk .table (routerControlWidth depth + 4 * site)
    (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site))
    (routedInput (depth + 1) 0 (benesSwitchCount (depth + 1)) false (2 * site + 1))

set_option maxHeartbeats 1200000 in
/-- The static evaluator's block list always has a valid topological schedule. -/
theorem evaluatorBlocks_schedulable (depth n : ℕ) :
    ∃ rank, (Assembly.start (programWidthAtDepth depth) n).Schedulable
      (evaluatorBlocks depth n) rank ∧
      ∀ b ∈ evaluatorBlocks depth n, b.controlFits (programWidthAtDepth depth) := by
  let order := depth + 1
  let sites := 2 ^ depth
  let spacing := 2 * order + 2
  let receive := fun p => (p + 1) * spacing
  let send := fun p => receive p + 1
  have hTimes : RouterTimes order receive send := by
    refine ⟨fun _ _ => by dsimp [send]; omega, ?_, ?_⟩
    · intro p _
      have hSpacing : order ≤ spacing := by dsimp [spacing]; omega
      have hMul := Nat.mul_le_mul_right spacing (show 1 ≤ p + 1 by omega)
      simpa [receive] using hSpacing.trans (by simpa using hMul)
    · intro p _
      change receive p + 1 + 2 * order ≤ receive (p + 1)
      have hr : receive (p + 1) = receive p + spacing := by dsimp [receive]; ring
      rw [hr]
      dsimp [spacing]
      omega
  let bypassStart := benesSwitchCount order
  let tableStart := routerControlWidth depth
  let sources := evaluatorSource depth n ∘ (· / 2)
  let router := routerBlocks order 0 bypassStart false sources
  let tables := (List.range' n (sites - n)).map (evaluatorTableBlock depth)
  have hBlocks : evaluatorBlocks depth n = router ++ tables := rfl
  have hWidth : 2 ^ order = sites * 2 := pow_succ _ _
  have hProgWidth : programWidthAtDepth depth = tableStart + 4 * sites := rfl
  have hTableStart : tableStart = bypassStart + bypassWidth order := rfl
  obtain ⟨routerRank, hRouter⟩ :=
    routerTiming order 0 bypassStart false sources receive send hTimes (by simp [bypassStart])
  let rank := fun b : Block =>
    if b.control < tableStart then routerRank b.control
    else receive (2 * ((b.control - tableStart) / 4)) + 1
  have hRouterBound (b : Block) (hb : b ∈ router) : b.control < tableStart := by
    have hx := hRouter.control b hb
    unfold routerControl at hx
    change 0 ≤ b.control ∧ b.control < 0 + bypassStart ∨
      bypassStart ≤ b.control ∧ b.control < bypassStart + bypassWidth order at hx
    omega
  have hRouterRank (b : Block) (hb : b ∈ router) : rank b = routerRank b.control := by
    simp [rank, hRouterBound b hb]
  have hTableRank (p : ℕ) : rank (evaluatorTableBlock depth p) = receive (2 * p) + 1 := by
    change (if tableStart + 4 * p < tableStart then routerRank (tableStart + 4 * p)
      else receive (2 * ((tableStart + 4 * p - tableStart) / 4)) + 1) = _
    rw [ite_eq_right (by omega), show (tableStart + 4 * p - tableStart) / 4 = p by omega]
  have hTableMem (p : ℕ) (hpLower : n ≤ p) (hpUpper : p < sites) :
      evaluatorTableBlock depth p ∈ evaluatorBlocks depth n := by
    rw [hBlocks]
    apply List.mem_append_right
    apply List.mem_map_of_mem
    exact List.mem_range'.mpr ⟨p - n, by omega, by omega⟩
  refine ⟨rank, ?_, ?_⟩
  · intro b hb s hs
    rw [hBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · rcases hRouter.depends b hb s hs with rfl | ⟨q, hq, rfl, ht⟩ | ⟨d, hd, i, rfl, hkey, ht⟩
      · exact .inl rfl
      · let p := q / 2
        by_cases hp : p < n
        · have hh : q / 2 < n := hp
          exact .inl (by simp [sources, evaluatorSource, hh, Assembly.lookup, Assembly.start])
        · have hUpper : p < sites := by dsimp [p]; omega
          have hLower : n ≤ p := Nat.le_of_not_gt hp
          have hMem := hTableMem p hLower hUpper
          let blk := evaluatorTableBlock depth p
          refine .inr ⟨blk, hMem, 2 * blk.control, ?_, .inl rfl, ?_⟩
          · change evaluatorSource depth n p = _
            simp [evaluatorSource, hp, blk, evaluatorTableBlock, blockOutput]
          · rw [hTableRank, hRouterRank b hb]
            have hp₂ : 2 * p ≤ q := by dsimp [p]; omega
            have hm : receive (2 * p) ≤ receive q :=
              Nat.mul_le_mul_right spacing (by omega)
            exact (Nat.add_le_add_right hm 1).trans_lt ht
      · exact .inr ⟨d, by rw [hBlocks]; exact List.mem_append_left _ hd,
          i, rfl, hkey, by rwa [hRouterRank d hd, hRouterRank b hb]⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hp
      let p := n + i
      have hp : p < sites := by dsimp [p]; omega
      have hInput (q : ℕ) (hq : q < 2 ^ order) (hPair : q / 2 = p) :
          let signal := routedInput order 0 bypassStart false q
          ((Assembly.start (programWidthAtDepth depth) n).lookup signal).isSome ∨
            ∃ producer ∈ evaluatorBlocks depth n, ∃ key, signal = .block key ∧
              producer.produces key ∧ rank producer < rank (evaluatorTableBlock depth p) := by
        rcases hRouter.returns q hq with hz | ⟨d, hd, key, hsignal, hkey, ht⟩
        · exact .inl (by rw [hz]; rfl)
        · have hdRouter : d ∈ router := hd
          have hdBlocks : d ∈ evaluatorBlocks depth n := by
            rw [hBlocks]
            exact List.mem_append_left _ hdRouter
          have ht' : routerRank d.control ≤ receive (2 * p) := by
            change routerRank d.control ≤ receive (if false && q.testBit 0 then q else 2 * (q / 2)) at ht
            simpa only [Bool.false_and, Bool.false_eq_true, ite_false, hPair] using ht
          have hLt : rank d < rank (evaluatorTableBlock depth p) := by
            rw [hRouterRank d hdRouter, hTableRank]
            omega
          exact .inr ⟨d, hdBlocks, key, hsignal, hkey, hLt⟩
      have hEven : 2 * p < 2 ^ order := by omega
      have hOdd : 2 * p + 1 < 2 ^ order := by omega
      simp only [Nat.one_mul] at hs ⊢
      change s = (evaluatorTableBlock depth p).first ∨ s = (evaluatorTableBlock depth p).second at hs
      simp only [evaluatorTableBlock] at hs
      rcases hs with rfl | rfl
      · have hThis := hInput (2 * p) hEven (by omega)
        simpa only [Nat.one_mul] using hThis
      · have hThis := hInput (2 * p + 1) hOdd (by omega)
        simpa only [Nat.one_mul] using hThis
  · intro b hb
    rw [hBlocks, List.mem_append] at hb
    rcases hb with hb | hb
    · have hBound := hRouterBound b hb
      have hKind := routerBlocks_not_table order 0 bypassStart false sources b hb
      unfold Block.controlFits
      cases hk : b.kind <;> simp [hk] at hKind ⊢ <;> omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hp
      simp only [Nat.one_mul]
      change tableStart + 4 * (n + i) + 3 < programWidthAtDepth depth
      omega

private theorem eval_benesSwitch_zero (arm : Fin 2) :
    evalCircuit benesSwitch (fun _ => false) arm = false := by
  let x : Fin (2 ^ 1) → Bool := fun _ => false
  let cfg : Fin (benesSwitchCount 1) → Bool := fun _ => false
  have hInputs : (fun _ : Fin 3 => false) = Fin.append x cfg := by
    funext i
    exact Fin.addCases (motive := fun i => false = Fin.append x cfg i)
      (fun j : Fin (2 ^ 1) => (Fin.append_left x cfg j).symm)
      (fun j : Fin (benesSwitchCount 1) => (Fin.append_right x cfg j).symm) i
  rw [hInputs]
  calc
    _ = (universalBenesCircuit 1).eval fullInterpretation (Fin.append x cfg) arm :=
      congrFun (eval_convertB2 _ _) arm
    _ = x (benesNetwork 1 cfg arm) := eval_universalBenesCircuit 1 x cfg arm
    _ = false := rfl

/-- All blocks satisfy their equations when the program, inputs, and block values are zero. -/
theorem block_equations_zero (programWidth : ℕ) (b : Block) :
    b.Equations programWidth (fun _ => false) (fun _ => false) := by
  have hSignal (s : Signal) : s.value programWidth (fun _ => false)
      (fun _ => false) = false := by
    cases s <;> rfl
  unfold Block.Equations
  rw [hSignal, hSignal]
  cases hk : b.kind
  · change ∀ arm : Fin 2, false = evalCircuit benesSwitch ![false, false, false] arm
    intro arm
    have hConst : ![false, false, false] = (fun _ : Fin 3 => false) := by
      funext i
      fin_cases i <;> rfl
    rw [hConst]
    exact (eval_benesSwitch_zero arm).symm
  · rfl
  · rfl

/-- The evaluator's code exists for every admitted shape. Its construction is independent of the bits. -/
theorem evaluatorAtDepth_isSome {depth n o : ℕ} (hPorts : n + o ≤ 2 ^ depth) :
    (evaluatorAtDepth depth n o).isSome := by
  obtain ⟨rank, hSchedule, hFits⟩ := evaluatorBlocks_schedulable depth n
  obtain ⟨C, hc, _⟩ := evaluatorAtDepth_of_equations hPorts (fun _ => false) (fun _ => false)
    rank hSchedule hFits (fun b _ => block_equations_zero _ b)
  simp [hc]

/-- The named raw evaluator uses the assembled circuit at every shape in the theorem. -/
theorem rawEvaluator_assembled {S n o : ℕ} (hPorts : n + o ≤ S) :
    evaluatorAtDepth (bridgeDepth S) n o = some (def_univ_construction S n o).evaluator := by
  have hCap : S ≤ bridgeSiteCount S := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (16 * S)
    change S ≤ 2 ^ Nat.clog 2 (16 * S)
    omega
  obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp
    (evaluatorAtDepth_isSome (depth := bridgeDepth S) (hPorts.trans hCap))
  change evaluatorAtDepth (bridgeDepth S) n o =
    some ((evaluatorAtDepth (bridgeDepth S) n o).getD (zeroCircuit _ _))
  rw [hc]
  rfl

end Obfuscation.Universal

end
