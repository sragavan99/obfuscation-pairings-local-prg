module

public import Obfuscation.Lib.Univ.CompletionCircuit
public import Obfuscation.Statements.thm_univ
import Mathlib.Data.List.GetD

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)

private theorem tableRead_perm {width order : ℕ} (π : Equiv.Perm (Fin (2 ^ order))) :
    RegisterPermTable.ofTable (width := width) (permTable π) =
      (fun j => BitVec.ofNat width (π j).val, fun j => BitVec.ofNat width (π.symm j).val) := by
  have hGet (a : Fin (2 ^ order) → ℕ) (j : Fin (2 ^ order)) :
      (List.ofFn a).getD j.val 0 = a j := by
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  apply Prod.ext <;> funext j <;> simp only [RegisterPermTable.ofTable, permTable, hGet]

theorem RegisterPermTable.complete_represents {order count width : ℕ}
    (data : RegisterRouteData order count width) (hFit : 2 ^ order < 2 ^ width)
    (hWidth : 0 < width) {ds : Array WireDemand} {π : Equiv.Perm (Fin (2 ^ order))}
    (hData : data.demands = ds.toList.map WireDemand.asData)
    (hComplete : completePermutation order ds = some π) :
    (complete data).Represents π ds := by
  have h := complete_value data hFit hWidth
  rw [hData, completeTable_eq hComplete, tableRead_perm] at h
  exact ⟨congrFun h.1, congrFun h.2, hData⟩

def compilerRegisterWidth (S n o : ℕ) : ℕ :=
  32 + 8 * (Nat.log2 (S + n + o + 2) + 1)

def compilerRegisterBudget (S n o : ℕ) : ℕ := 2 ^ 40 * (S + n + o + 2) ^ 12

def compilerRegisterInput (width : ℕ) {m : ℕ} (x : def_bits m) : Fin m → Register width :=
  fun i => registerBit width (x i)

private theorem registerBit_lsb {width : ℕ} (hWidth : 0 < width) (b : Bool) :
    (registerBit width b).getLsbD 0 = b := by
  cases b <;> simp [registerBit, hWidth]

private theorem getD_bitsOfArray {width : ℕ} (hWidth : 0 < width) (a : Array Bool) (i : ℕ) :
    ((a.toList.map (registerBit width)).getD i 0).getLsbD 0 = a[i]?.getD false := by
  by_cases hi : i < a.size
  · have hList : i < a.toList.length := by simpa using hi
    have hMap : i < (a.toList.map (registerBit width)).length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hMap, List.getElem_map, Array.getElem_toList,
      registerBit_lsb hWidth, Array.getElem?_eq_getElem hi]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi),
      Array.getElem?_eq_none (Nat.le_of_not_gt hi)]
    simp

/-- Glue a bounded decoder and normalizer to exact completion, recursive routing, and padding. -/
theorem compilerCircuit_of_normalizer {S n o width count budget : ℕ} (positive : 0 < S)
    (hBits : RouteBitLaw) (hStrip : RouteStrippingLaw) (hWidth : 0 < width)
    (hFit : 2 ^ (bridgeDepth S + 1) < 2 ^ width) (cap : ℕ)
    (hCap : 2 ^ (bridgeDepth S + 1) ≤ cap) (hCount : count ≤ cap)
    (data : (Fin (codeLength S n o) → Register width) → RegisterRouteData (bridgeDepth S + 1) count width)
    (tables : (Fin (codeLength S n o) → Register width) → List (Register width))
    (hSynth : RegisterSynthesis (inputs (codeLength S n o))
      (routerFields data ∪ listRegisterWires tables) budget)
    (hSpec : ∀ (C : BoundedCircuit S n o) (z : NormalizedCircuit),
      normalizeCircuit (bridgeSiteCount S) C.val = some z →
      let x := compilerRegisterInput width (def_code C)
      (data x).demands = z.wires.toList.map WireDemand.asData ∧
        tables x = z.tables.toList.map (registerBit width)) :
    ∃ comp : def_circuit (codeLength S n o) (bridgePaddedProgramWidth S),
      comp.size ≤ (1 + budget + RegisterPermTable.completionCost (2 ^ (bridgeDepth S + 1)) count +
        (2 ^ (bridgeDepth S + 1) - 1) * routeNodeBudget cap) * bitBlastCost width + 1 ∧
      ∀ C : BoundedCircuit S n o, evalCircuit comp (def_code C) = (paddedUniversal S n o positive).program C := by
  let d := bridgeDepth S + 1
  let R := Fin (codeLength S n o) → Register width
  let completed (x : R) := RegisterPermTable.complete (data x)
  let zero : RegisterFn (codeLength S n o) width := fun _ => 0
  let s := inputs (codeLength S n o) ∪ {zero}
  let init := routerFields data ∪ listRegisterWires tables
  let T := routerFields completed
  let U := routerControlsWires d completed
  let hConst : RegisterSynthesis (inputs (codeLength S n o)) {zero} 1 := RegisterSynthesis.const 0
  have hInit : RegisterSynthesis s init budget :=
    hSynth.mono Set.subset_union_left Set.Subset.rfl le_rfl
  have hComplete : RegisterSynthesis (s ∪ init) T (RegisterPermTable.completionCost (2 ^ d) count) :=
    RegisterPermTable.complete_synthesis (s := s ∪ init) hWidth (Or.inl (Or.inr rfl)) data
      (fun _ h => Or.inr (Or.inl h))
  have hRoute : RegisterSynthesis (s ∪ (init ∪ T)) U ((2 ^ d - 1) * routeNodeBudget cap) :=
    routerControls_synthesis cap d hCap hCount hFit.le hWidth completed (s := s ∪ (init ∪ T))
      (fun _ h => Or.inr (Or.inr h)) (Or.inl (Or.inr rfl))
  let outputs (j : Fin (bridgePaddedProgramWidth S)) (x : R) : Register width :=
    if j.val < benesSwitchCount d then ((completed x).controls d).1.getD j.val 0
    else if j.val < benesSwitchCount d + bypassWidth d then
      ((completed x).controls d).2.getD (j.val - benesSwitchCount d) 0
    else if j.val < bridgeProgramWidth S then tables x |>.getD (j.val - routerControlWidth (bridgeDepth S)) 0
    else 0
  have hSelect : Set.range outputs ⊆ s ∪ ((init ∪ T) ∪ U) := by
    rintro _ ⟨j, rfl⟩
    unfold outputs
    split
    · exact Or.inr (Or.inr (Or.inl ⟨j.val, rfl⟩))
    split
    · exact Or.inr (Or.inr (Or.inr ⟨j.val - benesSwitchCount d, rfl⟩))
    split
    · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨j.val - routerControlWidth (bridgeDepth S), rfl⟩)))
    · exact Or.inl (Or.inr rfl)
  have hRun := hConst.trans ((((hInit.comp hComplete).comp hRoute).trans (Synthesis.of_subset hSelect)))
  obtain ⟨comp, hSize, hEval⟩ := registerSynthesis_boolCircuit hWidth outputs hRun
  refine ⟨comp, hSize.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by dsimp only [d]; omega))), ?_⟩
  intro C
  have hS := Nat.le_pow_clog (by decide : 1 < 2) (16 * S)
  have hCapS : circuitSize C.val ≤ 2 ^ bridgeDepth S :=
    C.property.trans ((show S ≤ 16 * S by omega).trans hS)
  obtain ⟨z, hz, hzSize⟩ := normalizeCircuit_some C.val hCapS
  have hValid := normalizeCircuit_validDemands C.val hCapS hz
  obtain ⟨π, hPerm, _⟩ := completePermutation_spec hValid
  obtain ⟨sw, bp, hRouter, hSwLen, hBpLen⟩ := routeForward_length hStrip d π z.wires
  have hRouterProgram : routerProgram (bridgeDepth S) z.wires = some (sw ++ bp) := by
    simp [routerProgram, hValid, hPerm, hRouter, d]
  let x := compilerRegisterInput width (def_code C)
  obtain ⟨hDemands, hTables⟩ := hSpec C z hz
  have hRepr := RegisterPermTable.complete_represents (data x) hFit hWidth hDemands hPerm
  obtain ⟨hSwitches, hBypass⟩ := RegisterRouteData.controls_value hBits hStrip hWidth d
    (completed x) hFit.le hRepr hRouter
  let bits := sw ++ bp ++ z.tables
  have hLen : bits.size = bridgeProgramWidth S := by
    simp only [bits, Array.size_append, hSwLen, hBpLen, hzSize, bridgeProgramWidth,
      programWidthAtDepth, routerControlWidth, d]
  have hProg : (def_univ_construction S n o).compile C =
      fun j => bits[j.val]?.getD false := by
    change (programAtDepth (bridgeDepth S) C.val).getD _ = _
    unfold programAtDepth
    rw [hz]
    simp only [hRouterProgram, bind, Option.bind_some]
    change (if bits.size = bridgeProgramWidth S then some _ else none).getD _ = _
    rw [ite_eq_left hLen]
    rfl
  rw [hEval]
  funext j
  change (outputs j x).getLsbD 0 = (def_univ_construction S n o).paddedProgram C j
  rw [BridgeUniversal.paddedProgram]
  dsimp only [outputs]
  by_cases hj : j.val < bridgeProgramWidth S
  · rw [dite_eq_left hj, hProg]
    dsimp only
    by_cases ha : j.val < benesSwitchCount d
    · rw [ite_eq_left ha, hSwitches, getD_bitsOfArray hWidth]
      unfold bits
      rw [Array.getElem?_append_left (by simp only [Array.size_append, hSwLen]; omega),
        Array.getElem?_append_left (hSwLen.symm ▸ ha)]
    · by_cases hb : j.val < benesSwitchCount d + bypassWidth d
      · rw [ite_eq_right ha, ite_eq_left hb, hBypass, getD_bitsOfArray hWidth]
        unfold bits
        rw [Array.getElem?_append_left (by simp only [Array.size_append, hSwLen, hBpLen]; exact hb),
          Array.getElem?_append_right (by omega), hSwLen]
      · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hj, hTables, getD_bitsOfArray hWidth]
        unfold bits
        rw [Array.getElem?_append_right (by simp only [Array.size_append, hSwLen, hBpLen]; omega),
          Array.size_append, hSwLen, hBpLen]
        rfl
  · rw [dite_eq_right hj, ite_eq_right (show ¬ j.val < benesSwitchCount d from by
        unfold bridgeProgramWidth programWidthAtDepth routerControlWidth at hj
        dsimp only [d]
        omega), ite_eq_right (show ¬ j.val < benesSwitchCount d + bypassWidth d from by
        unfold bridgeProgramWidth programWidthAtDepth routerControlWidth at hj
        dsimp only [d]
        omega), ite_eq_right hj]
    simp

section Bounds

variable {S n o : ℕ}

theorem compilerRouterPorts_le (positive : 0 < S) :
    2 ^ (bridgeDepth S + 1) ≤ 64 * S := by
  have hdepth : 0 < bridgeDepth S := Nat.clog_pos (by decide) (by omega)
  have hs : 2 ^ (bridgeDepth S - 1) < 16 * S :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have he : 2 ^ bridgeDepth S = 2 ^ (bridgeDepth S - 1) * 2 := by
    nth_rewrite 1 [← Nat.sub_add_cancel (show 1 ≤ bridgeDepth S by omega)]
    rw [pow_succ]
  rw [pow_succ, he]
  omega

private theorem compilerBits_upper (b : ℕ) (hb : 0 < b) :
    2 ^ (32 + 8 * (Nat.log2 b + 1)) ≤ 2 ^ 40 * b ^ 8 := by
  rw [pow_add 2 32, Nat.mul_comm 8, pow_mul, pow_add 2 (Nat.log2 b), pow_one, mul_pow]
  have h := Nat.pow_le_pow_left (Nat.log2_self_le hb.ne') 8
  calc
    _ ≤ 2 ^ 32 * (b ^ 8 * 2 ^ 8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = _ := by ring

theorem compilerRegisterWidth_fit (S n o : ℕ) :
    128 * (S + n + o + 2)^2 < 2 ^ compilerRegisterWidth S n o := by
  let b := S + n + o + 2
  have hb : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
  have hPow : b ^ 2 < (2 ^ (Nat.log2 b + 1)) ^ 2 := Nat.pow_lt_pow_left hb (by decide)
  have hWide : (2 ^ (Nat.log2 b + 1)) ^ 2 ≤ (2 ^ (Nat.log2 b + 1)) ^ 8 :=
    Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide)
  calc
    128 * b^2 < 128 * (2 ^ (Nat.log2 b + 1)) ^ 8 :=
      Nat.mul_lt_mul_of_pos_left (hPow.trans_le hWide) (by decide)
    _ ≤ 2 ^ 32 * (2 ^ (Nat.log2 b + 1)) ^ 8 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by
      change _ = 2 ^ (32 + 8 * (Nat.log2 b + 1))
      rw [pow_add 2 32, Nat.mul_comm 8, pow_mul]

private theorem bitBlastCost_le_power (width : ℕ) : bitBlastCost width ≤ 8 * (2 ^ width)^4 := by
  let m := 2 ^ width
  have hWidth : width ≤ m := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hm : 1 ≤ m := Nat.two_pow_pos _
  have hTwo : 2 ^ (2 * width) = m ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
  have h1 : 4 * width + 2 ≤ 6 * m := by omega
  have h2 : m ^ 2 * (4 * width + 2) ≤ 6 * m ^ 3 := by
    calc
      _ ≤ m ^ 2 * (6 * m) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h3 : m ^ 2 * (4 * width + 2) + 1 ≤ 8 * m ^ 3 := by
    have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
    omega
  unfold bitBlastCost
  rw [hTwo]
  calc
    _ ≤ m * (8 * m ^ 3) := Nat.mul_le_mul hWidth h3
    _ = _ := by ring

private theorem compilerBitBlastCost_le (b : ℕ) (hb : 0 < b) :
    bitBlastCost (32 + 8 * (Nat.log2 b + 1)) ≤ 2 ^ 163 * b ^ 32 := by
  calc
    _ ≤ 8 * (2 ^ (32 + 8 * (Nat.log2 b + 1))) ^ 4 := bitBlastCost_le_power _
    _ ≤ 8 * (2 ^ 40 * b ^ 8) ^ 4 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (compilerBits_upper b hb) 4)
    _ = _ := by ring

private theorem compilerCompletionCost_le {w t v : ℕ} (hw : w ≤ v) (ht : t ≤ v) :
    RegisterPermTable.completionCost w t ≤ 64 * (v + 1) ^ 2 := by
  have hA : t * (2 + 8 * w) ≤ (v + 1) * (8 * (v + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hB : w * (2 * t + 3 + 4 * w) ≤ (v + 1) * (6 * (v + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hC : w * (3 + 8 * w) ≤ (v + 1) * (8 * (v + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hD : w ≤ (v + 1)^2 := (show w ≤ v+1 by omega).trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := v+1) (by omega) (by decide : 1 ≤ 2))
  unfold RegisterPermTable.completionCost
  nlinarith only [hA, hB, hC, hD]

set_option maxHeartbeats 600000 in
/-- Enforce the frozen compiler exponent once the decoder and normalizer are synthesized
within the displayed word budget. -/
theorem compilerBound_of_normalizer (positive : 0 < S) (hBits : RouteBitLaw) (hStrip : RouteStrippingLaw)
    {count : ℕ} (hCount : count ≤ 128 * (S + n + o + 2)^2)
    (data : (Fin (codeLength S n o) → Register (compilerRegisterWidth S n o)) →
      RegisterRouteData (bridgeDepth S + 1) count (compilerRegisterWidth S n o))
    (tables : (Fin (codeLength S n o) → Register (compilerRegisterWidth S n o)) →
      List (Register (compilerRegisterWidth S n o)))
    (hSynth : RegisterSynthesis (inputs (codeLength S n o))
      (routerFields data ∪ listRegisterWires tables) (compilerRegisterBudget S n o))
    (hSpec : ∀ (C : BoundedCircuit S n o) (z : NormalizedCircuit),
      normalizeCircuit (bridgeSiteCount S) C.val = some z →
      let x := compilerRegisterInput (compilerRegisterWidth S n o) (def_code C)
      (data x).demands = z.wires.toList.map WireDemand.asData ∧
        tables x = z.tables.toList.map (registerBit (compilerRegisterWidth S n o))) :
    (paddedUniversal S n o positive).programCircuitBound Statements.universalProgramCompilerExponent := by
  let b := S + n + o + 2
  let cap := 128 * b^2
  let w := compilerRegisterWidth S n o
  let ports := 2 ^ (bridgeDepth S + 1)
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hSp : S ≤ b := by dsimp [b]; omega
  have hB2 : b ≤ b^2 := by nlinarith
  have hPorts : ports ≤ 64 * b := (compilerRouterPorts_le positive).trans (Nat.mul_le_mul_left _ hSp)
  have hCap : ports ≤ cap := by dsimp only [cap]; omega
  have hFit : ports < 2 ^ w := hCap.trans_lt (compilerRegisterWidth_fit S n o)
  have hw : 0 < w := by simp [w, compilerRegisterWidth]
  obtain ⟨comp, hComp, hEval⟩ := compilerCircuit_of_normalizer positive hBits hStrip hw hFit
    cap hCap hCount data tables hSynth hSpec
  refine ⟨comp, ?_, hEval⟩
  have hBit : bitBlastCost w ≤ 2 ^ 163 * b ^ 32 := compilerBitBlastCost_le b (by omega)
  have hCap' : cap + 1 ≤ 256 * b ^ 2 := by dsimp only [cap]; omega
  have hCompCost : RegisterPermTable.completionCost ports count ≤ 2 ^ 22 * b ^ 4 := by
    calc
      _ ≤ 64 * (cap + 1) ^ 2 := compilerCompletionCost_le hCap hCount
      _ ≤ 64 * (256 * b ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCap' 2)
      _ = _ := by ring
  have hRouteCost : (ports - 1) * routeNodeBudget cap ≤ 2 ^ 40 * b ^ 7 := by
    calc
      _ ≤ (64 * b) * (1024 * (256 * b ^ 2) ^ 3) := Nat.mul_le_mul ((Nat.sub_le ..).trans hPorts)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCap' 3))
      _ = _ := by ring
  have hTot : 1 + compilerRegisterBudget S n o + RegisterPermTable.completionCost ports count +
      (ports - 1) * routeNodeBudget cap ≤ 2 ^ 42 * b ^ 12 := by
    have h₁ : b ^ 4 ≤ b ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₂ : b ^ 7 ≤ b ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₃ : 1 ≤ b ^ 12 := Nat.one_le_pow _ _ (by omega)
    have hBudget : compilerRegisterBudget S n o = 2 ^ 40 * b ^ 12 := rfl
    rw [hBudget]
    omega
  have hGates : comp.size ≤ 2 ^ 206 * b ^ 44 := by
    have hMul := Nat.mul_le_mul hTot hBit
    have hEq : (2 ^ 42 * b ^ 12) * (2 ^ 163 * b ^ 32) = 2 ^ 205 * b ^ 44 := by
      calc
        _ = (2 ^ 42 * 2 ^ 163) * (b ^ 12 * b ^ 32) := Nat.mul_mul_mul_comm _ _ _ _
        _ = _ := congrArg₂ (· * ·) (pow_add 2 42 163).symm (pow_add b 12 32).symm
    rw [hEq] at hMul
    have h₄ : 1 ≤ b ^ 44 := Nat.one_le_pow _ _ (by omega)
    change comp.size ≤ (1 + compilerRegisterBudget S n o + RegisterPermTable.completionCost ports count +
      (ports - 1) * routeNodeBudget cap) * bitBlastCost w + 1 at hComp
    omega
  have hCode : codeLength S n o ≤ 128 * b ^ 2 :=
    (codeLength_polynomial S n o).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [b]; omega) 2))
  have hPad : bridgePaddedProgramWidth S ≤ 2 ^ 20 * b ^ 2 := by
    have hLog : Nat.clog 2 (S + 2) ≤ S + 2 :=
      (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_two_pow_self.le)
    unfold bridgePaddedProgramWidth
    rw [pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hSp (hLog.trans (by dsimp [b]; omega)))
  have hSize := circuitSize_le_of_gateCount comp hGates
  have hPow : b ^ 2 ≤ b ^ 44 := Nat.pow_le_pow_right (by omega) (by decide)
  have hFin : circuitSize comp ≤ 2 ^ 209 * b ^ 44 := by omega
  have hBase : 2 ^ 3 ≤ b ^ 2 := (by decide : 2^3 ≤ 3^2).trans (Nat.pow_le_pow_left hb 2)
  have hConst : 2 ^ 209 ≤ b ^ 140 := by
    calc
      _ ≤ 2 ^ (3 * 70) := Nat.pow_le_pow_right (by decide) (by decide)
      _ = (2 ^ 3) ^ 70 := pow_mul ..
      _ ≤ (b ^ 2) ^ 70 := Nat.pow_le_pow_left hBase _
      _ = _ := (pow_mul b 2 70).symm
  calc
    _ ≤ 2 ^ 209 * b ^ 44 := hFin
    _ ≤ b ^ 140 * b ^ 44 := Nat.mul_le_mul_right _ hConst
    _ = b ^ 184 := (pow_add b 140 44).symm
    _ ≤ b ^ Statements.universalProgramCompilerExponent :=
      Nat.pow_le_pow_right (by omega) (by decide)

end Bounds

end Obfuscation.Universal

end
