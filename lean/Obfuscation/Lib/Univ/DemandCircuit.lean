module

public import Obfuscation.Lib.Univ.SiteCircuit
import Mathlib.Data.List.GetD

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

abbrev CopyPosition (S n o : ℕ) := Fin (n + S) × Fin (2 * S + o)

def copyPositions (S n o : ℕ) : List (CopyPosition S n o) :=
  (List.finRange (n + S)).flatMap fun i => (List.finRange (2 * S + o)).map fun j => (i, j)

theorem copyPositions_length (S n o : ℕ) : (copyPositions S n o).length = (n + S) * (2 * S + o) := by
  simp only [copyPositions, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

def allocatedSources {S n o : ℕ} (C : BoundedCircuit S n o) : List SourceSiteData :=
  (allocateSitesList n (sourceFanoutList (n + C.val.code.1.length) C.val.code)).2

theorem allocatedSources_length {S n o : ℕ} (C : BoundedCircuit S n o) :
    (allocatedSources C).length = n + C.val.code.1.length := by
  let fanout := sourceFanoutList (n + C.val.code.1.length) C.val.code
  have h : fanout.length = n + C.val.code.1.length := by simp [fanout, sourceFanoutList]
  change (allocateSitesList n fanout).2.length = _
  rw [← allocationPrefix_full, allocationPrefix_length le_rfl, h]

def readRegisterSite {S n o : ℕ} (x : RegisterCodeInput S n o)
    (addr : Register (compilerRegisterWidth S n o)) :
    Register (compilerRegisterWidth S n o) × Register (compilerRegisterWidth S n o) ×
      Register (compilerRegisterWidth S n o) :=
  (RegisterSynthesis.read (fun i : Fin (n + S) => (registerSite x i.val).1) addr 0,
   RegisterSynthesis.read (fun i : Fin (n + S) => (registerSite x i.val).2.1) addr 0,
   RegisterSynthesis.read (fun i : Fin (n + S) => (registerSite x i.val).2.2) addr 0)

def registerSiteNats {width : ℕ} (site : Register width × Register width × Register width) : SourceSiteData :=
  (site.1.toNat, site.2.1.toNat, site.2.2.toNat)

theorem readRegisterSite_value {S n o : ℕ} (C : BoundedCircuit S n o)
    (addr : Register (compilerRegisterWidth S n o)) (hAddr : addr.toNat < n + C.val.code.1.length) :
    registerSiteNats (readRegisterSite (compilerRegisterInput _ (def_code C)) addr) =
      (allocatedSources C).getD addr.toNat (0, 0, 0) := by
  have hBound : addr.toNat < n + S := hAddr.trans_le (Nat.add_le_add_left (code_validForRegisters C).1 n)
  simp only [readRegisterSite, registerSiteNats, RegisterSynthesis.read_eq, dite_eq_left hBound]
  exact registerSite_value C hAddr

def copyActive {S n o : ℕ} (x : RegisterCodeInput S n o) (i : CopyPosition S n o) :
    Register (compilerRegisterWidth S n o) :=
  registerBit _ (decide (i.2.val < (registerSite x i.1.val).2.2.toNat))

/-- Filter all reserved copy positions down to the exact interval at each source. -/
theorem copyPositions_value {S n o : ℕ} (C : BoundedCircuit S n o) {α : Type}
    (f : SourceSiteData → ℕ → α) :
    let x := compilerRegisterInput (compilerRegisterWidth S n o) (def_code C)
    (copyPositions S n o).filterMap (fun i =>
      if copyActive x i = 0 then none else some (f (registerSiteNats (registerSite x i.1.val)) i.2.val)) =
      (allocatedSources C).flatMap (fun p => (List.range p.2.2).map (f p)) := by
  let width := compilerRegisterWidth S n o
  let x : RegisterCodeInput S n o := compilerRegisterInput width (def_code C)
  let sources := allocatedSources C
  have hW : 0 < width := by simp [width, compilerRegisterWidth]
  have hLen : sources.length ≤ n + S := by
    unfold sources
    rw [allocatedSources_length]
    exact Nat.add_le_add_left (code_validForRegisters C).1 _
  have hCopies (i : Fin (n + S)) : (registerSite x i.val).2.2.toNat ≤ 2 * S + o := by
    change (registerSite (compilerRegisterInput _ (def_code C)) i.val).2.2.toNat ≤ _
    rw [registerSiteCopies_value C i.isLt.le]
    exact (Nat.sub_le ..).trans (List.count_le_length.trans (codeUses_length_bound C))
  have hActive (i : CopyPosition S n o) :
      copyActive x i ≠ 0 ↔ i.2.val < (registerSite x i.1.val).2.2.toNat :=
    (registerBit_nonzero hW _).trans (by simp)
  change (copyPositions S n o).filterMap (fun i =>
      if copyActive x i = 0 then none else some (f (registerSiteNats (registerSite x i.1.val)) i.2.val)) =
      sources.flatMap _
  rw [copyPositions, List.filterMap_flatMap, ← List.zipIdx_map_fst 0 sources, List.flatMap_map,
    ← finRange_flatMap_zipIdx sources hLen]
  apply List.flatMap_congr
  intro i _
  simp only [List.filterMap_map, Function.comp_apply]
  by_cases hi : i.val < sources.length
  · have hi' : i.val < n + C.val.code.1.length := by simpa only [sources, allocatedSources_length] using hi
    have hSite : registerSiteNats (registerSite x i.val) = sources[i.val] := by
      have hr := registerSite_value C hi'
      change registerSiteNats (registerSite x i.val) = sources.getD i.val (0,0,0) at hr
      rwa [List.getD_eq_getElem _ _ hi] at hr
    have he (j : Fin (2 * S + o)) :
        (if copyActive x (i,j) = 0 then none else some (f (registerSiteNats (registerSite x i.val)) j.val)) =
          ((List.range sources[i.val].2.2)[j.val]?).map (f sources[i.val]) := by
      have hNum : (registerSite x i.val).2.2.toNat = sources[i.val].2.2 := congrArg (fun x => x.2.2) hSite
      by_cases hj : j.val < sources[i.val].2.2
      · have hn := (hActive (i,j)).mpr (hNum.symm ▸ hj)
        rw [ite_eq_right hn, hSite, List.getElem?_eq_getElem (by simpa using hj), List.getElem_range]
        rfl
      · have hn := not_not.mp (mt (hActive (i,j)).mp (show ¬ j.val < (registerSite x i.val).2.2.toNat by
          rw [hNum]; exact hj))
        rw [ite_eq_left hn, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]
        rfl
    simp only [he, List.getElem?_eq_getElem hi, Option.map_some, Option.elim_some]
    have hBound : (List.range sources[i.val].2.2).length ≤ 2 * S + o := by
      simp only [List.length_range]
      exact (congrArg (fun x => x.2.2) hSite) ▸ hCopies i
    have h := congrArg (List.map (f sources[i.val])) (finRange_filterMap_getElem _ hBound)
    simpa only [List.map_filterMap] using h
  · have hi' : n + C.val.code.1.length ≤ i.val := by simpa only [sources, allocatedSources_length] using Nat.le_of_not_gt hi
    have hCopy : (registerSite x i.val).2.2 = 0 := registerSiteCopies_empty C hi' i.isLt.le
    have hZero (j : Fin (2 * S + o)) : copyActive x (i,j) = 0 := by
      rw [copyActive, hCopy]
      change registerBit width (decide (j.val < 0)) = 0
      simp [registerBit]
    simp only [hZero, ite_true, List.filterMap_none, List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.map_none,
      Option.elim_none]

private theorem assignSparse_value {α : Type} (sources : List SourceSiteData) (slots : List α)
    (request : α → Option DemandData) :
    slots.zipIdx.filterMap (fun a => (request a.1).map (fun r =>
      let ordinal := countUses (((slots.take a.2).filterMap request).map Prod.fst) r.1
      (sourceSlotData (sources.getD r.1 (0,0,0)) ordinal, r.2))) =
      assignDemandSlots sources (slots.filterMap request) := by
  induction slots using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre last ih =>
    have hPre : (pre.zipIdx.filterMap fun a => (request a.1).map (fun r =>
        let ordinal := countUses ((((pre ++ [last]).take a.2).filterMap request).map Prod.fst) r.1
        (sourceSlotData (sources.getD r.1 (0,0,0)) ordinal, r.2))) =
        assignDemandSlots sources (pre.filterMap request) := by
      rw [← ih]
      apply List.filterMap_congr rfl
      intro a ha
      rw [List.take_append_of_le_length (List.snd_lt_of_mem_zipIdx ha).le]
    rw [List.zipIdx_append, List.filterMap_append, hPre, List.filterMap_append, List.zipIdx_cons]
    cases h : request last with
    | none => simp [h]
    | some r => simp [h, assignDemandSlots_snoc]

def registerRequestTargetNat {S n o : ℕ} (x : RegisterCodeInput S n o) : RequestPosition S o → ℕ :=
  candidateTarget n (bridgeSiteCount S) (fun i => (registerSite x i).1.toNat)

def registerRequestSourceNat {S n o : ℕ} (x : RegisterCodeInput S n o)
    (i : RequestPosition S o × ℕ) : ℕ :=
  let source := requestRegisterSource x i.1
  let site := registerSiteNats (readRegisterSite x source)
  let ordinal := requestRegisterCount x ((requestPositions S o).take i.2) source
  sourceSlotData site ordinal.toNat

theorem registerRequestTarget_value {S n o : ℕ} (C : BoundedCircuit S n o)
    (i : RequestPosition S o) {v : ℕ} (hv : sourceWire C.val.code i = some v) :
    registerRequestTargetNat (compilerRegisterInput _ (def_code C)) i =
      candidateTarget n (bridgeSiteCount S) (fun j => ((allocatedSources C).getD j (0,0,0)).1) i := by
  rcases i with ⟨j,k⟩ | j
  · have hj : j.val < C.val.code.1.length := by
      by_contra hn
      simp [sourceWire, List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hv
    have hSite := congrArg Prod.fst (registerSite_value C (show n + j.val < n + C.val.code.1.length by omega))
    change 2 * (registerSite (compilerRegisterInput _ (def_code C)) (n + j.val)).1.toNat + k.val =
      2 * ((allocatedSources C).getD (n + j.val) (0,0,0)).1 + k.val
    dsimp only at hSite
    rw [hSite]
    rfl
  · rfl

private theorem requestRegister_source_of_active {S n o : ℕ} (C : BoundedCircuit S n o)
    (i : RequestPosition S o) (v : ℕ) (hv : sourceWire C.val.code i = some v) :
    let x := compilerRegisterInput (compilerRegisterWidth S n o) (def_code C)
    requestRegisterActive x i ≠ 0 ∧ (requestRegisterSource x i).toNat = v := by
  have h := requestRegister_value C i
  rw [hv] at h
  dsimp only at h ⊢
  split at h
  · contradiction
  · exact ⟨by assumption, Option.some.inj h⟩

theorem registerAssignedRequests_value {S n o : ℕ} (C : BoundedCircuit S n o) :
    let x := compilerRegisterInput (compilerRegisterWidth S n o) (def_code C)
    ((requestPositions S o).zipIdx.filterMap fun i =>
      if requestRegisterActive x i.1 = 0 then none
      else some (registerRequestSourceNat x i, registerRequestTargetNat x i.1)) =
      assignDemandSlots (allocatedSources C)
        (gateRequests n (allocatedSources C) C.val.code.1 ++ outputRequests (bridgeSiteCount S) C.val.code.2) := by
  let width := compilerRegisterWidth S n o
  let x : RegisterCodeInput S n o := compilerRegisterInput width (def_code C)
  let items := requestPositions S o
  let src := sourceWire (S := S) (o := o) C.val.code
  let request (i : RequestPosition S o) :=
    (src i).map fun v => (v, registerRequestTargetNat x i)
  have hFilter : items.filterMap request =
      gateRequests n (allocatedSources C) C.val.code.1 ++ outputRequests (bridgeSiteCount S) C.val.code.2 := by
    obtain ⟨hCnt, hOut, hAr, _⟩ := code_validForRegisters C
    rw [← requests_value C.val.code (allocatedSources C) hCnt hOut hAr]
    apply List.filterMap_congr rfl
    intro i _
    change request i = (src i).map _
    cases h : src i with
    | none => simp only [request, h, Option.map_none]
    | some v =>
      have hv : sourceWire C.val.code i = some v := h
      have hr := registerRequestTarget_value C i hv
      change registerRequestTargetNat x i = _ at hr
      simp only [request, h, Option.map_some, hr]
  change items.zipIdx.filterMap _ = _
  rw [← hFilter, ← assignSparse_value (allocatedSources C) items request]
  apply List.filterMap_congr rfl
  intro ⟨i,j⟩ _
  change (if requestRegisterActive x i = 0 then none
    else some (registerRequestSourceNat x (i,j), registerRequestTargetNat x i)) = _
  cases h : src i with
  | none =>
    have hAct : requestRegisterActive x i = 0 := by
      have hr := requestRegister_value C i
      change (if requestRegisterActive x i = 0 then none else some (requestRegisterSource x i).toNat) = src i at hr
      rw [h] at hr
      split at hr <;> simp_all
    simp only [hAct, ite_true, request, h, Option.map_none]
  | some v =>
    obtain ⟨hAct, hSrc⟩ := requestRegister_source_of_active C i v h
    change requestRegisterActive x i ≠ 0 at hAct
    have hv : v < n + C.val.code.1.length :=
      (code_validForRegisters C).2.2.2 _ (sourceWire_mem_codeUses h)
    have hAddr : (requestRegisterSource x i).toNat < n + C.val.code.1.length := hSrc.symm ▸ hv
    simp only [ite_eq_right hAct, request, h, Option.map_some]
    unfold registerRequestSourceNat
    dsimp only
    have hRead := readRegisterSite_value C (requestRegisterSource x i) hAddr
    change registerSiteNats (readRegisterSite x (requestRegisterSource x i)) = _ at hRead
    change (requestRegisterSource x i).toNat = v at hSrc
    rw [hRead, hSrc]
    have hCountNat :
        (requestRegisterCount x (items.take j) (requestRegisterSource x i)).toNat =
          ((items.take j).filterMap src).count v := by
      change (requestRegisterCount (compilerRegisterInput _ (def_code C)) _ _).toNat = _
      rw [requestRegisterCount_value, hSrc, BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have hBound := (List.count_le_length (l := (items.take j).filterMap src) (a := v)).trans
        ((List.length_filterMap_le ..).trans (show (items.take j).length ≤ items.length by rw [List.length_take]; exact min_le_right ..))
      change _ ≤ (requestPositions S o).length at hBound
      rw [requestPositions_length] at hBound
      change ((items.take j).filterMap src).count v < 2 ^ compilerRegisterWidth S n o
      have hFit := registerSiteShape_fit S n o
      have hMul : 2 * S + o + 1 ≤ (n + S + 1) * (2 * S + o + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hCountNat]
    have he : ((items.take j).filterMap request).map Prod.fst = (items.take j).filterMap src := by
      simp only [List.map_filterMap, Function.comp_def, request, Option.map_map, Option.map_id_fun', id_eq]
    rw [he]
    rfl

def copyPorts (site : SourceSiteData) (j : ℕ) : DemandData :=
  (2 * (if j = 0 then site.1 else site.2.1 + (j - 1)) + 1, 2 * (site.2.1 + j))

abbrev DemandPosition (S n o : ℕ) := CopyPosition S n o ⊕ (RequestPosition S o × ℕ)

def demandPositions (S n o : ℕ) : List (DemandPosition S n o) :=
  (copyPositions S n o).map Sum.inl ++ (requestPositions S o).zipIdx.map Sum.inr

theorem demandPositions_length (S n o : ℕ) :
    (demandPositions S n o).length = (n + S) * (2 * S + o) + (2 * S + o) := by
  simp only [demandPositions, List.length_append, List.length_map, List.length_zipIdx,
    copyPositions_length, requestPositions_length]

def candidateDemandActive {S n o : ℕ} (x : RegisterCodeInput S n o) :
    DemandPosition S n o → Register (compilerRegisterWidth S n o)
  | .inl i => copyActive x i
  | .inr i => requestRegisterActive x i.1

def candidateDemand {S n o : ℕ} (x : RegisterCodeInput S n o) :
    DemandPosition S n o → DemandData
  | .inl i => copyPorts (registerSiteNats (registerSite x i.1.val)) i.2.val
  | .inr i => (registerRequestSourceNat x i, registerRequestTargetNat x i.1)

def normalizedRegisterDemands {S n o : ℕ} (x : RegisterCodeInput S n o) :
    RegisterRouteData (bridgeDepth S + 1) (demandPositions S n o).length (compilerRegisterWidth S n o) :=
  ⟨fun _ => 0, fun _ => 0,
   fun i => BitVec.ofNat _ (candidateDemand x ((demandPositions S n o)[i.val])).1,
   fun i => BitVec.ofNat _ (candidateDemand x ((demandPositions S n o)[i.val])).2,
   fun i => candidateDemandActive x ((demandPositions S n o)[i.val])⟩

theorem normalizedShape_space {S n o : ℕ} (C : BoundedCircuit S n o) : circuitSize C.val ≤ bridgeSiteCount S :=
  C.property.trans ((show S ≤ 16 * S by omega).trans (Nat.le_pow_clog (by decide) _))

theorem compilerRouterPorts_fit {S n o : ℕ} (hS : 0 < S) :
    2 ^ (bridgeDepth S + 1) < 2 ^ compilerRegisterWidth S n o := by
  let b := S + n + o + 2
  have hb : b ≤ b ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by dsimp [b]; omega)
  have hPorts := compilerRouterPorts_le hS
  exact (show 2 ^ (bridgeDepth S + 1) ≤ 128 * b ^ 2 by dsimp [b] at hb ⊢; omega).trans_lt
    (compilerRegisterWidth_fit S n o)

theorem normalizedRegisterDemands_value {S n o : ℕ} (hS : 0 < S)
    (C : BoundedCircuit S n o) {z : NormalizedCircuit}
    (hNorm : normalizeCircuit (bridgeSiteCount S) C.val = some z) :
    (normalizedRegisterDemands (compilerRegisterInput _ (def_code C))).demands =
      z.wires.toList.map WireDemand.asData := by
  let x : RegisterCodeInput S n o := compilerRegisterInput _ (def_code C)
  let width := compilerRegisterWidth S n o
  let ps := demandPositions S n o
  let accepted (i : DemandPosition S n o) :=
    if candidateDemandActive x i = 0 then none else some (candidateDemand x i)
  have hCopy := copyPositions_value C copyPorts
  change (copyPositions S n o).filterMap _ = _ at hCopy
  have hCopy' : (copyPositions S n o).filterMap (fun i => accepted (.inl i)) =
      copyDemandsData (allocatedSources C) := hCopy
  have hReq := registerAssignedRequests_value C
  have hReq' : (requestPositions S o).zipIdx.filterMap (fun i => accepted (.inr i)) =
      assignDemandSlots (allocatedSources C)
        (gateRequests n (allocatedSources C) C.val.code.1 ++ outputRequests (bridgeSiteCount S) C.val.code.2) := hReq
  have hWhole := congrArg Prod.fst (normalizeProgramCode_eq C.val (normalizedShape_space C) hNorm)
  have hNatural : ps.filterMap accepted = z.wires.toList.map WireDemand.asData := by
    unfold ps demandPositions
    rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    change (copyPositions S n o).filterMap (fun i => accepted (.inl i)) ++
      (requestPositions S o).zipIdx.filterMap (fun i => accepted (.inr i)) = _
    rw [hCopy', hReq']
    exact hWhole
  have hValid := (validDemands_iff (bridgeDepth S) z.wires).mp
    (normalizeCircuit_validDemands C.val (normalizedShape_space C) hNorm)
  have hValues (i : DemandPosition S n o) (hi : i ∈ ps) (ha : candidateDemandActive x i ≠ 0) :
      (candidateDemand x i).1 < 2 ^ width ∧ (candidateDemand x i).2 < 2 ^ width := by
    have hMem : candidateDemand x i ∈ ps.filterMap accepted :=
      List.mem_filterMap.mpr ⟨i, hi, ite_eq_right ha⟩
    rw [hNatural] at hMem
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hMem
    have hW := hValid.1 w (Array.mem_toList_iff.mp hw)
    have h := compilerRouterPorts_fit (n := n) (o := o) hS
    rw [← he, WireDemand.asData]
    exact ⟨(show w.source < w.target by omega).trans (hW.2.trans h), hW.2.trans h⟩
  have hEnum : (List.finRange ps.length).map (fun j => ps[j.val]) = ps := by
    rw [List.finRange, List.map_ofFn]
    exact List.ofFn_getElem
  change (normalizedRegisterDemands x).demands = _
  unfold RegisterRouteData.demands
  change (List.finRange ps.length).filterMap (fun j =>
    if candidateDemandActive x ps[j.val] = 0 then none else
      some ((BitVec.ofNat width (candidateDemand x ps[j.val]).1).toNat,
        (BitVec.ofNat width (candidateDemand x ps[j.val]).2).toNat)) = _
  rw [← hNatural]
  conv_rhs => rw [← hEnum, List.filterMap_map]
  apply List.filterMap_congr rfl
  intro j _
  change (if candidateDemandActive x ps[j.val] = 0 then none else
    some ((BitVec.ofNat width (candidateDemand x ps[j.val]).1).toNat,
      (BitVec.ofNat width (candidateDemand x ps[j.val]).2).toNat)) = accepted ps[j.val]
  unfold accepted
  by_cases ha : candidateDemandActive x ps[j.val] = 0
  · rw [ite_eq_left ha, ite_eq_left ha]
  · obtain ⟨hl, hr⟩ := hValues ps[j.val] (List.getElem_mem _) ha
    rw [ite_eq_right ha, ite_eq_right ha, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hr]

end Obfuscation.Universal

end
