module

public import Obfuscation.Lib.Univ.DemandCircuit
import Mathlib.Data.Fintype.Sum

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

private theorem sourceSlot_synthesis {m width : ℕ} {s : Set (RegisterFn m width)} (hWidth : 0 < width)
    (root first copies ordinal : RegisterFn m width)
    (hRoot : root ∈ s) (hFirst : first ∈ s) (hCopies : copies ∈ s) (hOrdinal : ordinal ∈ s) :
    RegisterSynthesis s (Set.singleton (fun x => BitVec.ofNat width
      (sourceSlotData ((root x).toNat, (first x).toNat, (copies x).toNat) (ordinal x).toNat))) 14 := by
  let base (x : Fin m → Register width) := BitVec.ofNat width (2 * (root x).toNat)
  let rootEnd (x : Fin m → Register width) := BitVec.ofNat width (2 * (root x).toNat + 1)
  let direct (x : Fin m → Register width) := BitVec.ofNat width (2 * ((first x).toNat + ((ordinal x).toNat - 1)))
  let copyEnd (x : Fin m → Register width) := BitVec.ofNat width (2 * ((first x).toNat + ((copies x).toNat - 1)) + 1)
  let useCopy (x : Fin m → Register width) := registerBit width (decide ((ordinal x).toNat ≤ (copies x).toNat))
  have hB : RegisterSynthesis s {base} 1 := RegisterSynthesis.map hRoot (fun r => BitVec.ofNat width (2 * r.toNat))
  have hE : RegisterSynthesis s {rootEnd} 1 := RegisterSynthesis.map hRoot (fun r => BitVec.ofNat width (2 * r.toNat + 1))
  have hD : RegisterSynthesis s {direct} 1 := RegisterSynthesis.map₂ hFirst hOrdinal
    (fun f k => BitVec.ofNat width (2 * (f.toNat + (k.toNat - 1))))
  have hC : RegisterSynthesis s {copyEnd} 1 := RegisterSynthesis.map₂ hFirst hCopies
    (fun f c => BitVec.ofNat width (2 * (f.toNat + (c.toNat - 1)) + 1))
  have hU : RegisterSynthesis s {useCopy} 1 := RegisterSynthesis.map₂ hOrdinal hCopies
    (fun k c => registerBit width (decide (k.toNat ≤ c.toNat)))
  let A := ({base} ∪ ({rootEnd} ∪ ({direct} ∪ ({copyEnd} ∪ {useCopy}))) : Set (RegisterFn m width))
  let spare (x : Fin m → Register width) := if copies x = 0 then rootEnd x else copyEnd x
  let later (x : Fin m → Register width) := if useCopy x = 0 then spare x else direct x
  have hSpare : RegisterSynthesis (s ∪ A) {spare} 3 :=
    RegisterSynthesis.choose (Or.inl hCopies) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (Or.inr (Or.inr (Or.inl rfl)))
  have hLater : RegisterSynthesis (s ∪ (A ∪ {spare})) {later} 3 :=
    RegisterSynthesis.choose (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) (Or.inr (Or.inr rfl))
  have hFinal := RegisterSynthesis.choose (s := s ∪ ((A ∪ {spare}) ∪ {later})) (Or.inl hOrdinal)
    (Or.inr (Or.inr rfl)) (Or.inr (Or.inl (Or.inl (Or.inl rfl))))
  refine ((((hB.union (hE.union (hD.union (hC.union hU)))).comp hSpare).comp hLater).trans hFinal).mono
    Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by decide)
  have hEq : (fun x => BitVec.ofNat width
      (sourceSlotData ((root x).toNat, (first x).toNat, (copies x).toNat) (ordinal x).toNat)) =
      (fun x => if ordinal x = 0 then base x else later x) := by
    funext x
    have hZero (w : Register width) : w.toNat = 0 ↔ w = 0 := by
      change w.toNat = (0 : Register width).toNat ↔ w = 0
      exact BitVec.toNat_inj
    have hActive : useCopy x ≠ 0 ↔ (ordinal x).toNat ≤ (copies x).toNat :=
      (registerBit_nonzero hWidth _).trans (by simp)
    simp only [sourceSlotData, hZero]
    by_cases hk : ordinal x = 0
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
      by_cases hc : (ordinal x).toNat ≤ (copies x).toNat
      · unfold later
        rw [ite_eq_left hc, ite_eq_right (hActive.mpr hc)]
      · unfold later spare
        rw [ite_eq_right hc, ite_eq_left (not_not.mp (mt hActive.mp hc))]
        split <;> rfl
  exact hEq ▸ Set.mem_singleton _

section Shape

variable {S n o : ℕ}
  {s : Set (RegisterFn (codeLength S n o) (compilerRegisterWidth S n o))}
  (hRequests : requestSourceWires S n o ⊆ s) (hSites : registerSiteWires S n o ⊆ s)
  (hZero : (fun _ => (0 : Register (compilerRegisterWidth S n o))) ∈ s)

include hSites

private theorem siteRoot_wire (i : Fin (n + S)) :
    (fun x => (registerSite x i.val).1) ∈ s := hSites (Or.inl ⟨i, rfl⟩)

private theorem siteFirst_wire (i : Fin (n + S)) :
    (fun x => (registerSite x i.val).2.1) ∈ s := hSites (Or.inr (Or.inl ⟨i, rfl⟩))

private theorem siteCopies_wire (i : Fin (n + S)) :
    (fun x => (registerSite x i.val).2.2) ∈ s := hSites (Or.inr (Or.inr ⟨i, rfl⟩))

theorem copyActive_synthesis (i : CopyPosition S n o) :
    RegisterSynthesis s {fun x => copyActive x i} 1 :=
  RegisterSynthesis.map (siteCopies_wire hSites i.1) (fun c => registerBit _ (decide (i.2.val < c.toNat)))

private theorem registerRequestTarget_synthesis (i : RequestPosition S o) :
    RegisterSynthesis s {fun x => BitVec.ofNat _ (registerRequestTargetNat x i)} 1 := by
  rcases i with ⟨j,k⟩ | j
  · let atSite : Fin (n + S) := ⟨n + j.val, by have := j.isLt; omega⟩
    exact RegisterSynthesis.map (siteRoot_wire hSites atSite) (fun w => BitVec.ofNat _ (2 * w.toNat + k.val))
  · exact RegisterSynthesis.const (BitVec.ofNat _ (2 * (bridgeSiteCount S - o + j.val)))

include hRequests hZero

private theorem registerRequestSource_synthesis (i : RequestPosition S o × ℕ) :
    RegisterSynthesis s {fun x => BitVec.ofNat _ (registerRequestSourceNat x i)}
      (3 * (2 * S + o) + 12 * (n + S) + 14) := by
  let width := compilerRegisterWidth S n o
  let hWidth : 0 < width := by simp [width, compilerRegisterWidth]
  let source (x : RegisterCodeInput S n o) := requestRegisterSource x i.1
  let root (x : RegisterCodeInput S n o) := (readRegisterSite x (source x)).1
  let first (x : RegisterCodeInput S n o) := (readRegisterSite x (source x)).2.1
  let copies (x : RegisterCodeInput S n o) := (readRegisterSite x (source x)).2.2
  let ordinal (x : RegisterCodeInput S n o) := requestRegisterCount x ((requestPositions S o).take i.2) (source x)
  have hSrc : source ∈ s := hRequests (Or.inl ⟨i.1, rfl⟩)
  have hRoot : RegisterSynthesis s {root} (4 * (n + S)) :=
    RegisterSynthesis.read_bound (fun j x => (registerSite x j.val).1) source (fun _ => 0)
      (siteRoot_wire hSites) hSrc hZero hWidth
  have hFirst : RegisterSynthesis s {first} (4 * (n + S)) :=
    RegisterSynthesis.read_bound (fun j x => (registerSite x j.val).2.1) source (fun _ => 0)
      (siteFirst_wire hSites) hSrc hZero hWidth
  have hCopy : RegisterSynthesis s {copies} (4 * (n + S)) :=
    RegisterSynthesis.read_bound (fun j x => (registerSite x j.val).2.2) source (fun _ => 0)
      (siteCopies_wire hSites) hSrc hZero hWidth
  have hOrd : RegisterSynthesis s {ordinal} (3 * (2 * S + o)) := by
    have hLe : ((requestPositions S o).take i.2).length ≤ 2 * S + o := by
      rw [List.length_take, requestPositions_length]
      exact min_le_right ..
    exact (requestRegisterCount_synthesis hRequests _ source hSrc hZero).mono Set.Subset.rfl Set.Subset.rfl
      (Nat.mul_le_mul_left _ hLe)
  let T : Set (RegisterFn (codeLength S n o) width) := {root} ∪ ({first} ∪ ({copies} ∪ {ordinal}))
  have hSlot := sourceSlot_synthesis (s := s ∪ T) hWidth root first copies ordinal
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  exact ((hRoot.union (hFirst.union (hCopy.union hOrd))).trans hSlot).mono Set.Subset.rfl Set.Subset.rfl (by omega)

def registerDemandCost (S n o : ℕ) : ℕ :=
  (2 * 2 ^ (bridgeDepth S + 1) + 3 * (demandPositions S n o).length) * (3 * (2 * S + o) + 12 * (n + S) + 14)

theorem normalizedRegisterDemands_synthesis :
    RegisterSynthesis s (routerFields (normalizedRegisterDemands (S := S) (n := n) (o := o)))
      (registerDemandCost S n o) := by
  let width := compilerRegisterWidth S n o
  let d := bridgeDepth S + 1
  let ps := demandPositions S n o
  let B := 3 * (2 * S + o) + 12 * (n + S) + 14
  have hCard : Fintype.card (RouterField d ps.length) = 2 * 2 ^ d + 3 * ps.length := by
    simp [RouterField]; omega
  change RegisterSynthesis s _ ((2 * 2 ^ d + 3 * ps.length) * B)
  rw [← hCard]
  apply RegisterSynthesis.family
  intro field
  rcases field with (j | j) | (i | i | i)
  · exact (Synthesis.of_mem hZero).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
  · exact (Synthesis.of_mem hZero).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
  · change RegisterSynthesis s {fun x => BitVec.ofNat width (candidateDemand x ps[i.val]).1} B
    cases ps[i.val] with
    | inl p =>
      change RegisterSynthesis s {fun x => BitVec.ofNat width (copyPorts (registerSiteNats (registerSite x p.1.val)) p.2.val).1} B
      by_cases hj : p.2.val = 0
      · simpa only [copyPorts, registerSiteNats, ite_eq_left hj] using
          (RegisterSynthesis.map (siteRoot_wire hSites p.1) (fun w => BitVec.ofNat width (2 * w.toNat + 1))).mono
            Set.Subset.rfl Set.Subset.rfl (show 1 ≤ B by dsimp [B]; omega)
      · simpa only [copyPorts, registerSiteNats, ite_eq_right hj] using
          (RegisterSynthesis.map (siteFirst_wire hSites p.1)
            (fun w => BitVec.ofNat width (2 * (w.toNat + (p.2.val - 1)) + 1))).mono
            Set.Subset.rfl Set.Subset.rfl (show 1 ≤ B by dsimp [B]; omega)
    | inr p =>
      exact registerRequestSource_synthesis hRequests hSites hZero p
  · change RegisterSynthesis s {fun x => BitVec.ofNat width (candidateDemand x ps[i.val]).2} B
    cases ps[i.val] with
    | inl p =>
      exact (RegisterSynthesis.map (siteFirst_wire hSites p.1) (fun w => BitVec.ofNat width (2 * (w.toNat + p.2.val)))).mono
        Set.Subset.rfl Set.Subset.rfl (show 1 ≤ B by dsimp [B]; omega)
    | inr p =>
      exact (registerRequestTarget_synthesis hSites p.1).mono Set.Subset.rfl Set.Subset.rfl
        (show 1 ≤ B by dsimp [B]; omega)
  · change RegisterSynthesis s {fun x => candidateDemandActive x ps[i.val]} B
    cases ps[i.val] with
    | inl p =>
      exact (copyActive_synthesis hSites p).mono Set.Subset.rfl Set.Subset.rfl (show 1 ≤ B by dsimp [B]; omega)
    | inr p =>
      have hMem : (fun x => requestRegisterActive x p.1) ∈ s := hRequests (Or.inr ⟨p.1, rfl⟩)
      exact (Synthesis.of_mem hMem).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

end Shape

end Obfuscation.Universal

end
