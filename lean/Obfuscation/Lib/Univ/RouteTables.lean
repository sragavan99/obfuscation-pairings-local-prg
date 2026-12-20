module

public import Obfuscation.Lib.Univ.RouteColors
public import Obfuscation.Lib.Univ.RouterPrint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Obfuscation.Universal

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def unassigned (width : ℕ) (slots : List ℕ) : List ℕ :=
  (List.range width).filter fun p => !(slots.any (· == p))

private theorem unassigned_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => unassigned p.1 p.2)
      (encProd encUnary (encList encUnary)) (encList encUnary) := by
  have hAny := anyWith (unary_beq (snd encUnary encUnary) (fst encUnary encUnary))
    (fst encUnary (encList encUnary)) (snd encUnary (encList encUnary))
  let hNot : ComputableInPolyTime Bool.not encBool encBool := of_finite _
  let hTest := hNot.comp (hAny.comp ((snd (encList encUnary) encUnary).prod
    (fst (encList encUnary) encUnary)))
  exact filterWith hTest (snd encUnary (encList encUnary))
    (range.comp (fst encUnary (encList encUnary)))

private theorem demandPorts_polyTime (f : DemandData → ℕ)
    (hf : ComputableInPolyTime f encDemandData encUnary) :
    ComputableInPolyTime (List.map f) (encList encDemandData) (encList encUnary) := by
  exact mapWith (hf.comp (snd encBool encDemandData)) (const false) id'

/-- Pair targets and sources, with unused ports paired in increasing order. -/
def completePairs (width : ℕ) (demands : List DemandData) : List DemandData :=
  let assigned := demands.map Prod.swap
  let freeTargets := unassigned width (demands.map Prod.snd)
  let freeSources := unassigned width (demands.map Prod.fst)
  assigned ++ freeTargets.zip freeSources

private theorem completePairs_polyTime :
    ComputableInPolyTime (fun p : ℕ × List DemandData => completePairs p.1 p.2)
      (encProd encUnary (encList encDemandData)) (encList encDemandData) := by
  let hW := fst encUnary (encList encDemandData)
  let hD := snd encUnary (encList encDemandData)
  let swap := (snd encUnary encUnary).prod (fst encUnary encUnary)
  let hA := mapWith (swap.comp (snd encBool encDemandData)) (const false) hD
  let hT := unassigned_polyTime.comp (hW.prod ((demandPorts_polyTime Prod.snd (snd _ _)).comp hD))
  let hS := unassigned_polyTime.comp (hW.prod ((demandPorts_polyTime Prod.fst (fst _ _)).comp hD))
  exact listAppend' hA ((zip encUnary encUnary).comp (hT.prod hS))

def setPermTable (shape : ℕ × ℕ) (tab : PermTable) (targetSource : DemandData) : PermTable :=
  let t := reversePortWithin shape.1 shape.2 targetSource.1
  let s := reversePortWithin shape.1 shape.2 targetSource.2
  (tab.1.set t s, tab.2.set s t)

private theorem setPermTable_polyTime : ComputableInPolyTime
    (fun p : (((ℕ × ℕ) × PermTable) × DemandData) => setPermTable p.1.1 p.1.2 p.2)
    (encProd (encProd (encProd encUnary encUnary) encPermTable) encDemandData) encPermTable := by
  let eShape := encProd encUnary encUnary
  let hContext := fst (encProd eShape encPermTable) encDemandData
  let hPair := snd (encProd eShape encPermTable) encDemandData
  let hWidth := hContext.fst'.fst'
  let hOrder := hContext.fst'.snd'
  let hTab := hContext.snd'
  let ht := reversePortWithin_polyTime hWidth hOrder hPair.fst'
  let hs := reversePortWithin_polyTime hWidth hOrder hPair.snd'
  exact (listSetWithInput encUnary hTab.fst' ht hs).prod
    (listSetWithInput encUnary hTab.snd' hs ht)

theorem reversePortWithin_le (width order port : ℕ) : reversePortWithin width order port ≤ width := by
  have h := (reversePort_lt (min order (Nat.log 2 width)) port).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_right order (Nat.log 2 width)))
  by_cases hh : width = 0
  · simp [hh, reversePortWithin, reversePort]
  · exact h.le.trans (Nat.pow_log_le_self _ hh)

def PermTable.Fits (tab : PermTable) (width : ℕ) : Prop :=
  (tab.1.length ≤ width ∧ ∀ p ∈ tab.1, p ≤ width) ∧
    (tab.2.length ≤ width ∧ ∀ p ∈ tab.2, p ≤ width)

theorem PermTable.Fits.enc_length {tab : PermTable} {width : ℕ} (h : tab.Fits width) :
    (encPermTable tab).length ≤ 3 * (width * (2 * width + 1)) + 1 := by
  have hI := length_encList_unary_le h.1.1 h.1.2
  have hS := length_encList_unary_le h.2.1 h.2.2
  rw [encPermTable, length_encProd]
  omega

private theorem setPermTable_fits {shape : ℕ × ℕ} {tab : PermTable} {w : DemandData}
    (hTab : tab.Fits shape.1) : (setPermTable shape tab w).Fits shape.1 := by
  have aux (xs : List ℕ) (hxs : ∀ q ∈ xs, q ≤ shape.1) (a b : ℕ) (hb : b ≤ shape.1) :
      ∀ q ∈ xs.set a b, q ≤ shape.1 := by
    intro q hq
    exact (List.mem_or_eq_of_mem_set hq).elim (hxs q) (fun eq => eq ▸ hb)
  simp only [PermTable.Fits, setPermTable, List.length_set]
  exact ⟨⟨hTab.1.1, aux _ hTab.1.2 _ _ (reversePortWithin_le ..)⟩,
    ⟨hTab.2.1, aux _ hTab.2.2 _ _ (reversePortWithin_le ..)⟩⟩

def completeTable (shape : ℕ × ℕ) (demands : List DemandData) : PermTable :=
  (completePairs shape.1 demands).foldl (setPermTable shape) (List.range shape.1, List.range shape.1)

theorem completeTable_fits (shape : ℕ × ℕ) (demands : List DemandData) :
    (completeTable shape demands).Fits shape.1 := by
  have hInit : PermTable.Fits (List.range shape.1, List.range shape.1) shape.1 := by
    have h := fun p h => (List.mem_range.mp h : p < shape.1).le
    exact ⟨⟨by simp, h⟩, ⟨by simp, h⟩⟩
  exact List.foldlRecOn (motive := fun tab => PermTable.Fits tab shape.1) _ _ hInit
    (fun _ ht p _ => setPermTable_fits (w := p) ht)

theorem completeTable_polyTime : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × List DemandData => completeTable p.1 p.2)
    (encProd (encProd encUnary encUnary) (encList encDemandData)) encPermTable := by
  let eShape := encProd encUnary encUnary
  let hP := fst eShape (encList encDemandData)
  let hW := hP.fst'
  let hRange := range.comp hW
  have hBound : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List DemandData => 3 * (p.1.1 * (2 * p.1.1 + 1)) + 1)
      (encProd eShape (encList encDemandData)) encUnary :=
    unary_add' (unary_mul' (const 3) (unary_mul' hW
      (unary_add' (unary_mul' (const 2) hW) (const 1)))) (const 1)
  exact foldlWith_inv hP (completePairs_polyTime.comp (hW.prod (snd _ _)))
    (hRange.prod hRange) setPermTable_polyTime
    (fun p tab => tab.Fits p.1.1)
    (fun p => by
      have h := fun q h => (List.mem_range.mp h : q < p.1.1).le
      exact ⟨⟨by simp, h⟩, ⟨by simp, h⟩⟩)
    (fun _ _ w _ ht => setPermTable_fits (w := w) ht)
    (by simpa only [encUnary_apply, List.length_replicate] using hBound.polyBounded_length)
    (fun _ _ ht => ht.enc_length)

def vectorNumbers {n : ℕ} (v : Vector (Fin n) n) : List ℕ :=
  v.toList.map Fin.val

private theorem vectorNumbers_ofFn {n : ℕ} (f : Fin n → Fin n) :
    vectorNumbers (Vector.ofFn f) = List.ofFn (fun i => (f i).val) := by
  simp [vectorNumbers, Vector.toList_ofFn, Function.comp_def]

theorem permTable_of_checkedPermutation {n : ℕ} {img inv : Vector (Fin n) n}
    {π : Equiv.Perm (Fin n)} (h : checkedPermutation img inv = some π) :
    permTable π = (vectorNumbers img, vectorNumbers inv) := by
  unfold checkedPermutation at h
  split at h
  · obtain ⟨rfl⟩ := h
    apply Prod.ext <;>
      apply List.ext_getElem <;>
      simp [permTable, vectorNumbers, Vector.get]
  · contradiction

private theorem vectorNumbers_set {n : ℕ} (v : Vector (Fin n) n) (target value : Fin n) :
    vectorNumbers (v.set target value) = (vectorNumbers v).set target.val value.val := by
  rw [vectorNumbers, Vector.toList_set target.isLt, List.map_set]
  rfl

theorem completeTable_eq {order : ℕ} {ds : Array WireDemand} {π : Equiv.Perm (Fin (2 ^ order))}
    (h : completePermutation order ds = some π) :
    completeTable (2 ^ order, order) (ds.toList.map WireDemand.asData) = permTable π := by
  let W := 2 ^ order
  let idx := slotIndex order
  let pairs := completePairs W (ds.toList.map WireDemand.asData)
  let step (p : Vector (Fin W) W × Vector (Fin W) W) (r : DemandData) :=
    (p.1.set (idx r.1) (idx r.2), p.2.set (idx r.2) (idx r.1))
  let init := (Vector.ofFn (fun i : Fin W => i), Vector.ofFn (fun i : Fin W => i))
  let data (p : Vector (Fin W) W × Vector (Fin W) W) :=
    (vectorNumbers p.1, vectorNumbers p.2)
  have hStep (p : Vector (Fin W) W × Vector (Fin W) W) (r) :
      data (step p r) = setPermTable (W, order) (data p) r := by
    change (vectorNumbers (p.1.set (idx r.1) (idx r.2)),
      vectorNumbers (p.2.set (idx r.2) (idx r.1))) = _
    rw [vectorNumbers_set p.1 (idx r.1) (idx r.2), vectorNumbers_set p.2 (idx r.2) (idx r.1)]
    simp only [setPermTable, data, W, idx, slotIndex_val, reversePortWithin_eq]
  have hFold (l : List DemandData) (p : Vector (Fin W) W × Vector (Fin W) W) :
      data (l.foldl step p) = l.foldl (setPermTable (W, order)) (data p) := by
    induction l generalizing p with
    | nil => rfl
    | cons r rest ih => simp only [List.foldl_cons, ih, hStep]
  have hInit : data init = (List.range W, List.range W) := by
    change (vectorNumbers (Vector.ofFn id), vectorNumbers (Vector.ofFn id)) = _
    simp only [vectorNumbers_ofFn, id_eq]
    have hR : (List.ofFn (fun i : Fin W => i.val)) = List.range W :=
      List.ext_getElem (by simp) (by intro i hi hj; simp)
    rw [hR]
  have hChecked : checkedPermutation (pairs.foldl step init).1 (pairs.foldl step init).2 = some π := by
    unfold completePermutation at h
    simp only [← Array.foldl_toList, Array.toList_append,
      Array.toList_map] at h
    have hPairs : pairs = ds.toList.map (fun w => (w.target, w.source)) ++
        ((List.range W).filter (fun i => !(ds.map (fun w => (w.target, w.source))).any
          (fun p => p.1 == i))).zip
        ((List.range W).filter (fun i => !(ds.map (fun w => (w.target, w.source))).any
          (fun p => p.2 == i))) := by
      simp only [pairs, completePairs, unassigned, List.map_map, ← Array.any_toList, Array.toList_map, List.any_map,
        W, WireDemand.asData, Function.comp_def, Prod.swap]
    rw [hPairs]
    exact h
  change pairs.foldl (setPermTable (W, order)) (List.range W, List.range W) = _
  rw [← hInit, ← hFold]
  exact (permTable_of_checkedPermutation hChecked).symm

abbrev ChildTableInput := ℕ × Bool × List Bool × List ℕ

abbrev encChildTableInput : ChildTableInput ↪ List Bool :=
  encProd encUnary (encProd encBool (encProd encTableBits (encList encUnary)))

/-- Read one port of a child after undoing its parent's outer switches. -/
def childPortNumber (d : ChildTableInput) (port : ℕ) : ℕ :=
  let crossed := d.2.1 != d.2.2.1.getD port false
  d.2.2.2.getD (port + if crossed then d.1 else 0) 0 % d.1

def childTable (d : ChildTableInput) : List ℕ :=
  (List.range d.1).map (childPortNumber d)

private theorem childPortNumber_polyTime : ComputableInPolyTime
    (fun p : ChildTableInput × ℕ => childPortNumber p.1 p.2)
    (encProd encChildTableInput encUnary) encUnary := by
  let hp := fst encChildTableInput encUnary
  let hI := snd encChildTableInput encUnary
  let hHalf := hp.fst'
  let hCtrl := listGetDWithInput hp.snd'.snd'.fst' hI false
  have xor : ComputableInPolyTime (fun p : Bool × Bool => p.1 != p.2)
      (encProd encBool encBool) encBool := of_finite _
  let hCross := xor.comp (hp.snd'.fst'.prod hCtrl)
  let hSwitchPort := unary_add' hI (ite' hCross hHalf (const 0))
  exact unary_mod' (listGetDWithInput hp.snd'.snd'.snd' hSwitchPort 0) hHalf

theorem childTable_polyTime : ComputableInPolyTime childTable encChildTableInput (encList encUnary) :=
  mapWith childPortNumber_polyTime id'
    (range.comp (fst encUnary (encProd encBool (encProd encTableBits (encList encUnary)))))

private theorem childTable_eq {k : ℕ} (π : Equiv.Perm (Fin (2 ^ (k + 1))))
    (cfg : Vector Bool (2 ^ k)) (side : Bool) :
    childTable (2 ^ k, side, cfg.toList, (permTable π).1) =
      vectorNumbers (Vector.ofFn fun p =>
        ⟨(π (switchPort cfg side p)).val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) := by
  rw [vectorNumbers_ofFn]
  apply List.ext_getElem (by simp [childTable])
  intro i hi hj
  have hI : i < 2 ^ k := by simpa [childTable] using hi
  have hRead : cfg.toList.getD i false = cfg.get ⟨i, hI⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa using hI)]
    simp [Vector.get]
  let addr := switchPort cfg side ⟨i, hI⟩
  have hA : i + (if side != cfg.get ⟨i, hI⟩ then 2 ^ k else 0) = addr.val := rfl
  simp only [childTable, List.getElem_map, List.getElem_range, List.getElem_ofFn, childPortNumber,
    hRead, hA]
  rw [List.getD_eq_getElem _ _ (by simp [permTable])]
  simp only [permTable, List.getElem_ofFn]
  rfl

/-- One level of the numbered builder reproduces the two checked child tables. -/
theorem childTables_spec {k : ℕ} {π : Equiv.Perm (Fin (2 ^ (k + 1)))}
    {i o : Vector Bool (2 ^ k)} {side : Bool} {child : Equiv.Perm (Fin (2 ^ k))}
    (h : childPermutation π o i side = some child) :
    (childTable (2 ^ k, side, o.toList, (permTable π).1),
      childTable (2 ^ k, side, i.toList, (permTable π).2)) = permTable child := by
  change (childTable (2 ^ k, side, o.toList, (permTable π).1),
      childTable (2 ^ k, side, i.toList, (permTable π.symm).1)) = _
  rw [childTable_eq π, childTable_eq π.symm]
  exact (permTable_of_checkedPermutation h).symm

theorem childTable_length (d : ChildTableInput) : (childTable d).length = d.1 := by
  simp [childTable]

theorem childTable_port_lt {d : ChildTableInput} (h : 0 < d.1) {p : ℕ} (hp : p ∈ childTable d) :
    p < d.1 := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact Nat.mod_lt _ h

end Obfuscation.Universal

end
