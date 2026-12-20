module

public import Obfuscation.Lib.Univ.RouteProgramPrint
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds (benesRoute)

/-- The switch on a sum representation of the two halves. -/
def applySumLayer {m : ℕ} (s : Fin m → Bool) : Fin m ⊕ Fin m → Fin m ⊕ Fin m
  | .inl j => if s j then .inr j else .inl j
  | .inr j => if s j then .inl j else .inr j

def halfSum (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) ⊕ Fin (2 ^ k) :=
  (finCongr (by rw [pow_succ, Nat.mul_two])).trans finSumFinEquiv.symm

private theorem halfSum_port (k : ℕ) (side : Bool) (j : Fin (2 ^ k)) :
    halfSum k (halfPort side j) = if side then .inr j else .inl j := by
  apply (halfSum k).symm.injective
  rw [Equiv.symm_apply_apply]
  cases side <;> apply Fin.ext <;>
    simp [halfSum, halfPort, switchPort, Vector.get]

private theorem halfSum_side {k : ℕ} (p : Fin (2 ^ (k + 1))) :
    (halfSum k p).isRight = halfSide p := by
  conv_lhs => rw [← halfPort_eta p]
  rw [halfSum_port]
  cases halfSide p <;> rfl

private theorem layer_sum {k : ℕ} (cfg : Vector Bool (2 ^ k)) (p : Fin (2 ^ (k + 1))) :
    halfSum k (applyHalfLayer cfg p) = applySumLayer cfg.get (halfSum k p) := by
  obtain ⟨j, b, rfl⟩ : ∃ j b, p = halfPort b j := ⟨_, _, (halfPort_eta p).symm⟩
  rw [applyHalfLayer_port, halfSum_port, ← halfPort_eta (switchPort cfg b j),
    switchPort_halfIndex, switchPort_halfSide, halfSum_port]
  cases b <;> cases h : cfg.get j <;> simp [applySumLayer, h]

def sumPerm {k : ℕ} (π : Equiv.Perm (Fin (2 ^ (k + 1)))) :
    Equiv.Perm (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
  (halfSum k).symm.trans (π.trans (halfSum k))

def numberedOrbit {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun k : Fin n => g^[k.val] x

def numberedOrbitMin {n : ℕ} (hn : 0 < n) (g : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (numberedOrbit g x).min' ⟨x, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

/-- Alternating-orbit coloring in sum coordinates, with minima taken in the port order. -/
def sumRouteColor {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m)) :
    Fin m ⊕ Fin m → Bool :=
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let swap := e.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans e)
  let p := e.symm.trans (π.trans e)
  let walk := swap.trans (p.trans (swap.trans p.symm))
  fun u => decide (numberedOrbitMin (by omega) walk (e u) < numberedOrbitMin (by omega) walk (swap (e u)))

private theorem pair_sum {m : ℕ} (u : Fin m ⊕ Fin m) :
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (by omega))
    pairedPort (e u) = e (Sum.swap u) := by
  intro e
  apply Fin.ext
  cases u with
  | inl i =>
    have hi := i.isLt
    change flipHalf m i.val = m + i.val
    simp [flipHalf, hi, Nat.add_comm]
  | inr i =>
    change flipHalf m (m + i.val) = i.val
    simp [flipHalf]

private theorem number_permTable {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin a)) :
    permTable ((finCongr h).symm.trans (π.trans (finCongr h))) = permTable π := by
  subst b
  rfl

private theorem orbitMin_transport {a b : ℕ} (e : Fin a ≃ Fin b)
    (he : ∀ z, (e z).val = z.val) (p : 0 < a) (π : Equiv.Perm (Fin a)) (x : Fin a)
    {half : ℕ} (hB : b = 2 * half) (σ : Equiv.Perm (Fin (2 * half)))
    (h : ∀ z, (finCongr hB) (e (π z)) = pairedWalk σ ((finCongr hB) (e z))) :
    (numberedOrbitMin p π x).val = ((finiteOrbit σ ((finCongr hB) (e x))).min'
      (finiteOrbit_nonempty σ ((finCongr hB) (e x)))).val := by
  subst b
  let y := e x
  have hIter (j : ℕ) :
      e (π^[j] x) = (pairedWalk σ)^[j] y := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (h _).trans (congrArg (pairedWalk σ) ih)
  change ((numberedOrbit π x).min' _).val = ((finiteOrbit σ y).min' _).val
  apply Nat.le_antisymm
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
        (Finset.min'_mem (finiteOrbit σ y) (finiteOrbit_nonempty σ y))
    have hm := Finset.min'_le (numberedOrbit π x) (π^[((e.symm i).val)] x)
      (Finset.mem_image.mpr ⟨e.symm i, Finset.mem_univ _, rfl⟩)
    have hIndex := he (e.symm i)
    rw [e.apply_symm_apply] at hIndex
    change _ ≤ (π^[(e.symm i).val] x).val at hm
    refine hm.trans_eq ?_
    rw [← he (π^[(e.symm i).val] x), hIter, ← hIndex, hi]
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
        (Finset.min'_mem (numberedOrbit π x) (by
          exact ⟨x, Finset.mem_image.mpr ⟨⟨0, p⟩, Finset.mem_univ _, rfl⟩⟩))
    have hm := Finset.min'_le (finiteOrbit σ y) ((pairedWalk σ)^[(e i).val] y)
      (Finset.mem_image.mpr ⟨e i, Finset.mem_univ _, rfl⟩)
    change _ ≤ ((pairedWalk σ)^[(e i).val] y).val at hm
    refine hm.trans_eq ?_
    rw [he, ← hIter, he, hi]

private theorem numberedColor_sum {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m))
    (u : Fin m ⊕ Fin m) :
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (by omega))
    sumRouteColor hm π u = routeColor m (permTable (e.symm.trans (π.trans e))) (e u).val := by
  intro e
  let ec : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
  let en : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let flip := Equiv.sumComm (Fin m) (Fin m)
  let swap := en.symm.trans (flip.trans en)
  let pn := en.symm.trans (π.trans en)
  let g := swap.trans (pn.trans (swap.trans pn.symm))
  let σ := e.symm.trans (π.trans e)
  have hEc (p : Fin (m + m)) :
      ec (g p) = pairedWalk σ (ec p) := by
    obtain ⟨v, rfl⟩ := en.surjective p
    change ec (g (en v)) = pairedWalk σ (e v)
    have hg : ec (g (en v)) = e (π.symm (flip (π (flip v)))) := by
      simp [g, pn, swap, e, ec, en]
    rw [hg, pairedWalk, pair_sum]
    have hImg : σ (e v.swap) = e (π (flip v)) := by simp [σ, flip]
    rw [hImg]
    rw [pair_sum]
    change e (π.symm (flip (π (flip v)))) = σ.symm (e (flip (π (flip v))))
    apply σ.injective
    simp [σ]
  have hMin (v : Fin m ⊕ Fin m) : (numberedOrbitMin (by omega) g (en v)).val =
      ((finiteOrbit σ (e v)).min' (finiteOrbit_nonempty σ (e v))).val := by
    exact orbitMin_transport ec (fun _ => rfl) (by omega) g (en v) rfl σ hEc
  rw [routeColor_eq_finiteOrbit, pair_sum]
  unfold sumRouteColor
  change decide (numberedOrbitMin (by omega) g (en u) < numberedOrbitMin (by omega) g (swap (en u))) = _
  have hSwap : swap (en u) = en (flip u) := by simp [swap]
  rw [hSwap]
  change decide ((numberedOrbitMin (by omega) g (en u)).val <
    (numberedOrbitMin (by omega) g (en (flip u))).val) = _
  rw [hMin, hMin]
  rfl

private theorem numberedColor_halfSum {k : ℕ} (π : Equiv.Perm (Fin (2 ^ (k + 1)))) (p : Fin (2 ^ (k + 1))) :
    sumRouteColor (Nat.two_pow_pos k) (sumPerm π) (halfSum k p) =
      routeColor (2 ^ k) (permTable π) p.val := by
  let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 * 2 ^ k) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hComp : (halfSum k).trans e = finCongr h := by
    ext v
    simp [halfSum, e]
  have hPerm : e.symm.trans ((sumPerm π).trans e) =
      (finCongr h).symm.trans (π.trans (finCongr h)) := by
    have he : e = (halfSum k).symm.trans (finCongr h) := by rw [← hComp]; ext v; simp
    rw [he]
    ext v
    simp [sumPerm]
  have hPort : (e (halfSum k p)).val = p.val :=
    congrArg Fin.val (congrFun (congrArg Equiv.toFun hComp) p)
  have hc := numberedColor_sum (Nat.two_pow_pos k) (sumPerm π) (halfSum k p)
  change _ = routeColor (2 ^ k) (permTable (e.symm.trans ((sumPerm π).trans e))) (e (halfSum k p)).val at hc
  rw [hPerm, number_permTable, hPort] at hc
  exact hc


private theorem applySumLayer_side {m : ℕ} (color : Fin m ⊕ Fin m → Bool)
    (hFlip : ∀ u, color u.swap = !color u) (u : Fin m ⊕ Fin m) :
    (applySumLayer (fun j => color (.inl j)) u).isRight = color u := by
  cases u with
  | inl j =>
    cases h : color (.inl j) <;> simp [applySumLayer, h]
  | inr j =>
    have hPair : color (.inr j) = !color (.inl j) := hFlip (.inl j)
    cases h : color (.inl j) <;> simp [applySumLayer, h, hPair]

private theorem applySumLayer_self {m : ℕ} (s : Fin m → Bool) (u : Fin m ⊕ Fin m) :
    applySumLayer s (applySumLayer s u) = u := by
  cases u with
  | inl j => cases h : s j <;> simp [applySumLayer, h]
  | inr j => cases h : s j <;> simp [applySumLayer, h]

/-- The coloring flips on both kinds of pairing edge. -/
def SumRouteColorLaw : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (π : Equiv.Perm (Fin m ⊕ Fin m)) (u : Fin m ⊕ Fin m),
    sumRouteColor hm π u.swap = !sumRouteColor hm π u ∧
      sumRouteColor hm π (π.symm (π u).swap) = !sumRouteColor hm π u

/-- The outer input and output settings in sum coordinates. -/
structure BenesOuterSwitchLaw : Prop where
  input (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2)))) (j : Fin (2 ^ (k + 1))) :
    (routeInputSwitches k π).get j =
      sumRouteColor (Nat.two_pow_pos (k + 1)) (sumPerm π) ((sumPerm π).symm (.inl j))
  output (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2)))) (j : Fin (2 ^ (k + 1))) :
    (routeOutputSwitches k π).get j =
      sumRouteColor (Nat.two_pow_pos (k + 1)) (sumPerm π) (.inl j)

private theorem stripping_of_coloring (hOuter : BenesOuterSwitchLaw) (hColor : SumRouteColorLaw) :
    RouteStrippingLaw := by
  intro k π p
  let P := sumPerm π
  let color := sumRouteColor (Nat.two_pow_pos (k + 1)) P
  let out := applySumLayer fun j => color (.inl j)
  let incoming := applySumLayer fun j => color (P.symm (.inl j))
  have hSwap (u) : color u.swap = !color u := (hColor _ _ P u).1
  have hConj (u) : color (P.symm u.swap) = !color (P.symm u) := by
    simpa only [P.apply_symm_apply] using (hColor _ _ P (P.symm u)).2
  have hIn (u) : (incoming u).isRight = color (P.symm u) :=
    applySumLayer_side (color ∘ P.symm) hConj u
  have hOut (u) : color (out u) = u.isRight := by
    have h := applySumLayer_side color hSwap (out u)
    exact (applySumLayer_self (fun j => color (.inl j)) u ▸ h).symm
  rw [← halfSum_side, ← halfSum_side p]
  change (halfSum (k+1) (applyHalfLayer (routeInputSwitches k π)
    (π (applyHalfLayer (routeOutputSwitches k π) p)))).isRight = _
  rw [layer_sum]
  have hPerm (x) : halfSum (k+1) (π x) = P (halfSum (k+1) x) := by simp [P, sumPerm]
  rw [hPerm, layer_sum, funext (hOuter.input k π), funext (hOuter.output k π)]
  exact (hIn _).trans ((congrArg color (P.symm_apply_apply _)).trans (hOut _))

private theorem routeBits_of_outer
    (hBase : ∀ π : Equiv.Perm (Fin (2 ^ 1)),
      (Array.ofFn (benesRoute 1 π)).toList = [decide ((permTable π).1.getD 0 0 ≠ 0)])
    (hOuter : BenesOuterSwitchLaw) :
    RouteBitLaw := by
  refine ⟨hBase, fun k π => ?_⟩
  constructor
  · apply List.ext_getElem (by simp [outerInputWord])
    intro j hj hj'
    let i : Fin (2 ^ (k + 1)) := ⟨j, by simpa using hj⟩
    have hj₀ : j < 2 ^ (k + 1) := i.isLt
    have hVal : (halfPort false i).val = j := by simp [halfPort, switchPort, Vector.get, i]
    have hFin : (halfSum (k + 1)) (halfPort false i) = .inl i := halfSum_port _ _ _
    have hPreimage : (sumPerm π).symm (.inl i) = (halfSum (k + 1)) (π.symm (halfPort false i)) := by
      rw [← hFin]
      simp [sumPerm]
    rw [Vector.getElem_toList, show (routeInputSwitches k π)[j] = (routeInputSwitches k π).get i from rfl,
      hOuter.input, hPreimage, numberedColor_halfSum]
    simp only [outerInputWord, List.getElem_map, List.getElem_range]
    have hj₁ : j < 2 ^ (k + 2) := hVal ▸ (halfPort false i).isLt
    rw [show (permTable π).2.getD j 0 = (π.symm (halfPort false i)).val from by
      simp only [permTable]
      rw [List.getD_eq_getElem _ _ (by simpa using hj₁), List.getElem_ofFn]
      exact congrArg (fun z => (π.symm z).val) (Fin.ext hVal.symm)]
  · apply List.ext_getElem (by simp [outerOutputWord])
    intro j hj hj'
    let i : Fin (2 ^ (k + 1)) := ⟨j, by simpa using hj⟩
    have hj₀ : j < 2 ^ (k + 1) := i.isLt
    have hVal : (halfPort false i).val = j := by simp [halfPort, switchPort, Vector.get, i]
    have hFin : (halfSum (k + 1)) (halfPort false i) = .inl i := halfSum_port _ _ _
    rw [Vector.getElem_toList, show (routeOutputSwitches k π)[j] = (routeOutputSwitches k π).get i from rfl,
      hOuter.output, ← hFin, numberedColor_halfSum]
    simp only [outerOutputWord, List.getElem_map, List.getElem_range, hVal]


/-- The recursion equations for the pinned route yield the numbered control words and permit
stripping the outer layers before each recursive call. -/
theorem routeLaws_of_coloring
    (hBase : ∀ π : Equiv.Perm (Fin (2 ^ 1)),
      (Array.ofFn (benesRoute 1 π)).toList = [decide ((permTable π).1.getD 0 0 ≠ 0)])
    (hOuter : BenesOuterSwitchLaw) (hColor : SumRouteColorLaw) : RouteBitLaw ∧ RouteStrippingLaw :=
  ⟨routeBits_of_outer hBase hOuter, stripping_of_coloring hOuter hColor⟩

end Obfuscation.Universal

end
