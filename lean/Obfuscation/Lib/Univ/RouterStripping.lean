module

public import Obfuscation.Lib.Univ.SlotPermutation

@[expose] public section

namespace Obfuscation.Universal

/-- The side and index of a port in the pinned half-to-half convention. -/
def halfSide {k : ℕ} (p : Fin (2 ^ (k + 1))) : Bool :=
  decide (2 ^ k ≤ p.val)

def halfIndex {k : ℕ} (p : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨p.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

def halfPort {k : ℕ} (side : Bool) (index : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  switchPort (Vector.replicate (2 ^ k) false) side index

@[simp] theorem switchPort_halfIndex {k : ℕ} (cfg : Vector Bool (2 ^ k))
    (side : Bool) (index : Fin (2 ^ k)) : halfIndex (switchPort cfg side index) = index := by
  apply Fin.ext
  change (index.val + (if side != cfg.get index then 2 ^ k else 0)) % 2 ^ k = index.val
  split
  · simp [Nat.mod_eq_of_lt index.isLt]
  · simp [Nat.mod_eq_of_lt index.isLt]

@[simp] theorem switchPort_halfSide {k : ℕ} (cfg : Vector Bool (2 ^ k))
    (side : Bool) (index : Fin (2 ^ k)) : halfSide (switchPort cfg side index) =
      (side != cfg.get index) := by
  have hi := index.isLt
  change decide (2 ^ k ≤ index.val + (if side != cfg.get index then 2 ^ k else 0)) = _
  cases (side != cfg.get index) <;> simp

@[simp] theorem halfPort_halfIndex {k : ℕ} (side : Bool) (index : Fin (2 ^ k)) :
    halfIndex (halfPort side index) = index := switchPort_halfIndex ..

@[simp] theorem halfPort_halfSide {k : ℕ} (side : Bool) (index : Fin (2 ^ k)) :
    halfSide (halfPort side index) = side := by
  rw [halfPort, switchPort_halfSide]
  cases side <;> simp [Vector.get]

theorem halfPort_eta {k : ℕ} (port : Fin (2 ^ (k + 1))) :
    halfPort (halfSide port) (halfIndex port) = port := by
  apply Fin.ext
  have hPower : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  have hLt : port.val < 2 ^ k * 2 := hPower ▸ port.isLt
  change (port.val % 2 ^ k + (if decide (2 ^ k ≤ port.val) !=
    (Vector.replicate (2 ^ k) false).get (halfIndex port) then 2 ^ k else 0)) = _
  have hBit : (Vector.replicate (2 ^ k) false).get (halfIndex port) = false := by simp [Vector.get]
  rw [hBit]
  by_cases h : 2 ^ k ≤ port.val
  · have hMod : port.val % 2 ^ k = port.val - 2 ^ k :=
      (Nat.mod_eq_sub_mod h).trans (Nat.mod_eq_of_lt (by omega))
    simp [h, hMod]
  · have hMod := Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)
    simp [h, hMod]

/-- One layer flips the side of each pair according to its switch bit. -/
def applyHalfLayer {k : ℕ} (cfg : Vector Bool (2 ^ k)) (p : Fin (2 ^ (k + 1))) :
    Fin (2 ^ (k + 1)) :=
  switchPort cfg (halfSide p) (halfIndex p)

@[simp] theorem applyHalfLayer_index {k : ℕ} (cfg : Vector Bool (2 ^ k)) (p : Fin (2 ^ (k + 1))) :
    halfIndex (applyHalfLayer cfg p) = halfIndex p :=
  switchPort_halfIndex ..

@[simp] theorem applyHalfLayer_port {k : ℕ} (cfg : Vector Bool (2 ^ k))
    (side : Bool) (index : Fin (2 ^ k)) :
    applyHalfLayer cfg (halfPort side index) = switchPort cfg side index := by
  simp [applyHalfLayer]

theorem applyHalfLayer_self {k : ℕ} (cfg : Vector Bool (2 ^ k)) (p : Fin (2 ^ (k + 1))) :
    applyHalfLayer cfg (applyHalfLayer cfg p) = p := by
  unfold applyHalfLayer
  rw [switchPort_halfIndex, switchPort_halfSide]
  have hCancel :
      ((halfSide p != cfg.get (halfIndex p)) != cfg.get (halfIndex p)) = halfSide p := by
    cases halfSide p <;> cases cfg.get (halfIndex p) <;> rfl
  calc
    _ = halfPort (halfSide p) (halfIndex p) := by
      apply Fin.ext
      simp only [switchPort, hCancel, halfPort]
      cases halfSide p <;> simp [Vector.get]
    _ = p := halfPort_eta p

def halfLayer {k : ℕ} (cfg : Vector Bool (2 ^ k)) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
  ⟨applyHalfLayer cfg, applyHalfLayer cfg, applyHalfLayer_self cfg, applyHalfLayer_self cfg⟩

/-- Remove the two outer layers in their destination-to-source order. -/
def stripLayers {k : ℕ} (π : Equiv.Perm (Fin (2 ^ (k + 1))))
    (outSwitches inSwitches : Vector Bool (2 ^ k)) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
  (halfLayer outSwitches).trans (π.trans (halfLayer inSwitches))

/-- Half preservation is sufficient for the actual vector implementation of child restriction. -/
theorem childPermutation_spec {k : ℕ} (π : Equiv.Perm (Fin (2 ^ (k + 1))))
    (outSwitches inSwitches : Vector Bool (2 ^ k)) (side : Bool)
    (hSplit : ∀ p, halfSide (stripLayers π outSwitches inSwitches p) = halfSide p) :
    ∃ child, childPermutation π outSwitches inSwitches side = some child ∧
      ∀ i, halfPort side (child i) = stripLayers π outSwitches inSwitches (halfPort side i) := by
  let M := stripLayers π outSwitches inSwitches
  let img := Vector.ofFn (fun port => halfIndex (π (switchPort outSwitches side port)))
  let inv := Vector.ofFn (fun port => halfIndex (π.symm (switchPort inSwitches side port)))
  have himg (port : Fin (2 ^ k)) : img.get port = halfIndex (M (halfPort side port)) := by
    simp only [img, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    change halfIndex (π (switchPort outSwitches side port)) =
      halfIndex (applyHalfLayer inSwitches (π (applyHalfLayer outSwitches (halfPort side port))))
    rw [applyHalfLayer_index, applyHalfLayer_port]
  have hinv (port : Fin (2 ^ k)) : inv.get port = halfIndex (M.symm (halfPort side port)) := by
    simp only [inv, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
    change halfIndex (π.symm (switchPort inSwitches side port)) =
      halfIndex (applyHalfLayer outSwitches (π.symm (applyHalfLayer inSwitches (halfPort side port))))
    rw [applyHalfLayer_index, applyHalfLayer_port]
  have hLift (port : Fin (2 ^ k)) : halfPort side (img.get port) = M (halfPort side port) := by
    rw [himg]
    calc
      _ = halfPort (halfSide (M (halfPort side port))) (halfIndex (M (halfPort side port))) :=
        congrArg (fun b => halfPort b (halfIndex (M (halfPort side port))))
          ((hSplit (halfPort side port)).trans (halfPort_halfSide _ _)).symm
      _ = _ := halfPort_eta _
  have hLiftInv (port : Fin (2 ^ k)) : halfPort side (inv.get port) = M.symm (halfPort side port) := by
    have hSide' (p : Fin (2 ^ (k + 1))) : halfSide (M.symm p) = halfSide p := by
      have h := hSplit (M.symm p)
      change halfSide (M (M.symm p)) = _ at h
      simpa only [M.apply_symm_apply] using h.symm
    rw [hinv]
    calc
      _ = halfPort (halfSide (M.symm (halfPort side port))) (halfIndex (M.symm (halfPort side port))) :=
        congrArg (fun b => halfPort b (halfIndex (M.symm (halfPort side port))))
          ((hSide' (halfPort side port)).trans (halfPort_halfSide _ _)).symm
      _ = _ := halfPort_eta _
  have hl (p : Fin (2 ^ k)) : inv.get (img.get p) = p := by
    rw [hinv, hLift, M.symm_apply_apply, halfPort_halfIndex]
  have hr (p : Fin (2 ^ k)) : img.get (inv.get p) = p := by
    rw [himg, hLiftInv, M.apply_symm_apply, halfPort_halfIndex]
  let child : Equiv.Perm (Fin (2 ^ k)) := ⟨img.get, inv.get, hl, hr⟩
  refine ⟨child, ?_, hLift⟩
  change checkedPermutation img inv = some child
  unfold checkedPermutation
  rw [dite_eq_left (And.intro hl hr)]

end Obfuscation.Universal

end
