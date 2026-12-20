module

public import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Lib.Routing.Incidence
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product

/-!
Outside Lean: `CslibFrontier.Probability.Product` (`pi_map`, `pi_uniformOfFintype`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_map_equiv`,
`uniformOfFintype_pi_map_comp_embedding`), and Mathlib's `finProdFinEquiv`,
`Fin.addCases`, `Nat.mod_add_div` and `PMF.map_comp`.

Checks the projection of uniform wire tapes to independent active labels in
lem:exp-garbling-hybrid.
-/

public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing Cslib.Probability.PMF

/-- Recover a wire from the address used by the independent wire tape. -/
def garblingPositionAt {q : ℕ} (i : Fin (D q * siteCount q)) : Position q :=
  let pair := finProdFinEquiv.symm i
  ⟨Track.ofNumber pair.1, pair.2⟩

theorem garblingPositionAt_number {q : ℕ} (v : Position q) : garblingPositionAt v.number = v := by
  have address : finProdFinEquiv (v.track.number, v.site) = v.number := by
    apply Fin.ext
    rw [finProdFinEquiv_apply_val]
    change v.site.val + siteCount q * v.track.number.val = v.track.number.val * siteCount q + v.site.val
    ac_rfl
  rw [← address]
  unfold garblingPositionAt
  rw [finProdFinEquiv.symm_apply_apply]
  change (⟨Track.ofNumber v.track.number, v.site⟩ : Position q) = v
  rw [Track.ofNumber_number]

private def labelAddress (ellP : ℕ) (b : Bool) : Fin (ellM ellP) → Fin (wireCoinWidth ellP) :=
  Fin.addCases (fun k : Fin (2 * ellP) => labelCoinIndex b k.divNat k.modNat)
    (fun _ : Fin 1 => maskCoinIndex ellP)

private theorem labelCoinIndex_value {ellP : ℕ} (b : Bool) (k : Fin (2 * ellP)) :
    (labelCoinIndex b k.divNat k.modNat).val = k.val + if b then 2 * ellP else 0 := by
  simp only [labelCoinIndex, Fin.val_castSucc, finProdFinEquiv_apply_val]
  cases b
  · change k.val % ellP + ellP * (k.val / ellP + 2 * 0) = k.val + 0
    simpa only [Nat.mul_zero, Nat.add_zero] using Nat.mod_add_div k.val ellP
  · change k.val % ellP + ellP * (k.val / ellP + 2 * 1) = k.val + 2 * ellP
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, Nat.mul_one, Nat.mul_comm ellP 2]

private theorem labelAddress_injective (ellP : ℕ) (b : Bool) :
    Function.Injective (labelAddress ellP b) := by
  intro i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · intro h
    have hval := congrArg Fin.val h
    simp only [labelAddress, Fin.addCases_left, labelCoinIndex_value] at hval
    exact congrArg (Fin.castAdd 1) (Fin.ext (Nat.add_right_cancel hval))
  · intro h
    have hval := congrArg Fin.val h
    simp only [labelAddress, Fin.addCases_left, Fin.addCases_right, labelCoinIndex_value] at hval
    change a.val + (if b then 2 * ellP else 0) = 4 * ellP at hval
    have ha := a.isLt
    cases b <;> simp at hval <;> omega
  · intro h
    have hval := congrArg Fin.val h.symm
    simp only [labelAddress, Fin.addCases_left, Fin.addCases_right, labelCoinIndex_value] at hval
    change c.val + (if b then 2 * ellP else 0) = 4 * ellP at hval
    have hc := c.isLt
    cases b <;> simp at hval <;> omega
  · intro _
    exact congrArg (Fin.natAdd (2 * ellP)) (Subsingleton.elim a c)

private def flipColour (ellP : ℕ) (b : Bool) : Equiv.Perm (Label ellP) where
  toFun labelBits j := labelBits j ^^ Fin.addCases (fun _ : Fin (2 * ellP) => false) (fun _ : Fin 1 => b) j
  invFun labelBits j := labelBits j ^^ Fin.addCases (fun _ : Fin (2 * ellP) => false) (fun _ : Fin 1 => b) j
  left_inv labelBits := by
    funext j
    change ((labelBits j ^^ _) ^^ _) = _
    simp
  right_inv labelBits := by
    funext j
    change ((labelBits j ^^ _) ^^ _) = _
    simp

private def labelFromTape {ellP : ℕ} (b : Bool) (tape : def_bits (wireCoinWidth ellP)) : Label ellP :=
  flipColour ellP b (tape ∘ labelAddress ellP b)

private theorem labelFromTape_eq {q ellP : ℕ} (b : Bool) (coins : WireCoins q ellP) (v : Position q) :
    labelFromTape b (coins v) = label coins v b := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simp [labelFromTape, flipColour, labelAddress, label]
  · simp [labelFromTape, flipColour, labelAddress, label, wireMask, Bool.xor_comm]

private theorem labelFromTape_uniform (ellP : ℕ) (b : Bool) :
    (uniformOfFintype (def_bits (wireCoinWidth ellP))).map (labelFromTape b) =
      uniformOfFintype (Label ellP) := by
  let address : Fin (ellM ellP) ↪ Fin (wireCoinWidth ellP) :=
    ⟨labelAddress ellP b, labelAddress_injective ellP b⟩
  change (uniformOfFintype (def_bits (wireCoinWidth ellP))).map
    ((flipColour ellP b) ∘ fun tape j => tape (address j)) = _
  rw [← PMF.map_comp, uniformOfFintype_pi_map_comp_embedding, uniformOfFintype_map_equiv]

/-- Fixing the semantic values before drawing the tapes leaves independent fair active labels. -/
theorem garblingWordLaw_active {q ellP : ℕ} (values : Position q → Bool) :
    (garblingWordLaw q (wireCoinWidth ellP)).map (fun coins v => label coins v (values v)) =
      garblingWordLaw q (ellM ellP) := by
  let select := fun i : Fin (D q * siteCount q) => labelFromTape (ellP := ellP) (values (garblingPositionAt i))
  have choose (words : Fin (D q * siteCount q) → def_bits (wireCoinWidth ellP)) :
      (fun v => label (fun u => words u.number) v (values v)) = fun v => select v.number (words v.number) := by
    funext v
    dsimp only [select]
    rw [garblingPositionAt_number, labelFromTape_eq (coins := fun u => words u.number) (v := v)]
  have uniform : (uniformOfFintype (Fin (D q * siteCount q) → def_bits (wireCoinWidth ellP))).map
        (fun words i => select i (words i)) = uniformOfFintype (Fin (D q * siteCount q) → Label ellP) := by
    rw [← pi_uniformOfFintype, ← pi_map _ select]
    simp only [select, labelFromTape_uniform, pi_uniformOfFintype]
  have composition : (fun coins v => label coins v (values v)) ∘
      (fun (words : Fin (D q * siteCount q) → def_bits (wireCoinWidth ellP)) (v : Position q) =>
        words v.number) =
        (fun words (v : Position q) => words v.number) ∘ (fun words i => select i (words i)) := funext choose
  unfold garblingWordLaw
  rw [PMF.map_comp, composition, ← PMF.map_comp, uniform]

end Obfuscation.FE1

end
