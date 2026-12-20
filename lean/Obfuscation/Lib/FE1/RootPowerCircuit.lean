module

public import Obfuscation.Defs.FE1.OrderRoot
public import Obfuscation.Lib.FE1.SelectiveScalarWord
import Obfuscation.Lib.FE1.PatternEvaluationLaw
import Obfuscation.Lib.FE1.SimulationBitCircuits
import Obfuscation.Lib.TrackC.QuadViewCircuits

/-!
Outside Lean: Mathlib finite-set/cardinality and summation facts
(`Fintype.equivFin`, `Fintype.card_coe`, `Nat.cast_sum`, `Fin.cons_self_tail`)
and cslib-frontier's `BitString.bitEquiv` and `BitString.toNat_equivBitVec_eq_equivFin`.
Checks bounded circuits for the honest root powers with the entire slot array live.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Sharing Routing ExpGarbling OpenPower

variable {α : Type} {input κ q ellP W h S₀ XLen : ℕ}
  {F : def_pairing} {src : α → def_bits input}

abbrev rootColumnPowerWidth (F : def_pairing) (κ q ellP W h S₀ : ℕ) : ℕ :=
  (2 * wB ellP) * F.elementLength .two κ +
    rootColumnCount q ellP W h S₀ * F.elementLength .two κ

def encodeRootColumnPowers {d : F.Desc κ} (powers : RootColumnPowers F κ q ellP W h S₀ d) :
    def_bits (rootColumnPowerWidth F κ q ellP W h S₀) :=
  bitsAppend (encodeGroupMatrix F κ .two d powers.matrixPower)
    (quadEncodeVector (F.encode .two κ d) (powers.columnPower ∘ (rootColumnOrdinal q ellP W h S₀).symm))

/-- A truth table over a bounded number of live bits expands into one multiplexer per branch. -/
private theorem fixedTable_computes {m : ℕ} (args : α → def_bits m) (f : def_bits m → Bool)
    (reads : ∀ i : Fin m, QuadComputes src (fun x (_ : Fin 1) => args x i) 0) :
    QuadComputes src (fun x (_ : Fin 1) => f (args x)) (5 * 2 ^ m - 4) := by
  induction m with
  | zero =>
    have h := QuadComputes.const (src := src) (fun _ : Fin 1 => f (fun _ => false))
    refine (h.eq_output (fun a => ?_)).budget (by decide)
    have heq : (fun _ : Fin 0 => false) = args a := funext fun i => i.elim0
    rw [heq]
  | succ m ih =>
    let tail (x : α) : def_bits m := fun i => args x i.succ
    have ht := ih tail (fun w => f (Fin.cons true w)) (fun i => reads i.succ)
    have hf := ih tail (fun w => f (Fin.cons false w)) (fun i => reads i.succ)
    refine ((reads 0).mux ht hf |>.eq_output (fun x => ?_)).budget ?_
    · have hTail : Fin.cons (α := fun _ => Bool) (args x 0) (tail x) = args x :=
        Fin.cons_self_tail (args x)
      by_cases hx : args x 0 = true
      · rw [ite_eq_left hx, ← hx, hTail]
      · have hx' : args x 0 = false := Bool.eq_false_of_not_eq_true hx
        rw [ite_eq_right hx, ← hx', hTail]
    · rw [pow_succ]
      have hp : 0 < 2 ^ m := Nat.two_pow_pos _
      omega

private theorem templateBit_computes (data : SharingPublic q ellP W h S₀ XLen)
    (inputShares : SharingInputShares XLen (h + 1))
    (slot : α → OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q))
    (reads : ∀ r : TemplateOutputRead q ellP W h S₀,
      QuadComputes src (fun x (_ : Fin 1) => readTemplateOutput (slot x) r) 0)
    (cell : SharingCell (M q)) (template : Template q ellP W h S₀) :
    QuadComputes src (fun x (_ : Fin 1) => BitString.bitEquiv (templateValue data inputShares (slot x) cell template)) 316 := by
  classical
  let addrs := templateOutputReads data cell template
  let e := Fintype.equivFin ↥addrs
  let args (x : α) : def_bits (Fintype.card ↥addrs) := fun i => readTemplateOutput (slot x) (e.symm i).val
  let retape (w : def_bits (Fintype.card ↥addrs)) :
      OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q) := fun u typ col row =>
    if hr : (u, typ, (row, col)) ∈ addrs then w (e ⟨(u, typ, (row, col)), hr⟩) else false
  let table (w : def_bits (Fintype.card ↥addrs)) :=
    BitString.bitEquiv (templateValue data inputShares (retape w) cell template)
  refine (fixedTable_computes args table (fun i => reads (e.symm i).val) |>.eq_output (fun x => ?_)).budget ?_
  · suffices heq : templateValue data inputShares (retape (args x)) cell template =
        templateValue data inputShares (slot x) cell template by
      exact congrArg (fun z => fun _ : Fin 1 => BitString.bitEquiv z) heq
    apply templateValue_dependsOn_reads
    · intro r hr
      rcases r with ⟨u, typ, row, col⟩
      change (u, typ, row, col) ∈ addrs at hr
      simp only [retape, readTemplateOutput, dite_eq_left hr, args, Equiv.symm_apply_apply]
    · intro _ _
      rfl
  · have hSize : Fintype.card ↥addrs ≤ 6 := by
      rw [Fintype.card_coe]
      exact templateOutputReads_card_le_six data cell template
    have hpow : 2 ^ Fintype.card ↥addrs ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hSize
    omega

theorem rootEmissionPower_computes (K : QuadProcessor F κ src) {b : α → ZMod 2} {cost : ℕ}
    (hb : QuadComputes src (fun x (_ : Fin 1) => BitString.bitEquiv (b x)) cost) :
    K.GroupComputes .two (fun x => bracketElement F .two κ (K.desc x) ((b x).val : K.Scalar x))
      (cost + 4 * quadProcessorUnit F κ + 4 * F.elementLength .two κ) := by
  let U := quadProcessorUnit F κ
  have one := K.bracket .two K.scalarOne
  have zero := K.groupZero .two
  refine ((hb.mux one zero).eq_output (fun x => ?_)).budget ?_
  · cases hx : BitString.bitEquiv (b x)
    · have h : b x = 0 := BitString.bitEquiv.injective (hx.trans (rfl : false = BitString.bitEquiv 0))
      simp only [h, Bool.false_eq_true, ite_false, ZMod.val_zero, Nat.cast_zero, bracketElement, zero_smul]
    · have h : b x = 1 := BitString.bitEquiv.injective (hx.trans (rfl : true = BitString.bitEquiv 1))
      simp only [h, ite_true, ZMod.val_one, Nat.cast_one]
  · change cost + (U + 2 * U) + U + 4 * _ ≤ _
    omega

abbrev rootWordDrawCost (F : def_pairing) (κ width : ℕ) : ℕ :=
  F.gateBound κ + (F.scalarLength κ + width * (22 * (F.scalarLength κ + 1) + 3))

private theorem maskPower_computes (K : QuadProcessor F κ src)
    (slot : α → OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q))
    (reads : ∀ r : TemplateOutputRead q ellP W h S₀,
      QuadComputes src (fun x (_ : Fin 1) => readTemplateOutput (slot x) r) 0)
    (opening : OpeningIndex q ellP) :
    K.GroupComputes .two
      (fun x => maskPower F .two κ (K.desc x) (maskValue (ellP := ellP) (W := W) (maskWords (slot x) opening)))
      ((h + 1) * (rootWordDrawCost F κ (maskWidth ellP W) + quadProcessorUnit F κ) + 2 * quadProcessorUnit F κ) := by
  let w (u : Fin (h + 1)) (x : α) := maskWords (slot x) opening u
  have hWord (u : Fin (h + 1)) : QuadComputes src (w u) 0 := by
    let addr (j : Fin (maskWidth ellP W)) : TemplateOutputRead q ellP W h S₀ :=
      (u, maskSlot (slotPrefixFits q ellP W h S₀) (maskType opening.2 j), opening.1)
    have rwires := QuadComputes.family_uniform
      (fun j : Fin (maskWidth ellP W) => fun x (_ : Fin 1) => readTemplateOutput (slot x) (addr j))
      (fun j => (j, 0)) (fun j => reads (addr j))
    refine (rwires.eq_output (fun x => ?_)).budget (by simp)
    funext j
    simp only [w, addr, Sharing.maskWords, readMaskWord, readTemplateOutput, pattern_grid_column, pattern_grid_row]
  let scalar (u : Fin (h + 1)) (x : α) : K.Scalar x := modPDraw (w u x)
  have hScalar (u : Fin (h + 1)) : K.ScalarComputes (scalar u) (rootWordDrawCost F κ (maskWidth ellP W)) := by
    simpa only [Nat.zero_add] using K.scalarWord (hWord u)
  have hSum := K.scalarSum hScalar
  simp only [Fintype.card_fin] at hSum
  refine (K.bracket .two hSum).eq_output (fun x => ?_)
  dsimp only
  unfold maskPower maskValue
  rw [Nat.cast_sum]
  rfl

/-- The group description may be live. The plaintext, raw matrix bits and
global input split are fixed on this tape. -/
def honestRootPowers (K : QuadProcessor F κ src)
    (data : SharingPublic q ellP W h S₀ XLen)
    (rawB : def_bits (NB ellP)) (inputShares : SharingInputShares XLen (h + 1))
    (slot : α → OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q))
    (x : α) : RootColumnPowers F κ q ellP W h S₀ (K.desc x) :=
  RootColumnPowers.ofEmitted (sentB F κ (K.desc x) rawB)
    (sharingEmit data inputShares (slot x)) fun opening =>
      maskPower F .two κ (K.desc x) (maskValue (ellP := ellP) (W := W) (maskWords (slot x) opening))

def honestRootPowersCost (F : def_pairing) (κ q ellP W h S₀ : ℕ) : ℕ :=
  let U := quadProcessorUnit F κ
  let e := F.elementLength .two κ
  (2 * wB ellP) * (ellP + rootWordDrawCost F κ ellP + 2 * U) +
    rootColumnCount q ellP W h S₀ *
      (316 + 4 * U + 4 * e + ((h + 1) * (rootWordDrawCost F κ (maskWidth ellP W) + U) + 2 * U))

set_option maxRecDepth 2048 in
theorem honestRootPowers_computes (K : QuadProcessor F κ src)
    (data : SharingPublic q ellP W h S₀ XLen)
    (rawB : def_bits (NB ellP)) (inputShares : SharingInputShares XLen (h + 1))
    (slot : α → OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q))
    (reads : ∀ r : TemplateOutputRead q ellP W h S₀,
      QuadComputes src (fun x (_ : Fin 1) => readTemplateOutput (slot x) r) 0) :
    QuadComputes src (fun x => encodeRootColumnPowers (honestRootPowers K data rawB inputShares slot x))
      (honestRootPowersCost F κ q ellP W h S₀) := by
  let U := quadProcessorUnit F κ
  let e := F.elementLength .two κ
  let mCost := (h + 1) * (rootWordDrawCost F κ (maskWidth ellP W) + U) + 2 * U
  let sCost := 316 + 4 * U + 4 * e
  have hMatrix (i : Fin 2) (j : Fin (wB ellP)) :
      K.GroupComputes .two (fun x => sentB F κ (K.desc x) rawB i j)
        (ellP + rootWordDrawCost F κ ellP + 2 * U) := by
    let raw (k : Fin ellP) := rawB (rawBBitIndex i j k)
    have hs : K.ScalarComputes (fun x => modPDraw (p := F.order κ (K.desc x)) raw)
        (ellP + rootWordDrawCost F κ ellP) := by
      simpa only [Nat.add_assoc] using K.scalarWord (QuadComputes.const raw)
    refine (K.bracket .two hs).eq_output (fun x => ?_)
    simp only [sentB, def_bracket, matrixB, raw, modPDraw, wordValue, wordVector,
      BitString.toNat_equivBitVec_eq_equivFin]
  have hColumn (j : RootColumnIndex q ellP W h S₀) :
      K.GroupComputes .two (fun x => (honestRootPowers K data rawB inputShares slot x).columnPower j)
        (sCost + mCost) := by
    rcases j with ⟨cell, ⟨f, p, v⟩ | scalar⟩
    · exact (rootEmissionPower_computes K (templateBit_computes data inputShares slot reads cell (.inl (f,p,v)))).budget
        (Nat.le_add_right ..)
    · exact (maskPower_computes K slot reads (cell, scalar)).budget (Nat.le_add_left ..)
  exact (K.groupMatrix hMatrix).append (K.groupVector fun j => hColumn ((rootColumnOrdinal _ _ _ _ _).symm j))

end Obfuscation.FE1

end
