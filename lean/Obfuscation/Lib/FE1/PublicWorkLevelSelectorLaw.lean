module

public import Obfuscation.Lib.FE1.PublicWorkSelectorAddressLaw

/-!
Checks that the full selector job list for a parsed level agrees with the
typed fold, including the specialized groups and every original address.
Outside Lean: Lean's heterogeneous equality elimination, finite-index
casts, and natural modulus on in-range values.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

open Cslib Cslib.Circuits SelectorNetwork Network

private theorem boundSelectorJobs_eq {β : Type} {F : def_pairing} {κ κ' ell ell' start base : ℕ}
    (R : WireAddresses β) (q : β) (T : SelectionInstructions) (P : Primitives) (positive : 0 < start)
    (old next : EncodedGroup F κ) (old' next' : EncodedGroup F κ')
    (W : ShareInputs F κ' T base) (fits : base ≤ start)
    (hκ : κ = κ') (hEll : ell = ell') (hOld : HEq old old') (hNext : HEq next next')
    (hTape : ∀ j, R.tape (q, j) = (W.tape j).val)
    (hRow : ∀ i b, R.row i (q, b.val) = (W.row i b).val)
    (hTwo : ∀ p b, R.baseTwo (q, (finProdFinEquiv p : Fin (T.grids * T.matchings)).val, b.val) = (W.baseTwo p b).val)
    (hOne : ∀ p i b, R.baseOne i (q, (finProdFinEquiv p : Fin (T.grids * T.matchings)).val, b.val) = (W.baseOne p i b).val) :
    rawSelectorJobs ell T P old next
      (R.bind (F := F) (κ := fun _ => κ) (n := fun _ => start) (S := fun _ => T) (fun _ => positive) q) =
      rawSelectorJobs ell' T P old' next' (W.widen fits) := by
  subst κ' ell'
  cases hOld
  cases hNext
  rw [WireAddresses.bind_eq_widen (W := fun _ => W) (a := q) (n := fun _ => base)
    (m := fun _ => start) R (fun _ => positive) fits hTape hRow hTwo hOne]

private theorem groupFromLevelWord_heq {C : Configuration} {p q : PrinterInput} (h : p = q) :
    HEq (groupFromLevelWord C p) (groupFromLevelWord C q) := by
  subst q
  rfl

private theorem rawSelectorJobs_widen_eq {F : def_pairing} {κ ell base m₁ m₂ : ℕ}
    {T : SelectionInstructions} {P : Primitives} {old next : EncodedGroup F κ}
    (W : ShareInputs F κ T base) (fits₁ : base ≤ m₁) (fits₂ : base ≤ m₂) (h : m₁ = m₂) :
    rawSelectorJobs ell T P old next (W.widen fits₁) = rawSelectorJobs ell T P old next (W.widen fits₂) := by
  subst m₂
  rfl

variable {α : Type} {S : RawLevelSource α} {C : Configuration} {I : Instance}
  {n : ℕ} {A : LevelInput C I n} {P : LevelPrograms} {pk : PublicKey C I}
  {t : Fin C.levels} {a : α}

set_option maxHeartbeats 1200000 in
theorem selectorSteps_eq (positive : ∀ a, 0 < S.width a)
    (hShape : S.shape a = (I.security, I.messageWidth, I.functionCap))
    (hWord : ∀ t : Fin C.levels, S.word a t.val = List.ofFn (pk.levels t))
    (hWidth : S.width a = n) (hOff : S.off a = A.product.off.val)
    (hTape : ∀ j, S.tape (a, j) = (A.tape j).val)
    (hQuad : S.quad C t.val a = (A.quadInput P pk t).rawJobInput (nativeQuadKeyInput pk t))
    (hSelectors : S.selectors C t.val a = LevelInput.outgoing pk t) :
    S.selectorSteps C t.val P positive a =
      rawSelectorFoldJobs (C.scalarTapeWidth I) P.selectors (pk.quad t).group
        (pk.quad (LevelInput.nextLevel t)).group (LevelInput.outgoing pk t) (A.selectorInputs P pk t) := by
  have hI : S.I a = I := by rw [show S.I a = instanceOfShape (S.shape a) from rfl, hShape]; cases I; rfl
  have hIndex : C.groupIndex (S.I a) = C.groupIndex I := congrArg C.groupIndex hI
  have hEll : C.scalarTapeWidth (S.I a) = C.scalarTapeWidth I := congrArg C.scalarTapeWidth hI
  have hQWidth : S.quadWidth C t.val a = A.quadWidth P pk t := by
    rw [quadWidth, hQuad]
    exact (A.quadInput P pk t).rawQuadRegisterCount_eq C (nativeQuadKeyInput pk t)
  have hNextIndex : (LevelInput.nextLevel t).val = nextIndex C t.val := by
    unfold LevelInput.nextLevel nextIndex
    split <;> simp_all
  have group (s : Fin C.levels) : HEq (groupFromLevelWord C (S.key s.val a)) (pk.quad s).group := by
    have hp : S.key s.val a = ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels s)) :=
      Prod.ext hShape (hWord s)
    exact (groupFromLevelWord_heq (C := C) hp).trans (heq_of_eq (groupFromLevelWord_eq pk s))
  have hOld := group t
  have hNext := group (LevelInput.nextLevel t)
  rw [hNextIndex] at hNext
  rw [← hSelectors]
  unfold selectorSteps rawLevelSelectorJobs rawSelectorFoldJobs
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  let T := (S.selectors C t.val a).get i
  let q : S.SelectorContext C t.val := ⟨a, i⟩
  let origin := selectorPrefixWidth C.pairing (C.groupIndex (S.I a)) (S.quadWidth C t.val a) (S.selectors C t.val a) i.val
  let target := selectorPrefixWidth C.pairing (C.groupIndex I) (A.quadWidth P pk t) (S.selectors C t.val a) i.val
  have hOrigin : origin = target := by simp only [origin, target, hIndex, hQWidth]
  have fits : A.quadWidth P pk t ≤ origin := hOrigin ▸ le_selectorPrefixWidth ..
  have srcPositive : 0 < origin := ((positive a).trans_le (S.width_le_quadWidth C t.val a)).trans_le
    (le_selectorPrefixWidth ..)
  have hJobs := boundSelectorJobs_eq (S.selectorAddresses C t.val) q T P.selectors srcPositive
    (groupFromLevelWord C (S.key t.val a)) (groupFromLevelWord C (S.key (nextIndex C t.val) a))
    (pk.quad t).group (pk.quad (LevelInput.nextLevel t)).group
    (A.selectorInputs P pk t T) fits hIndex hEll hOld hNext
    (fun j => selectorTape_eq (A := A) (P := P) (pk := pk) rfl T hTape j)
    (fun i b => selectorRow_eq (A := A) (P := P) (pk := pk) rfl T hWidth hI i b)
    (fun p b => selectorBaseTwo_eq q rfl hQuad hOff p b)
    (fun p i b => selectorBaseOne_eq q rfl hQuad hOff p i b)
  change _ = rawSelectorJobs _ T _ _ _ ((A.selectorInputs P pk t T).widen
    (show A.quadWidth P pk t ≤ target from le_selectorPrefixWidth ..))
  exact hJobs.trans (rawSelectorJobs_widen_eq (A.selectorInputs P pk t T) fits _ hOrigin)

end Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

end
