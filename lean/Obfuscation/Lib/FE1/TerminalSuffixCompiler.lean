module

public import Obfuscation.Lib.FE1.TerminalSuffixMetadata
public import Obfuscation.Lib.FE1.TerminalQuadMajorant

/-!
Checks the size of the suffix transition built from the live shape, fair
tape and selector machines, with separately supplied scalar coefficients.
Outside Lean: Mathlib's polynomial evaluation laws and monotonicity of
natural arithmetic, and cslib's length_encProd.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Encoding Turing.MultiTapeTM Polynomial

/-- One advice bound for the shape test, selector reader and quadratic tape reader. -/
def terminalSuffixAdviceMajorant {R : Type*} [Semiring R]
    (layout wired common side group ell u v q fair : R) : R :=
  16 * (1 + layout + wired + common + side + group + ell + u + v + q + fair + 9 * (1 + u + v))

/-- Boolean circuit bound for reading a fixed-width word from a suffix machine. -/
def terminalSuffixWordGates {R : Type*} [Semiring R] (c d : ℕ) (a n m : R) : R :=
  m * ((c : R) * (4 * a + 2 * m + n + 4) ^ d + 2)

theorem eval_terminalSuffixAdviceMajorant (Y : ℕ)
    (layout wired common side group ell u v q fair : Polynomial ℕ) :
    (terminalSuffixAdviceMajorant layout wired common side group ell u v q fair).eval Y =
      terminalSuffixAdviceMajorant (layout.eval Y) (wired.eval Y) (common.eval Y) (side.eval Y)
        (group.eval Y) (ell.eval Y) (u.eval Y) (v.eval Y) (q.eval Y) (fair.eval Y) := by
  simp only [terminalSuffixAdviceMajorant, eval_add, eval_mul, eval_ofNat, eval_one]

theorem eval_terminalSuffixWordGates (c d Y : ℕ) (a n m : Polynomial ℕ) :
    (terminalSuffixWordGates c d a n m).eval Y = terminalSuffixWordGates c d (a.eval Y) (n.eval Y) (m.eval Y) := by
  simp only [terminalSuffixWordGates, eval_add, eval_mul, eval_pow, eval_natCast, eval_ofNat, Nat.cast_id]

theorem terminalSuffixWordGates_mono {c c' d d' a a' n n' m m' : ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (ha : a ≤ a') (hn : n ≤ n') (hm : m ≤ m') :
    terminalSuffixWordGates c d a n m ≤ terminalSuffixWordGates c' d' a' n' m' := by
  unfold terminalSuffixWordGates
  simp only [Nat.cast_id]
  gcongr
  omega

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- Caps for all native complete words of a live plan. -/
def TerminalSuffixFits (S : SetupPlan C I o) (U V Q : ℕ) : Prop :=
  ∀ t, S.plan.firstWidth t ≤ U ∧ S.plan.secondWidth t ≤ V ∧ S.plan.columns t ≤ Q

abbrev terminalSuffixCompilerAdviceBound (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    (U V Q capacity : ℕ) : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let wired := C.terminalWiringInputWidth I
  let common := wired + C.levels * F.descriptionLength κ
  terminalSuffixAdviceMajorant (TerminalLayoutAdviceEncoding (terminalLayoutAdvice C I hk)).length
    wired common (C.matrixSide I) (F.descriptionLength κ + F.elementLength .one κ + F.elementLength .two κ)
    (C.scalarTapeWidth I) U V Q capacity

abbrev terminalSuffixSourceWidth (C : Configuration) (I : Instance) (U V Q : ℕ) : ℕ :=
  C.terminalWiringInputWidth I + C.levels * C.pairing.descriptionLength (C.groupIndex I) +
    quadViewLength C.pairing (C.groupIndex I) U V Q

private theorem selectorAdvice_le (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    {U V Q capacity column : ℕ} (columnFit : column ≤ Q)
    (d : C.pairing.Desc (C.groupIndex I)) (fair : def_bits capacity) :
    (TerminalSuffixSelectorAdviceEncoding (terminalSuffixSelectorAdviceFor C I hk d column (List.ofFn fair))).length ≤
      terminalSuffixCompilerAdviceBound C I hk U V Q capacity := by
  simp only [terminalSuffixCompilerAdviceBound, terminalSuffixAdviceMajorant, TerminalSuffixSelectorAdviceEncoding,
    terminalSuffixSelectorAdviceFor, TerminalGroupWidthsEncoding, length_encProd, encUnary_apply, Turing.MultiTapeTM.encBits_apply,
    List.length_replicate, List.length_ofFn]
  omega

private theorem guardAdvice_le (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    {U V Q capacity : ℕ} (s : TerminalQuadShape U V Q) :
    (TerminalSuffixGuardAdviceEncoding ((terminalLayoutAdvice C I hk, C.terminalWiringInputWidth I),
      (s.left, s.right, s.keys))).length ≤ terminalSuffixCompilerAdviceBound C I hk U V Q capacity := by
  have h₁ := s.left_le
  have h₂ := s.right_le
  have h₃ := s.keys_le
  simp only [terminalSuffixCompilerAdviceBound, terminalSuffixAdviceMajorant, TerminalSuffixGuardAdviceEncoding,
    TerminalWiredLayoutAdviceEncoding, length_encProd, encUnary_apply, List.length_replicate]
  omega

private theorem tapeAdvice_le (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    {U V Q capacity : ℕ} (s : TerminalQuadShape U V Q) (slot : QuadSimulatorSlot s.left s.right)
    (fair : def_bits capacity) :
    (TerminalSuffixTapeAdviceEncoding ((terminalLayoutAdvice C I hk, C.terminalWiringInputWidth I),
      (C.scalarTapeWidth I, (terminalQuadSlotOrdinal s.left s.right slot).val), List.ofFn fair)).length ≤
      terminalSuffixCompilerAdviceBound C I hk U V Q capacity := by
  have h₁ := s.left_le
  have h₂ := s.right_le
  have hJ := (terminalQuadSlotOrdinal s.left s.right slot).isLt
  simp only [terminalSuffixCompilerAdviceBound, terminalSuffixAdviceMajorant, TerminalSuffixTapeAdviceEncoding,
    TerminalWiredLayoutAdviceEncoding, length_encProd, encUnary_apply, Turing.MultiTapeTM.encBits_apply, List.length_replicate, List.length_ofFn]
  omega

section Driver

variable {α : Type} {U V Q : ℕ} (plans : α → SetupPlan C I o) (i : TerminalSuffixIndex C)

/-- The native dimensions as a candidate of the circuit's bounded shape type. -/
def terminalSuffixLiveShape (bounds : ∀ x, TerminalSuffixFits (plans x) U V Q)
    (p : TerminalSuffixInput plans i) : TerminalQuadShape U V Q :=
  let h := bounds p.1 (plans p.1).orderLaterLevels[i.val]
  TerminalQuadShape.ofFits h.1 h.2.1 h.2.2

def terminalSuffixDecodedTape {capacity : ℕ} (fair : def_bits capacity)
    (fits : ∀ x, (plans x).terminalTapeCodec.width ≤ capacity)
    (x : α) : OrderSuffixLevelTape (plans x).plan (plans x).orderLaterLevels[i.val] :=
  (plans x).orderSuffixTapeAt (plans x).orderLaterLevels i (((plans x).terminalTapeCodec.readPrefix (fits x) fair).2)

abbrev terminalSuffixReadCost (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    (U V Q capacity c d w : ℕ) : ℕ :=
  terminalSuffixWordGates c d (terminalSuffixCompilerAdviceBound C I hk U V Q capacity)
    (terminalSuffixSourceWidth C I U V Q) w

set_option maxHeartbeats 2100000 in
/-- Use three fixed polynomial-time machines at the suffix step. The coefficient
circuits supply the native form at the selected shape. -/
theorem exists_terminalSuffixTransitionCompiler (C : Configuration) (i : TerminalSuffixIndex C) :
    ∃ c d : ℕ, ∀ {I : Instance} {o : ℕ} {α : Type} {U V Q capacity formCost : ℕ}
      (plans : α → SetupPlan C I o) (data : α → TerminalWiringData C I)
      (groups : C.LevelDescriptions I) (hk : 0 < C.levels) (fair : def_bits capacity)
      (_wirings : ∀ x, (plans x).wirings = (data x).1)
      (_native : ∀ x, (plans x).plan = publicPlan C I (C.rows I (plans x).wirings) (plans x).hk)
      (_correct : ∀ x, (plans x).plan.InstructionsCorrect) (_hGroups : ∀ x, (plans x).groups = groups)
      (bound : ∀ x, TerminalSuffixFits (plans x) U V Q) (fitFair : ∀ x, (plans x).terminalTapeCodec.width ≤ capacity),
      let common := fun x => terminalSuffixCommonSource groups (data x)
      let src := terminalSuffixInputSource (U := U) (V := V) (Q := Q) plans i common
      let F := C.pairing
      let κ := C.groupIndex I
      let ell := C.scalarTapeWidth I
      let formsType := fun (s : TerminalQuadShape U V Q) (p : TerminalSuffixInput plans i) =>
        Fin s.keys → QuadForm (F.Scalar κ ((plans p.1).groups (plans p.1).orderLaterLevels[i.val])) s.left s.right
      ∀ (forms : (s : TerminalQuadShape U V Q) → (p : TerminalSuffixInput plans i) → formsType s p),
      (∀ s q j, QuadComputes src (fun p => F.encodeScalar κ ((plans p.1).groups (plans p.1).orderLaterLevels[i.val])
        (forms s p q j)) formCost) →
      (∀ p, HEq (forms (terminalSuffixLiveShape plans i bound p) p)
        ((plans p.1).plan.orderForms (C.rows I (plans p.1).wirings) (plans p.1).sharing
          ((plans p.1).groups (plans p.1).orderLaterLevels[i.val]) (plans p.1).orderLaterLevels[i.val])) →
      let reader := terminalSuffixReadCost C I hk U V Q capacity c d
      QuadComputes src
        (fun p => terminalPadWord (m := terminalQuadResultWidth F κ U V Q)
          (encodeQuadSimulatorResult ((plans p.1).terminalSuffixResult i p.2 (terminalSuffixDecodedTape plans i fair fitFair p.1))))
        (terminalQuadGateBound F κ U V Q ell (reader 1) formCost
          (terminalSelectorColumnCost F κ ell (reader (terminalSelectorWordWidth F κ ell))
            (reader (terminalSelectorWordWidth F κ ell)) (reader (terminalSelectorWordWidth F κ ell))) (reader ell)) := by
  obtain ⟨cG, dG, compileGuard⟩ := exists_terminalMachineCircuits
    (terminalSuffixGuardWord_polyTime C.levels (i.val + 1))
  obtain ⟨cT, dT, compileTape⟩ := exists_terminalMachineCircuits
    (terminalSuffixTapeWord_polyTime C.levels (i.val + 1))
  obtain ⟨cS, dS, compileSelector⟩ := exists_terminalSelectorReaderCircuits
    (terminalSuffixSelectorReadInput_polyTime C.levels i.val)
  let c := cG + cT + cS
  let d := dG + dT + dS
  refine ⟨c, d, ?_⟩
  intro I o α U V Q capacity formCost plans data groups hk fair wirings native correct hGroups bound fitFair
    common src F κ ell formsType forms readForm formEq reader
  let inputWidth := terminalSuffixSourceWidth C I U V Q
  let current : Fin C.levels := ((List.finRange C.levels).drop 1)[i.val]
  let previous : Fin C.levels := ⟨i.val, i.isLt.trans_le (by simp)⟩
  let live := terminalSuffixLiveShape plans i bound
  let tape := terminalSuffixDecodedTape plans i fair fitFair
  let wordWidth := terminalSelectorWordWidth F κ ell
  let layoutAdvice := (terminalLayoutAdvice C I hk, C.terminalWiringInputWidth I)
  have inputWires : QuadComputes src src 0 := QuadComputes.project id
  have oldDesc : QuadComputes src (fun p => F.encodeDesc κ ((plans p.1).groups ((plans p.1).terminalPrevious i))) 0 :=
    (terminalSuffixDescription_project (U := U) (V := V) (Q := Q) plans data i groups previous).eq_output
      (fun p => by rw [hGroups p.1]; rfl)
  have nextDesc : QuadComputes src (fun p => F.encodeDesc κ ((plans p.1).groups current)) 0 :=
    (terminalSuffixDescription_project (U := U) (V := V) (Q := Q) plans data i groups current).eq_output
      (fun p => by rw [hGroups p.1])
  have guards (shape : TerminalQuadShape U V Q) :
      QuadComputes src (fun p (_ : Fin 1) => decide (live p = shape)) (reader 1) := by
    let advice := (layoutAdvice, (shape.left, shape.right, shape.keys))
    obtain ⟨circuit, size, eval⟩ := compileGuard advice inputWidth 1
    have cost := terminalSuffixWordGates_mono (by dsimp [c]; omega : cG ≤ c) (by dsimp [d]; omega : dG ≤ d)
      (guardAdvice_le (capacity := capacity) C I hk shape) (le_refl inputWidth) (le_refl 1)
    have cap := size.trans cost
    simpa only [Nat.zero_add] using inputWires.via_bounded circuit cap (fun p => by
      rw [eval]
      let S := plans p.1
      let t := S.orderLaterLevels[i.val]
      have ht : t.val = i.val + 1 := S.terminalLaterLevel_val i
      rw [← ht]
      let h := bound p.1 t
      exact terminalSuffixGuardWord_eq S (data p.1) (wirings p.1) (native p.1) groups t _ h.1 h.2.1 h.2.2 shape)
  let raw (s : TerminalQuadShape U V Q) (p : TerminalSuffixInput plans i) (j : QuadSimulatorSlot s.left s.right) :=
    terminalQuadRawAt fair (terminalFairQuadStart (plans p.1).terminalNativeLayout current.val) ell j
  have raws (s : TerminalQuadShape U V Q) (j : QuadSimulatorSlot s.left s.right) :
      QuadComputes src (fun p => raw s p j) (reader ell) := by
    let advice := (layoutAdvice, (ell, (terminalQuadSlotOrdinal s.left s.right j).val), List.ofFn fair)
    obtain ⟨circuit, size, eval⟩ := compileTape advice inputWidth ell
    have cost := terminalSuffixWordGates_mono (by dsimp [c]; omega : cT ≤ c) (by dsimp [d]; omega : dT ≤ d)
      (tapeAdvice_le C I hk s j fair) (le_refl inputWidth) (le_refl ell)
    have cap := size.trans cost
    simpa only [Nat.zero_add] using inputWires.via_bounded circuit cap (fun p => by
      rw [eval]
      let S := plans p.1
      have ht : current.val = i.val + 1 := S.terminalLaterLevel_val i
      rw [← ht]
      exact terminalSuffixTapeWord_eq S (data p.1) (wirings p.1) (native p.1) groups current _ fair j)
  have selectors (j : ℕ) (hj : j < Q) : QuadComputes src
      (fun p => terminalSelectorColumnWord (terminalSelectorColumnRead ((plans p.1).groups ((plans p.1).terminalPrevious i))
        ((plans p.1).terminalPreviousCiphertext i p.2)
        ((plans p.1).plan.instructions.incoming current) (tape p.1).1 j)) (reader wordWidth) := by
    let advice := terminalSuffixSelectorAdviceFor C I hk (groups previous) j (List.ofFn fair)
    obtain ⟨circuit, size, eval⟩ := compileSelector advice inputWidth wordWidth
    have cost := terminalSuffixWordGates_mono (by dsimp [c]; omega : cS ≤ c) (by dsimp [d]; omega : dS ≤ d)
      (selectorAdvice_le (U := U) (V := V) C I hk hj.le (groups previous) fair) (le_refl inputWidth) (le_refl wordWidth)
    have cap := size.trans cost
    simpa only [Nat.zero_add] using inputWires.via_bounded circuit cap (fun p => by
      rw [eval]
      let S := plans p.1
      have h := bound p.1 (S.terminalPrevious i)
      have old : S.groups (S.terminalPrevious i) = groups previous := congrFun (hGroups p.1) previous
      have hEval := terminalSuffixSelectorMachine_eq S (data p.1) groups (wirings p.1) (native p.1) (correct p.1) i j p.2
        (terminalQuadViewLength_mono F κ h.1 h.2.1 h.2.2) (fitFair p.1) fair
      dsimp only at hEval
      dsimp only [advice]
      rw [← old]
      exact hEval)
  have tapeEq (p : TerminalSuffixInput plans i) : HEq (raw (live p) p) (tape p.1).2 := by
    apply heq_of_eq
    funext j
    exact ((plans p.1).terminalSuffixRaw_readPrefix (fitFair p.1) fair i j).symm
  exact terminalSuffixTransition_computes plans i common tape live (fun _ => ⟨rfl, rfl, rfl⟩)
    oldDesc nextDesc guards selectors forms raw readForm raws formEq tapeEq

end Driver

end Obfuscation.FE1

end
