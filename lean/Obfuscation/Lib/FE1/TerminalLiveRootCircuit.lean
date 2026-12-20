module

public import Obfuscation.Lib.FE1.TerminalLiveRootCoefficient
public import Obfuscation.Lib.FE1.TerminalRootPowersCircuit
public import Obfuscation.Lib.FE1.TerminalTapeSlices
public import Obfuscation.Lib.FE1.TerminalResultPadding
public import Obfuscation.Lib.FE1.OrderFormWidth

/-!
Outside Lean: Lean's dependent finite ordinal casts and list access;
Mathlib's natural width inequalities.
Checks the live root simulator from the wired public data, encoded root
powers, and the first block of the fixed independent fair tape.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling Sharing

variable {C : Configuration} {I : Instance} {o U V Q : ℕ}

/-- A branch's fixed integer advice. Invalid root columns have an empty sum. -/
def terminalRootBranchAdvice (S : SetupPlan C I o) (q i j : ℕ) : TerminalLiveRootAdvice :=
  if h : q < C.rootColumns I then
    let ordinal := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)
    terminalRootCoefficientAdvice S.hk S.sharing (ordinal.symm ⟨q, h⟩) i j
  else (terminalLiveLevelAdvice C I S.hk, (0, 0), (i, j), [])

def SetupPlan.terminalRootShape (S : SetupPlan C I o) (groups : C.LevelDescriptions I)
    (fits : ∀ data : TerminalWiringData C I,
      let actual := S.terminalPlanFor data.1 groups
      actual.plan.firstWidth actual.rootLevel ≤ U ∧ actual.plan.secondWidth actual.rootLevel ≤ V ∧
        actual.plan.columns actual.rootLevel ≤ Q) (data : TerminalWiringData C I) : TerminalQuadShape U V Q :=
  TerminalQuadShape.ofFits (fits data).1 (fits data).2.1 (fits data).2.2

private def rootSource (d : C.pairing.Desc (C.groupIndex I)) (data : TerminalWiringData C I) :
    def_bits (C.pairing.descriptionLength (C.groupIndex I) + C.terminalWiringInputWidth I) :=
  bitsAppend (C.pairing.encodeDesc (C.groupIndex I) d) (terminalWiringSource data)

private def rootProcessor (d : C.pairing.Desc (C.groupIndex I)) :
    QuadProcessor C.pairing (C.groupIndex I) (rootSource (I := I) d) where
  desc := fun _ => d
  readDesc := (QuadComputes.project (Fin.castAdd _)).eq_output (fun _ => funext fun i => Fin.append_left _ _ i)

private theorem rootWiring_project (d : C.pairing.Desc (C.groupIndex I)) :
    QuadComputes (rootSource (I := I) d) terminalWiringSource 0 :=
  (QuadComputes.project (Fin.natAdd _)).eq_output (fun _ => funext fun i => Fin.append_right _ _ i)

private theorem rootSource_computes (d : C.pairing.Desc (C.groupIndex I)) :
    QuadComputes (terminalWiringSource (C := C) (I := I)) (rootSource d) (C.pairing.descriptionLength (C.groupIndex I)) := by
  have read := (QuadComputes.const (src := terminalWiringSource (C := C) (I := I))
    (C.pairing.encodeDesc (C.groupIndex I) d)).append (QuadComputes.project fun i => i)
  exact (read.eq_output (f' := rootSource d) (fun _ => rfl)).budget (Nat.add_zero _).le

/-- The root output is total on the padded tape. It agrees with the native codec whenever it fits. -/
def SetupPlan.terminalRootOutput (S : SetupPlan C I o) (x : def_bits I.messageWidth) (groups : C.LevelDescriptions I)
    (rawB : def_bits (C.padBits I)) (input : SharingInputShares (C.extendedWidth I) (C.sharingIndex I))
    {capacity : ℕ} (tape : def_bits capacity) (wordCap : ℕ) (data : TerminalWiringData C I) :
    def_bits (1 + wordCap) :=
  let actual := S.terminalPlanFor data.1 groups
  let powers := actual.terminalPowersOnCoins x data.2 rawB input
  encodeQuadSimulatorResult ((actual.orderRootOnTape powers (terminalQuadRawAt tape 0 (C.scalarTapeWidth I))).map
    (terminalPadWord (m := wordCap)))

theorem SetupPlan.terminalRootOutput_eq (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (groups : C.LevelDescriptions I) (rawB : def_bits (C.padBits I))
    (input : SharingInputShares (C.extendedWidth I) (C.sharingIndex I)) {capacity : ℕ}
    (tape : def_bits capacity) (wordCap : ℕ) (data : TerminalWiringData C I)
    (fits : (S.terminalPlanFor data.1 groups).terminalTapeCodec.width ≤ capacity) :
    let actual := S.terminalPlanFor data.1 groups
    S.terminalRootOutput x groups rawB input tape wordCap data = encodeQuadSimulatorResult
      ((actual.orderRootOnTape (actual.terminalPowersOnCoins x data.2 rawB input)
        (actual.terminalTapeCodec.readPrefix fits tape).1).map (terminalPadWord (m := wordCap))) := by
  intro actual
  have hStart : terminalFairQuadStart actual.terminalNativeLayout actual.rootLevel.val = 0 := by
    unfold terminalFairQuadStart terminalFairLevelStart terminalFairIncomingWidth terminalIncomingHeaders
    simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add, ite_true]
    rfl
  have hTape : (actual.terminalTapeCodec.readPrefix fits tape).1 = terminalQuadRawAt tape 0 (C.scalarTapeWidth I) := by
    funext slot
    rw [actual.terminalRootRaw_readPrefix fits tape slot, hStart]
  rw [hTape]
  rfl

/-- All circuit costs needed by the live root dispatch, including its fixed description input. -/
def terminalLiveRootCost (F : def_pairing) (κ U V Q draw coeff guard form power : ℕ) : ℕ :=
  F.descriptionLength κ + terminalQuadGateBound F κ U V Q draw (guard + 1)
    (liveOrderFormScalarCost F κ coeff form form) (power + F.elementLength .two κ) draw + 1

set_option maxHeartbeats 1400000 in
/-- At the live branch every scalar, power, and tape word is the native root simulator's input. -/
theorem SetupPlan.terminalRootOutput_computes (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (groups : C.LevelDescriptions I) (rawB : def_bits (C.padBits I))
    (input : SharingInputShares (C.extendedWidth I) (C.sharingIndex I))
    {capacity wordCap guardCost formCost powerCost : ℕ} (tape : def_bits capacity)
    (correct : ∀ wirings : C.CompiledWirings I, (S.terminalPlanFor wirings groups).plan.InstructionsCorrect)
    (fits : ∀ data : TerminalWiringData C I,
      let actual := S.terminalPlanFor data.1 groups
      actual.plan.firstWidth actual.rootLevel ≤ U ∧ actual.plan.secondWidth actual.rootLevel ≤ V ∧
        actual.plan.columns actual.rootLevel ≤ Q)
    (guard : ∀ s, QuadComputes terminalWiringSource
      (fun data (_ : Fin 1) => decide (S.terminalRootShape groups fits data = s)) guardCost)
    (powerCircuit : def_circuit (C.terminalWiringInputWidth I) (C.terminalRootPowerWidth I))
    (powerSize : powerCircuit.size ≤ powerCost)
    (powerEval : ∀ wirings slots, evalCircuit powerCircuit (encodeWiredTerminalInput wirings slots) =
      encodeRootColumnPowers ((S.terminalPlanFor wirings groups).terminalPowersOnCoins x slots rawB input))
    (form : ∀ q < Q, ∀ i < U, ∀ j < V,
      ∃ circ : def_circuit (C.terminalWiringInputWidth I) (1 + orderFormWidth C I), circ.size ≤ formCost ∧
        ∀ data : TerminalWiringData C I, evalCircuit circ (terminalWiringSource data) =
          terminalIntegerWord (orderFormWidth C I) (terminalLiveRootCoefficient C.levels
            (terminalRootBranchAdvice S q i j, List.ofFn (terminalWiringSource data)))) :
    QuadComputes terminalWiringSource (S.terminalRootOutput x groups rawB input tape wordCap)
      (terminalLiveRootCost C.pairing (C.groupIndex I) U V Q (C.scalarTapeWidth I) (orderFormWidth C I)
        guardCost formCost powerCost) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let w := orderFormWidth C I
  let d := groups S.rootLevel
  let K := rootProcessor (I := I) d
  let live := S.terminalRootShape groups fits
  let actual (data : TerminalWiringData C I) := S.terminalPlanFor data.1 groups
  let powers (data : TerminalWiringData C I) : RootPowerView C I d :=
    (actual data).terminalPowersOnCoins x data.2 rawB input
  let signed (s : TerminalQuadShape U V Q) (data : TerminalWiringData C I) (q : Fin s.keys)
      (i : Fin s.left × Fin s.right) := terminalLiveRootCoefficient C.levels
        (terminalRootBranchAdvice S q.val i.1.val i.2.val, List.ofFn (terminalWiringSource data))
  let forms (s : TerminalQuadShape U V Q) (data : TerminalWiringData C I) (q : Fin s.keys) :
      QuadForm (K.Scalar data) s.left s.right := fun i => terminalIntegerScalar K w data (signed s data q i)
  let elems (s : TerminalQuadShape U V Q) (data : TerminalWiringData C I) (q : Fin s.keys) : F.Carrier .two κ d :=
    if h : q.val < C.rootColumns I then (powers data).columnPower ((rootColumnOrdinal (C.gridLog I)
      (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)).symm ⟨q.val, h⟩) else 0
  let raw (s : TerminalQuadShape U V Q) (_ : TerminalWiringData C I) (slot : QuadSimulatorSlot s.left s.right) :=
    terminalQuadRawAt tape 0 (C.scalarTapeWidth I) slot
  have hGuard (s : TerminalQuadShape U V Q) : QuadComputes (rootSource d)
      (fun data (_ : Fin 1) => decide (live data = s)) (guardCost + 1) := by
    obtain ⟨circ, hSize, hEval⟩ := (guard s).exists_circuit
    simpa only [Nat.zero_add] using (rootWiring_project d).via_bounded circ hSize hEval
  have hForm (s : TerminalQuadShape U V Q) (q : Fin s.keys) (i : Fin s.left × Fin s.right) :
      K.ScalarComputes (fun data => forms s data q i) (liveOrderFormScalarCost F κ w formCost formCost) := by
    obtain ⟨circ, hSize, hEval⟩ := form q.val (q.isLt.trans_le s.keys_le) i.1.val (i.1.isLt.trans_le s.left_le)
      i.2.val (i.2.isLt.trans_le s.right_le)
    have read : QuadComputes (rootSource d) (fun data => terminalIntegerWord w (signed s data q i)) formCost := by
      simpa only [Nat.zero_add] using (rootWiring_project d).via_bounded circ hSize hEval
    exact terminalIntegerScalar_computes K (fun data => signed s data q i) read
  have hPower (s : TerminalQuadShape U V Q) (q : Fin s.keys) :
      K.GroupComputes .two (fun data => elems s data q) (powerCost + F.elementLength .two κ) := by
    by_cases h : q.val < C.rootColumns I
    · let q' : Fin (C.rootColumns I) := ⟨q.val, h⟩
      let read : Fin (F.elementLength .two κ) → Fin (C.terminalRootPowerWidth I) :=
        rootColumnPowerWire F κ (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
          (C.sharingIndex I) (C.formulaBound I) q'
      have full : QuadComputes (rootSource d) (fun data => encodeRootColumnPowers (powers data)) powerCost := by
        exact ((rootWiring_project d).via_bounded powerCircuit powerSize
          (g := fun data => encodeRootColumnPowers (powers data))
          (fun data => powerEval data.1 data.2)).budget (Nat.zero_add _).le
      refine ((full.select read).eq_output fun data => ?_).budget (Nat.le_add_right _ _)
      have he : elems s data q = (powers data).columnPower ((rootColumnOrdinal (C.gridLog I)
          (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)).symm q') := by
        unfold elems
        rw [dite_eq_left h]
      show _ = F.encode .two κ d (elems s data q)
      rw [he]
      have hRead := encodeRootColumnPowers_readColumn (F := F) (κ := κ) (q := C.gridLog I)
        (ellP := C.scalarTapeWidth I) (W := C.groupW I) (h := C.sharingIndex I)
        (S₀ := C.formulaBound I) (d := d) (powers data) q'
      simpa only [read, Function.comp_def] using hRead
    · refine ((QuadComputes.const (src := rootSource d) (F.encode .two κ d 0)).eq_output fun data => ?_).budget
        (Nat.le_add_left _ _)
      have he : elems s data q = 0 := by
        unfold elems
        rw [dite_eq_right h]
      show _ = F.encode .two κ d (elems s data q)
      rw [he]
  have hTape (s : TerminalQuadShape U V Q) (slot : QuadSimulatorSlot s.left s.right) :
      QuadComputes (rootSource d) (fun data => raw s data slot) (C.scalarTapeWidth I) :=
    QuadComputes.const _
  have hOut := terminalQuad_computes K live forms elems raw hGuard hForm hPower hTape
  have hPadded := terminalPadWord_computes (m := 1 + wordCap) hOut
  obtain ⟨circ, hSize, hEval⟩ := hPadded.exists_circuit
  refine (rootSource_computes d).via_bounded circ hSize fun data => ?_
  rw [hEval]
  have nativeForm : forms (live data) data =
      (actual data).plan.orderForms (C.rows I data.1) S.sharing d (actual data).rootLevel := by
    funext q i
    have hCol : q.val < C.rootColumns I := q.isLt.trans_le ((actual data).plan.terminalRootColumns S.hk).le
    have hSigned : signed (live data) data q i =
        (actual data).plan.coefficient (C.rows I data.1) S.sharing (actual data).rootLevel q i := by
      unfold signed terminalRootBranchAdvice
      rw [dite_eq_left hCol]
      exact (actual data).plan.terminalRootCoefficient_eq S.hk S.sharing data rfl (correct data.1) q i.1 i.2
    have hFit : (signed (live data) data q i).natAbs < 2 ^ w := by
      rw [hSigned]
      exact (actual data).plan.orderForm_fits (C.rows I data.1) S.sharing (actual data).rootLevel q i
    exact (terminalIntegerScalar_eq K data (signed (live data) data q i) hFit).trans
      (congrArg (fun z : ℤ => (z : K.Scalar data)) hSigned)
  have nativePower : elems (live data) data = (actual data).plan.rootOrderPowers S.hk (powers data) := by
    funext q
    have hCol : q.val < C.rootColumns I := q.isLt.trans_le ((actual data).plan.terminalRootColumns S.hk).le
    let ordinal := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)
    have he : elems (live data) data q = (powers data).columnPower (ordinal.symm ⟨q.val, hCol⟩) := by
      unfold elems
      rw [dite_eq_left hCol]
    exact he
  have dimensions : quadViewLength F κ (live data).left (live data).right (live data).keys ≤
      quadViewLength F κ U V Q := terminalQuadViewLength_mono F κ (live data).left_le (live data).right_le (live data).keys_le
  rw [terminalPadWord_nested (Nat.add_le_add_left dimensions 1), terminalPadWord_encodeQuadResult]
  rw [nativeForm, nativePower]
  rfl

end Obfuscation.FE1

end
