module

public import Obfuscation.Lib.FE1.TerminalForestAdviceBounds
public import Obfuscation.Lib.FE1.TerminalLayoutMachine
import Obfuscation.Lib.FE1.SelectivePublicBounds
import Obfuscation.Lib.FE1.TerminalWiringCircuit
import Obfuscation.Lib.Bilinear.PartitionProgram
import Obfuscation.Lib.CircuitSize

/-!
Outside Lean: cslib-frontier's polynomial output length bound for
polynomial-time machines; Mathlib's polynomial evaluation and finite
natural product bounds.
Checks one polynomial for the encoded public layout advice and the
underlying live forest advice, uniformly before the instance is chosen.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear ExpGarbling Cslib.Encoding Turing.MultiTapeTM Polynomial

variable {C : Configuration} {I : Instance}

structure TerminalAdviceDimensions (C : Configuration) (I : Instance) (b : ℕ) : Prop where
  unit : publicWorkUnit C I ≤ b
  side : C.matrixSide I ≤ b
  wired : C.terminalWiringInputWidth I ≤ b
  columns : C.rootColumns I ≤ b

namespace TerminalAdviceDimensions

variable {b : ℕ} (h : TerminalAdviceDimensions C I b)

include h

theorem levels : C.levels ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit

theorem roots : rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit

theorem native : C.nativeLength I ≤ b := (publicWork_nativeLength_le_matrixSide C I).trans h.side

theorem orderBits : C.orderBits I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit

theorem raw : C.scalarTapeWidth I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit

theorem blocks : C.rootBlocks I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit

theorem payload (valid : C.Valid) : SelectorPayloadLength C.pairing (C.groupIndex I) ≤ 13 * b :=
  (publicWork_payload_le_unit (I := I) valid).trans (Nat.mul_le_mul_left 13 h.unit)

theorem pay (valid : C.Valid) : SelectorPayWidth C.pairing (C.groupIndex I) ≤ 13 * b := by
  have hL := h.payload valid
  change payloadShareLength _ _ ≤ _
  change 1 + 2 * payloadShareLength _ _ ≤ _ at hL
  omega

theorem seedPrefix : C.encryptionPrefixWidth I ≤ b + b * b + (b * b * b) * (b * b) := by
  have hPad : C.padBits I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hShare : C.shares I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hType : C.matrixTypes I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hExt : C.extendedWidth I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hLog : SPRG.logLength (C.nativeLength I) ^ C.constants.tapeExponent ≤ b :=
    (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  refine (publicWork_encryptionPrefixWidth_le C I).trans ?_
  exact Nat.add_le_add (Nat.add_le_add hPad (Nat.mul_le_mul hShare hExt))
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hShare hType) hLog) (Nat.mul_le_mul h.side h.native))

end TerminalAdviceDimensions

private theorem bucketCount_le {k M : ℕ} (s : Schedule k) (hk : 0 < k) : M ⌈/⌉ s.B M (firstRound hk) ≤ M :=
  (ceilDiv_le_iff_le_mul (s.B_pos M (firstRound hk))).mpr (Nat.le_mul_of_pos_left _ (s.B_pos M (firstRound hk)))

private def terminalAdviceTripleCost {R : Type*} [Semiring R] (a b c : R) : R :=
  terminalAdvicePairCost a (terminalAdvicePairCost b c)

private def terminalLayoutAdviceCost {R : Type*} [Semiring R] (c d : ℕ) (b : R) : R :=
  let prefixSize := b + b * b + (b * b * b) * (b * b)
  let left := terminalAdvicePairCost (terminalAdviceTripleCost b b b)
    (terminalAdviceTripleCost b (terminalWireTableCost b) (terminalRoundTableCost c d b))
  let right := terminalAdvicePairCost (terminalAdviceTripleCost (13 * b) (13 * b) b)
    (terminalAdviceTripleCost (terminalAdviceTripleCost prefixSize b b) (terminalAdviceTripleCost b 1 (b * b ^ 2))
      (terminalRecipeTableCost b))
  terminalAdvicePairCost left right

private def terminalLiveLevelAdviceCost {R : Type*} [Semiring R] (c d : ℕ) (b : R) : R :=
  let base := terminalAdvicePairCost (terminalAdvicePairCost b (terminalWireTableCost b))
    (terminalAdvicePairCost (terminalAdvicePairCost (terminalAdviceTripleCost b b b) (terminalRoundTableCost c d b)) 1)
  terminalAdvicePairCost base (terminalRecipeTableCost b)

private theorem terminalAdvicePairBool_length (b : Bool) : (encBool b).length ≤ 1 := by simp only [Turing.MultiTapeTM.encBool_apply, List.length_singleton, le_refl]

set_option maxHeartbeats 700000 in
private theorem terminalLayoutAdvice_length_le {c d b : ℕ}
    (hPart : ∀ (p : ℕ × ℕ), (partitionOutputEncoding (partitionProgram p)).length ≤
      c * ((encProd encUnary encUnary p).length + 1) ^ d)
    (valid : C.Valid) (h : TerminalAdviceDimensions C I b) (hk : 0 < C.levels) :
    (TerminalLayoutAdviceEncoding (terminalLayoutAdvice C I hk)).length ≤ terminalLayoutAdviceCost c d b := by
  let s := constructionSchedule hk C.alpha_pos
  let M := C.matrixSide I
  let m := C.nativeLength I
  let ha := constructionAdmissible hk C.alpha_pos C.alpha_lt_one
  have hM : 0 < M := Nat.two_pow_pos _
  have roots := terminalAdviceUnary_length_le h.roots
  have side := terminalAdviceUnary_length_le h.side
  have buckets := terminalAdviceUnary_length_le ((bucketCount_le (M := M) s hk).trans h.side)
  have cap := terminalAdviceUnary_length_le ((Nat.sub_le m 1).trans h.native)
  have wires := terminalRootWireTable_length_le h.unit h.side h.wired
  have rounds := terminalRoundTable_length_le hPart s hM ha h.levels h.side h.native h.orderBits (h.payload valid)
  have recipes := terminalRecipeRoundTable_length_le s hM ha h.levels h.side
  have payload := terminalAdviceUnary_length_le (h.payload valid)
  have pay := terminalAdviceUnary_length_le (h.pay valid)
  have raw := terminalAdviceUnary_length_le h.raw
  have prefixSize := terminalAdviceUnary_length_le h.seedPrefix
  have blocks := terminalAdviceUnary_length_le h.blocks
  have columns := terminalAdviceUnary_length_le h.columns
  have native := terminalAdviceUnary_length_le h.native
  have direct := terminalAdvicePairBool_length (terminalLayoutAdvice C I hk).2.2.2.1.2.1
  have second := terminalAdviceUnary_length_le (Nat.mul_le_mul h.roots (Nat.pow_le_pow_left h.side 2))
  unfold TerminalLayoutAdviceEncoding terminalLayoutAdviceCost terminalAdviceTripleCost terminalLayoutAdvice
    TerminalLayoutForestAdviceEncoding TerminalLayoutHeaderAdviceEncoding TerminalOffsetParametersEncoding
  exact terminalAdvicePair_length_le _ _
    (terminalAdvicePair_length_le _ _ (terminalAdvicePair_length_le _ _ roots
      (terminalAdvicePair_length_le _ _ side buckets))
      (terminalAdvicePair_length_le _ _ cap (terminalAdvicePair_length_le _ _ wires rounds)))
    (terminalAdvicePair_length_le _ _
      (terminalAdvicePair_length_le _ _ payload (terminalAdvicePair_length_le _ _ pay raw))
      (terminalAdvicePair_length_le _ _
        (terminalAdvicePair_length_le _ _ prefixSize (terminalAdvicePair_length_le _ _ blocks columns))
        (terminalAdvicePair_length_le _ _ (terminalAdvicePair_length_le _ _ native
          (terminalAdvicePair_length_le _ _ direct second)) recipes)))

set_option maxHeartbeats 700000 in
private theorem terminalLiveLevelAdvice_length_le {c d b : ℕ}
    (hPart : ∀ (p : ℕ × ℕ), (partitionOutputEncoding (partitionProgram p)).length ≤
      c * ((encProd encUnary encUnary p).length + 1) ^ d)
    (valid : C.Valid) (h : TerminalAdviceDimensions C I b) (hk : 0 < C.levels) :
    (TerminalLiveLevelAdviceEncoding (terminalLiveLevelAdvice C I hk)).length ≤ terminalLiveLevelAdviceCost c d b := by
  let s := constructionSchedule hk C.alpha_pos
  let M := C.matrixSide I
  let m := C.nativeLength I
  let ha := constructionAdmissible hk C.alpha_pos C.alpha_lt_one
  have hM : 0 < M := Nat.two_pow_pos _
  have roots := terminalAdviceUnary_length_le h.roots
  have side := terminalAdviceUnary_length_le h.side
  have buckets := terminalAdviceUnary_length_le ((bucketCount_le (M := M) s hk).trans h.side)
  have cap := terminalAdviceUnary_length_le ((Nat.sub_le m 1).trans h.native)
  have wires := terminalRootWireTable_length_le h.unit h.side h.wired
  have rounds := terminalRoundTable_length_le hPart s hM ha h.levels h.side h.native h.orderBits (h.payload valid)
  have recipes := terminalRecipeRoundTable_length_le s hM ha h.levels h.side
  have direct := terminalAdvicePairBool_length (terminalLiveForestAdvice C I hk).2.2
  unfold TerminalLiveLevelAdviceEncoding terminalLiveLevelAdviceCost terminalAdviceTripleCost
    terminalLiveLevelAdvice TerminalLiveForestAdviceEncoding terminalLiveForestAdvice
  have roots' : (encUnary (Fintype.card (TerminalRoot C I))).length ≤ b := by
    simpa only [TerminalRoot, Fintype.card_fin] using roots
  exact terminalAdvicePair_length_le _ _
    (terminalAdvicePair_length_le _ _ (terminalAdvicePair_length_le _ _ cap wires)
      (terminalAdvicePair_length_le _ _ (terminalAdvicePair_length_le _ _
        (terminalAdvicePair_length_le _ _ roots' (terminalAdvicePair_length_le _ _ side buckets)) rounds) direct)) recipes

/-- One polynomial dominates the public numeric parameters and input width of both machines. -/
theorem exists_terminalAdviceDimensions (C : Configuration) (valid : C.Valid) :
    ∃ p : Polynomial ℕ, ∀ I, C.ValidInstance I →
      TerminalAdviceDimensions C I (p.eval (I.innerY C.generator C.compression C.constants)) := by
  by_cases any : ∃ I, C.ValidInstance I
  · obtain ⟨_, shape₀⟩ := any
    have hC := shape₀.2.2.2.2.2.1
    have hFloor := shape₀.2.2.2.2.2.2.1
    have hH := shape₀.2.2.2.2.2.2.2
    obtain ⟨du, units⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hC hFloor valid.2.2.1
    obtain ⟨u, _, hUnits⟩ := units C.constants.functionRootDegree hH
    obtain ⟨r, dr, roots⟩ := exists_rootColumns_monomial valid hC hFloor hH
    obtain ⟨wired, hWired⟩ := exists_terminalWiringCompiler C valid
    refine ⟨monomial du u + X ^ C.constants.functionRootDegree + wired + monomial dr r, fun I shape => ?_⟩
    let Y := I.innerY C.generator C.compression C.constants
    obtain ⟨wire, hWire, _⟩ := hWired I shape
    have hPorts := (Nat.le_add_left (C.terminalWiringInputWidth I) (C.terminalIndexInputWidth I)).trans
      ((ports_le_circuitSize wire).trans hWire)
    have hUnit : publicWorkUnit C I ≤ u * Y ^ du := hUnits I shape
    have hM := publicWork_matrixSide_le C I shape
    have hRoot := roots I shape
    constructor <;> simp only [eval_add, eval_pow, eval_X, eval_monomial] <;> dsimp only [Y] at hUnit <;> omega
  · exact ⟨0, fun I shape => (any ⟨I, shape⟩).elim⟩

/-- Both advice words are bounded uniformly over the live input and the selected function. -/
theorem exists_terminalLayoutAdviceBounds (C : Configuration) (valid : C.Valid) :
    ∃ layout forest : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ hk : 0 < C.levels,
      let Y := I.innerY C.generator C.compression C.constants
      (TerminalLayoutAdviceEncoding (terminalLayoutAdvice C I hk)).length ≤ layout.eval Y ∧
      (TerminalLiveLevelAdviceEncoding (terminalLiveLevelAdvice C I hk)).length ≤ forest.eval Y := by
  obtain ⟨base, hBase⟩ := exists_terminalAdviceDimensions C valid
  obtain ⟨c, d, partitionBound⟩ := partitionProgram_polyTime.polyBounded_length.exists_le
  refine ⟨terminalLayoutAdviceCost c d base, terminalLiveLevelAdviceCost c d base, fun I shape hk => ?_⟩
  have h := hBase I shape
  have hLayout := terminalLayoutAdvice_length_le partitionBound valid h hk
  have hForest := terminalLiveLevelAdvice_length_le partitionBound valid h hk
  simpa only [terminalLayoutAdviceCost, terminalLiveLevelAdviceCost, terminalAdviceTripleCost,
    terminalAdvicePairCost, terminalWireTableCost, terminalRoundTableCost, terminalRecipeTableCost,
    terminalRoundOptionCost, terminalRoundPartitionCost, terminalAdviceListCost, eval_add, eval_mul,
    eval_pow, eval_natCast, eval_one, eval_ofNat, Nat.cast_id] using And.intro hLayout hForest

end Obfuscation.FE1

end
