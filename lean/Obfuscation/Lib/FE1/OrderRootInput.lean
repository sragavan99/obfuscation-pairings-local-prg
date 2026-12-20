module

public import Obfuscation.Lib.FE1.OrderEncryptionTapeLaw
import Obfuscation.Lib.FE1.OrderQuadCodec
import Obfuscation.Lib.SPRG.CompiledWiringLaw
import Obfuscation.Lib.SPRG.TapeWiringLaw

/-!
Outside Lean: Mathlib's `map_natCast`, `PMF.pi_map` and `PMF.map_comp`,
cslib-frontier's `PMF.mem_support_pi_iff`, and Lean's `Fin.append_left`
and `Fin.append_right`.
Checks the readout of the native root input before the terminal kernel in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open ExpGarbling

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

theorem powerB_eq_sentB (H : OrderHonestState S) :
    H.encryption.powerB = encodeGroupMatrix C.pairing (C.groupIndex I) .two (S.groups ⟨0, S.hk⟩)
      (sentB C.pairing (C.groupIndex I) (S.groups ⟨0, S.hk⟩) H.encryption.rawB) := by
  unfold EncryptionState.powerB
  rw [dite_eq_left S.hk, H.encodedGroup_eq ⟨0, S.hk⟩]
  funext wire
  let entry := (finProdFinEquiv.symm wire).1
  let bit := (finProdFinEquiv.symm wire).2
  let row := (finProdFinEquiv.symm entry).1
  let col := (finProdFinEquiv.symm entry).2
  let root := (⟨0, S.hk⟩ : Fin C.levels)
  let B := matrixB H.encryption.rawB
  let G := EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups root)
  change G.bracket .two (B row col) bit = C.pairing.encode .two (C.groupIndex I) (S.groups root)
    (bracketElement C.pairing .two (C.groupIndex I) (S.groups root) (B row col)) bit
  rw [EncodedGroup.ofDescription_bracket, map_natCast]

end Obfuscation.FE1.OrderHonestState


namespace Obfuscation.FE1

open Cslib.Probability SPRG

variable {C : Configuration} {I : Instance}

abbrev OrderSeedTapes (C : Configuration) (I : Instance) :=
  Fin (C.shares I) → Fin (C.matrixTypes I) → Fin (C.matrixSide I) → def_bits (C.seedTapeWidth I)

abbrev OrderSeedColumns (C : Configuration) (I : Instance) :=
  SeedColumns (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)

private theorem wiring_of_indices (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (fit : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (u : Fin (C.shares I)) : wirings u = (C.nativeGenerator I).tapeWiring C.generator.arity
      C.constants.tapeExponent (indices u) fit := by
  unfold Configuration.wiringsFromIndices at hwirings
  rw [dite_eq_left fit] at hwirings
  exact congrFun (Option.some.inj hwirings).symm u

theorem rows_of_indices (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (fit : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (valid : C.Valid) (u : Fin (C.shares I)) (i : Fin (C.matrixSide I)) :
    C.rows I wirings u i = (C.nativeGenerator I).wire (indices u) (i.castLE fit) := by
  have hindex := (PMF.mem_support_pi_iff _ indices).mp hindices u
  have wireSpec := valid.1.2.2.1 (C.nativeLength I) (C.nativeLength_pos I)
  unfold Configuration.rows
  rw [wiring_of_indices indices wirings hwirings fit u, AtLength.tapeWiring]
  have right {a b : ℕ} (l : def_bits a) (r : def_bits b) : bitsRight (bitsAppend l r) = r :=
    funext (Fin.append_right l r)
  dsimp only [SPRG.publicFieldLength]
  rw [right]
  exact (C.nativeGenerator I).readSlotRow_slotWiring (C.nativeLength_pos I) wireSpec.1
    (indices u) hindex fit i


theorem rowsArity_of_indices (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (fit : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (valid : C.Valid) (u : Fin (C.shares I)) (i : Fin (C.matrixSide I)) :
    (C.rows I wirings u i).arity = C.generator.arity := by
  rw [rows_of_indices indices hindices wirings hwirings fit valid u i]
  exact (valid.1.2.2.1 (C.nativeLength I) (C.nativeLength_pos I)).1 (indices u)
    ((PMF.mem_support_pi_iff _ indices).mp hindices u) (i.castLE fit)

theorem rowsEval_of_indices (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (fit : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (seedFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (valid : C.Valid) (tapes : OrderSeedTapes C I) :
    let seeds : OrderSeedColumns C I := OutputMatrix.columnSeedsFromFields (C.nativeGenerator I) seedFits
      (fun u => bitsLeft (n := SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (wirings u)) tapes
    (fun u a j i => (C.rows I wirings u i).eval (seeds u a j)) =
      fun u a j => slotPrefix fit ((C.nativeGenerator I).tapeEval seedFits (indices u) (tapes u a j)) := by
  intro seeds
  let A := C.nativeGenerator I
  have shape := valid.1.2.2.1 (C.nativeLength I) (C.nativeLength_pos I)
  funext u a j i
  have hindex := (PMF.mem_support_pi_iff _ indices).mp hindices u
  have frameFits := (A.tapeFits_of_seedCosts shape.2.2 valid.2.2.2).1 (indices u) hindex
  have left {l r : ℕ} (x : def_bits l) (y : def_bits r) : bitsLeft (bitsAppend x y) = x :=
    funext (Fin.append_left x y)
  have hseed : seeds u a j = A.seedFromTape seedFits (indices u) (tapes u a j) := by
    change A.seedFromField seedFits (bitsLeft (n := SPRG.publicFieldLength
      (C.nativeLength I) C.constants.tapeExponent) (wirings u)) (tapes u a j) = _
    rw [wiring_of_indices indices wirings hwirings fit u, AtLength.tapeWiring]
    dsimp only [SPRG.publicFieldLength]
    rw [left]
    unfold AtLength.seedFromField
    rw [unframe_frame _ frameFits]
    rfl
  rw [rows_of_indices indices hindices wirings hwirings fit valid u i, hseed]
  exact (shape.2.1 (indices u) hindex _ _).symm


theorem uniformSeedTapes_slots (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (fit : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch)
    (seedFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I) :
    (PMF.uniformOfFintype (OrderSeedTapes C I)).map (fun tapes u a j =>
      slotPrefix fit ((C.nativeGenerator I).tapeEval seedFits (indices u) (tapes u a j))) =
      matrixSlotLawGiven (types := C.matrixTypes I) (C.nativeGenerator I) fit seedFits indices none := by
  unfold matrixSlotLawGiven
  simp only [Option.any_none, Bool.false_eq_true, ite_false, AtLength.tapeLaw, PMF.map_comp,
    Function.comp_def, PMF.pi_map, uniformBits, PMF.pi_uniformOfFintype]

end Obfuscation.FE1

end
