module

import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Defs.FE1.MainDimensions
import Obfuscation.Defs.FE1.MainPrimitives
import Obfuscation.Defs.FE1.OrderHonest
import Obfuscation.Defs.FE1.SelectorHybrid
import Obfuscation.Lib.SPRG.IdentitySeed
import Obfuscation.Sanity.AsymmetricPairing
import CslibFrontier.Probability.Product
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
Pointwise checks for the selector, order, share and exponent-garbling laws,
and for the primitives used in the proof of `thm:main`.
-/

noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing
open Cslib.Probability.PMF (pi pi_map_eval uniformOfFintype uniformOfFintype_pi_map_eval)
open scoped Cslib.Probability.PMF

private abbrev toyPairing := Obfuscation.Sanity.threeElementPairing

private def toyPair : Fin 1 × Fin 1 := (0, 0)

-- At base one there is only one placement. Its flag goes in entry zero.
example :
    let guess : SelectorGuess 0 := (⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩)
    let flag := selectorFlagBit toyPairing 0
    (selectorSimulatedPowers (F := toyPairing) (r := 0) ()
      (fun _ : Fin 1 × Fin 1 => fun bit => bit == flag)).map
      (fun power => (power toyPair guess flag 0, power toyPair guess flag 1)) =
        PMF.pure (bracketElement toyPairing .two 0 () 1, bracketElement toyPairing .two 0 () 0) := by
  classical
  dsimp only
  have uniqueDigit (a b : SelectorDigit 0) : a = b := by
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    change a.val < 1 at ha
    change b.val < 1 at hb
    omega
  have uniqueGuess (a b : SelectorGuess 0) : a = b :=
    Prod.ext (uniqueDigit _ _) (uniqueDigit _ _)
  have atPlacement (guess : Fin 1 × Fin 1 → SelectorGuess 0) :
      (⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩) = guess toyPair := uniqueGuess _ _
  rw [selectorSimulatedPowers, PMF.map_bind]
  conv_rhs =>
    rw [← PMF.bind_const (selectorShiftLaw 0 (Fin 1) (Fin 1))
      (PMF.pure (bracketElement toyPairing .two 0 () 1, bracketElement toyPairing .two 0 () 0))]
  congr 1
  funext placement
  simp only [PMF.map_comp, Function.comp_def, ite_eq_left (atPlacement placement),
    ↓reduceIte, beq_self_eq_true, selectorBitValue, show (1 : Fin 2) ≠ 0 by decide]
  exact PMF.map_const _ _

private def rowFixture : SelectorData toyPairing 0 1 (Fin 1) (Fin 1) Unit where
  old := ()
  earlier := ()
  sum := fun _ => ⟨1, by decide +kernel⟩
  base := fun _ => ⟨0, fun _ => 0⟩
  row := fun _ => 0
  masks := fun _ => ⟨0, fun _ => 0⟩

private def rowDigit : SelectorDigit 1 := ⟨0, by decide +kernel⟩

private abbrev rowGuess : SelectorGuess 1 := (rowDigit, rowDigit)

private def rowBit : SelectorPayloadBit toyPairing 0 := ⟨0, by decide +kernel⟩

-- The row of ordinal zero uses the raw matrix product at prefix zero.
example :
    (selectorRowsPowers () rowFixture 0).map (fun power => power toyPair rowGuess rowBit 0) =
      (selectorConditionalCoins () rowFixture).map (fun tape =>
        bracketElement toyPairing .two 0 ()
          ((tape.rawMatrix rowBit 0 rowDigit).mulVec (tape.rawColumn rowBit 0 rowDigit) 0 *
              selectorDifference tape toyPair 1 rowGuess +
            selectorBitValue (selectorPayload tape (rowFixture.base toyPair)
              rowFixture.row toyPair rowGuess rowBit))) := by
  classical
  have boundary :
      ¬ selectorRowOrdinal rowBit (Fintype.equivFin (Fin 1) 0) rowGuess.1 (0 : Fin 2) < 0 :=
    Nat.not_lt_zero _
  rw [selectorRowsPowers, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, toyPair, rowFixture]
  simp_rw [ite_eq_right boundary]
  rw [PMF.map]
  congr 1
  funext tape
  exact PMF.map_const _ _

-- Extending the prefix to one switches that same row to the independent draw.
example :
    (selectorRowsPowers () rowFixture 1).map (fun power => power toyPair rowGuess rowBit 0) =
      (selectorConditionalCoins () rowFixture).bind (fun tape =>
        (uniformOfFintype (toyPairing.Scalar 0 ())).map
          (fun row => bracketElement toyPairing .two 0 ()
            (row * selectorDifference tape toyPair 1 rowGuess +
              selectorBitValue (selectorPayload tape (rowFixture.base toyPair)
                rowFixture.row toyPair rowGuess rowBit)))) := by
  classical
  have ordinal :
      selectorRowOrdinal rowBit (Fintype.equivFin (Fin 1) 0) rowGuess.1 (0 : Fin 2) < 1 := by
    have grid : ((Fintype.equivFin (Fin 1)) 0).val = 0 := by
      have bound := ((Fintype.equivFin (Fin 1)) 0).isLt
      simp only [Fintype.card_fin] at bound
      omega
    simp [selectorRowOrdinal, rowBit, rowDigit, grid]
  simp only [selectorRowsPowers, PMF.map_bind, PMF.map_comp, Function.comp_def, toyPair, rowFixture]
  simp_rw [ite_eq_left ordinal]
  apply congrArg (PMF.bind (selectorConditionalCoins () rowFixture))
  funext tape
  let pick (rows : SelectorProductIndex toyPairing 0 1 (Fin 1) (Fin 1) → toyPairing.Scalar 0 ()) :=
    rows ((rowBit, 0, rowDigit, 0), (0, rowDigit))
  let read (row : toyPairing.Scalar 0 ()) := bracketElement toyPairing .two 0 ()
    (row * selectorDifference tape toyPair 1 rowGuess +
      selectorBitValue (selectorPayload tape (rowFixture.base toyPair) rowFixture.row toyPair rowGuess rowBit))
  change PMF.map (read ∘ pick) _ = PMF.map read _
  rw [← PMF.map_comp]
  apply congrArg (PMF.map read)
  let : DecidableEq (Fin 1) := Classical.decEq _
  exact uniformOfFintype_pi_map_eval _

private abbrev firstPosition : Position 0 := ⟨.computation, 0⟩

private def outputLayout : Layout 0 0 1 where
  cell _ := .const true
  output _ := firstPosition

-- A fixed active colour of zero leaves the output value in the mask.
example :
    let mask : Sharing.OpeningIndex 0 0 := ((0, 0), scalarIndex .computation .mask)
    terminalGarblingScalar (F := toyPairing) (κ := 0) (d := ()) outputLayout
      (fun _ => true) (fun _ _ => false) 0 0 mask = bracketElement toyPairing .two 0 () 1 ∧
    terminalGarblingScalar (F := toyPairing) (κ := 0) (d := ()) outputLayout
      (fun _ => false) (fun _ _ => false) 0 0 mask = bracketElement toyPairing .two 0 () 0 := by
  exact ⟨rfl, rfl⟩

-- A layer at step zero has an empty processed prefix and uses the first position.
example {n o : ℕ} (layout : Layout 1 n o) (x : def_bits n) (step : Fin (orderedPositions 1).length)
    (first : step.val = 0) :
    garblingChallengeLaw toyPairing 0 0 layout x step true =
      (mddhSample toyPairing 0 2 (wB 0) 1 (uniformMDDHBase toyPairing 0 2 (wB 0)) true).bind
        (fun sample =>
          let d := sample.desc
          let matrix := def_bracket toyPairing .two 0 d sample.matrix.transpose
          let row := fun j => bracketElement toyPairing .two 0 d (sample.response j 0)
          (garblingLayerLaw layout x matrix [] (some ((orderedPositions 1).get step, row))).map
            (fun powers => ⟨d, powers⟩)) := by
  simp only [garblingChallengeLaw, first, List.take_zero]

-- Read one bit of the actual issued key and ciphertext serialization.
example {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}
    (H : OrderHonestState S) :
    let key := S.issue H.setupTail
    let ct := H.encryption.ciphertext
    H.sentView (n := 1) 0 = (viewWord key ct.1 (fun t => (ct.2 t).word)).headD false := by
  simp only [OrderHonestState.sentView, Cslib.BitString.ofList, List.headD_eq_getD, Fin.val_zero]

private def onesBlock : SPRG.AtLength 1 1 where
  indexWidth := 0
  idSampler := ⟨0, .wiring Cslib.Circuits.Boolean.signature Fin.elim0⟩
  wire := fun _ _ => ⟨0, Fin.elim0, fun _ => true⟩
  evaluate := fun _ _ _ => true
  publicCapacity := 0
  publicString := fun _ => []
  seedSampler := SPRG.copySeed 1

private def slotFixture : PMF (MatrixSlots 2 2 1) :=
  matrixSlotLawGiven onesBlock (by decide) (tape := 1) (by decide)
    (fun _ => Fin.elim0) (some (1, 1))

-- Only the first column of share one is replaced. The boundary and other share
-- still have the genuine column, which is all ones in this fixture.
example :
    slotFixture.map (fun cols => cols 1 0 0) = uniformBits 1 ∧
    slotFixture.map (fun cols => cols 1 1 0) = PMF.pure (fun _ => true) ∧
    slotFixture.map (fun cols => cols 0 0 0) = PMF.pure (fun _ => true) := by
  have marginal (p : Fin 2 → Fin 2 → Fin 1 → PMF (def_bits 1)) (s t : Fin 2) :
      (Cslib.Probability.PMF.pi (fun i => Cslib.Probability.PMF.pi (fun j =>
        Cslib.Probability.PMF.pi (p i j)))).map (fun cols => cols s t 0) = p s t 0 := by
    change (pi (fun i => pi (fun j => pi (p i j)))).map
      ((fun cols => cols 0) ∘ ((fun cols => cols t) ∘ (fun cols => cols s))) = _
    simp only [← PMF.map_comp, pi_map_eval]
  have genuine (idx : def_bits onesBlock.indexWidth) :
      (onesBlock.tapeLaw (by decide : onesBlock.seedSampler.coins ≤ 1) idx).map
        (slotPrefix (grid := 1) (by decide)) = PMF.pure (fun _ => true) := by
    rw [SPRG.AtLength.tapeLaw, PMF.map_comp]
    change (uniformBits 1).map (Function.const _ (fun _ => true)) = _
    exact PMF.map_const _ _
  have rank₀ : (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))).val = 0 := by decide
  have rank₁ : (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))).val = 1 := by decide
  simp only [slotFixture, matrixSlotLawGiven, marginal, Option.any, rank₀, rank₁]
  refine ⟨rfl, ?_, genuine Fin.elim0⟩
  simpa only [show ¬ 1 < 1 by decide, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
    using genuine Fin.elim0

-- The second share has the factor for an earlier miss; the first share has none.
example :
    let good : def_bits 1 → unitInterval := fun _ => ⟨1 / 2, by norm_num⟩
    let indices : MatrixIndices 2 1 := fun _ _ => false
    firstGoodDensity good 0 indices = 1 / 2 ∧ firstGoodDensity good 1 indices = 1 / 4 := by
  have earlier₀ : Finset.univ.filter (fun u : Fin 2 => u < 0) = ∅ := by decide
  have earlier₁ : Finset.univ.filter (fun u : Fin 2 => u < 1) = {0} := by decide
  dsimp only
  unfold firstGoodDensity Trees.firstGoodWeight
  rw [earlier₀, earlier₁, Finset.prod_empty, Finset.prod_singleton]
  norm_num

private def onesStep : def_bits (1 * onesBlock.indexWidth) → def_prg 1 :=
  fun _ => Compiler.literal (fun _ => true)

-- One doubling step gives the same two-bit pad for both possible seeds.
example :
    let message : def_bits 2 := ![false, true]
    symView (width := 1) (qId := 0) onesBlock onesStep (by decide) (by decide) message =
      PMF.pure (![true, false] : def_bits 2) := by
  dsimp only
  have enc (key : def_bits 1) :
      symEncrypt (qId := 0) onesBlock onesStep (by decide) (by decide) key ![false, true] =
        (![true, false] : def_bits 2) := by
    revert key
    decide
  simp only [symView, enc]
  exact PMF.map_const _ _

-- The key-bound term vanishes, leaving the floor of sixteen.
example : mainSecurityExponent (0 : Polynomial ℕ) = 16 := by
  norm_num [mainSecurityExponent, show Nat.clog 2 2 = 1 by decide +kernel]

-- When setup succeeds, the kernel binds the root law to the actual downstream
-- simulation and encoder for that plan.
example {C : Configuration} {I : Instance} {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) (S : SetupPlan C I o)
    (ready : orderSetupGivenIndices f hasRoot indices = PMF.pure (some S)) :
    orderTerminalKernel (n := 1) f x hasRoot indices slots =
      (orderRootPowerLaw S.sharing (S.groups ⟨0, S.hk⟩) x slots).bind
        (S.orderTerminalFromPowers (n := 1)) := by
  simp only [orderTerminalKernel, ready, PMF.pure_bind, Option.elim]

end Obfuscation.FE1

end
