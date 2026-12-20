module

public import Obfuscation.Lib.FE1.SimulationCircuit
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.BitString.Block

/-!
Outside Lean: cslib-frontier `PMF.uniformOfFintype_map_equiv`,
`BitString.blocksEquiv_symm_apply`, and Mathlib `Fintype.equivFin`, `Equiv.arrowCongr`,
`Fin.append_left`, `Fin.append_right` and `PMF.map_comp`.
Checks the exact law and resource charge of the encoded one-share simulation algorithm.
-/

public noncomputable section

namespace Obfuscation.Sharing

open Cslib Cslib.Probability.PMF Routing

abbrev simTapeWidth (q ellP W h S₀ XLen : ℕ) := Fintype.card (SimTapeCoordinate q ellP W h S₀ XLen)

abbrev simGroupInputWidth (F : def_pairing) (κ q ellP : ℕ) := F.descriptionLength κ + simDisclosureWidth F κ q ellP

@[expose] def simTapeOrdinal (q ellP W h S₀ XLen : ℕ) :
    SimTapeCoordinate q ellP W h S₀ XLen ≃ Fin (simTapeWidth q ellP W h S₀ XLen) := Fintype.equivFin _

/-- Description and disclosure are ordinary inputs. A separately drawn fair tape
contains all the independent bits of `simLaw`. -/
@[expose] def simEncodedAlgorithm {q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) :
    def_algo (simGroupInputWidth F κ q ellP) (simViewWidth F κ q ellP W h S₀) :=
  let inputWidth := simGroupInputWidth F κ q ellP
  let tapeWidth := simTapeWidth q ellP W h S₀ XLen
  let desc : Fin (F.descriptionLength κ) → Fin (inputWidth + tapeWidth) :=
    Fin.castAdd tapeWidth ∘ Fin.castAdd (simDisclosureWidth F κ q ellP)
  let disclosure : Fin (simDisclosureWidth F κ q ellP) → Fin (inputWidth + tapeWidth) :=
    Fin.castAdd tapeWidth ∘ Fin.natAdd (F.descriptionLength κ)
  let powers (i : OpeningIndex q ellP) (j : Fin (F.elementLength .two κ)) :=
    disclosure (Fin.castAdd _ (finProdFinEquiv (openingIndex q ellP i, j)))
  { coins := tapeWidth
    circuit := simViewCircuit F κ data u outside
      (Fin.natAdd inputWidth ∘ simTapeOrdinal q ellP W h S₀ XLen) desc powers disclosure }

set_option maxRecDepth 2048 in
theorem simEncodedAlgorithm_run {q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (d : F.Desc κ) (powers : Disclosure F κ d q ellP)
    (fair : def_bits (simTapeWidth q ellP W h S₀ XLen)) :
    (simEncodedAlgorithm F κ data u outside).run
      (bitsAppend (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers)) fair =
    encodeSimView F κ d (simFromTape F κ d data u outside powers (fair ∘ simTapeOrdinal q ellP W h S₀ XLen)) := by
  let inputWidth := simGroupInputWidth F κ q ellP
  let tapeWidth := simTapeWidth q ellP W h S₀ XLen
  let desc : Fin (F.descriptionLength κ) → Fin (inputWidth + tapeWidth) :=
    Fin.castAdd tapeWidth ∘ Fin.castAdd (simDisclosureWidth F κ q ellP)
  let disclosure : Fin (simDisclosureWidth F κ q ellP) → Fin (inputWidth + tapeWidth) :=
    Fin.castAdd tapeWidth ∘ Fin.natAdd (F.descriptionLength κ)
  let scalar (i : OpeningIndex q ellP) (j : Fin (F.elementLength .two κ)) :=
    disclosure (Fin.castAdd _ (finProdFinEquiv (openingIndex q ellP i, j)))
  let tape := Fin.natAdd inputWidth ∘ simTapeOrdinal q ellP W h S₀ XLen
  let word := bitsAppend (bitsAppend (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers)) fair
  have hd : word ∘ desc = F.encodeDesc κ d := by
    funext j
    exact (Fin.append_left (bitsAppend (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers)) fair _).trans
      (Fin.append_left (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers) j)
  have hDis : word ∘ disclosure = encodeSimDisclosure F κ d powers := by
    funext j
    exact (Fin.append_left (bitsAppend (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers)) fair _).trans
      (Fin.append_right (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers) j)
  have hPow (i : OpeningIndex q ellP) : word ∘ scalar i = F.encode .two κ d (powers.scalarPower i) := by
    funext j
    have h := congrFun hDis (Fin.castAdd _ (finProdFinEquiv (openingIndex q ellP i, j)))
    change (word ∘ scalar i) j = _
    rw [show (word ∘ scalar i) j = _ from h]
    simp [encodeSimDisclosure, Fin.append_left, BitString.blocksEquiv_symm_apply]
  have hTape : word ∘ tape = fair ∘ simTapeOrdinal q ellP W h S₀ XLen := by
    funext j
    exact Fin.append_right (bitsAppend (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers)) fair _
  change evalCircuit (simViewCircuit F κ data u outside tape desc scalar disclosure) word = _
  rw [eval_simViewCircuit F κ data u outside tape desc scalar disclosure word d powers hd hPow hDis, hTape]

set_option maxRecDepth 2048 in
/-- This sampler realizes the encoded law at every description and every disclosure. -/
theorem simEncodedAlgorithm_law {q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (d : F.Desc κ) (powers : Disclosure F κ d q ellP) :
    (simEncodedAlgorithm F κ data u outside).law
        (bitsAppend (F.encodeDesc κ d) (encodeSimDisclosure F κ d powers)) =
      (simLaw F κ d data u outside powers).map (encodeSimView F κ d) := by
  let e := Equiv.arrowCongr (simTapeOrdinal q ellP W h S₀ XLen).symm (Equiv.refl Bool)
  rw [simLaw_eq_fairTape, ← uniformOfFintype_map_equiv e, PMF.map_comp, PMF.map_comp]
  unfold def_algo.law
  refine congrArg (fun f => (uniformBits (simTapeWidth q ellP W h S₀ XLen)).map f) ?_
  funext tape
  exact simEncodedAlgorithm_run F κ data u outside d powers tape

open OpenPower in
/-- Port, arithmetic and group-operation charges for the encoded sampler. -/
@[expose] def simEncodedSizeBudget (F : def_pairing) (κ q ellP W h S₀ XLen : ℕ) : ℕ :=
  simGroupInputWidth F κ q ellP + simTapeWidth q ellP W h S₀ XLen +
  2 * simViewWidth F κ q ellP W h S₀ + simEmissionWidth q ellP W h S₀ * simEmissionGateBound q ellP W h S₀ +
  simOpeningCount q ellP * (3 + 63 * (openedWidth ellP W (h + 1) + 1) ^ 2 + 3 * F.gateBound κ +
    openedWidth ellP W (h + 1) * (9 * F.elementLength .two κ + 3)) +
  (2 * (openedWidth ellP W (h + 1) + 1) * simOpeningCount q ellP) * F.gateBound κ

theorem simEncodedAlgorithm_size {q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) :
    circuitSize (simEncodedAlgorithm F κ data u outside).circuit ≤
      simEncodedSizeBudget F κ q ellP W h S₀ XLen := by
  unfold simEncodedAlgorithm
  exact simViewCircuit_size ..

end Obfuscation.Sharing

end
