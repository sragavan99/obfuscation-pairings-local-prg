module

public import Obfuscation.Lib.Univ.NormalizationAgreement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev ProgramInput := UnivParameters × List Bool

abbrev encProgramInput : ProgramInput ↪ List Bool := encProd univParameterEncoding encBits

def normalizeSourceWord (p : ProgramInput) : Option (List DemandData × List Bool) :=
  (readProgramCode p.2).map fun code =>
    normalizeProgramCode (bridgeSiteCount p.1.1) p.1.2.1 (clampProgramCode (p.1.2.1 + p.1.1) code)

theorem normalizeSourceWord_polyTime : ComputableInPolyTime normalizeSourceWord
    encProgramInput (encSilentOption encNormalizationOutput) := by
  let eCode := Circuit.encCode circuitGateEncoding
  let hP := fst encProgramInput eCode
  let hShape := hP.fst'
  let hS := hShape.fst'
  let hN := hShape.snd'.fst'
  let hCap := unary_add' hN hS
  let hRaw := clampProgramCode_polyTime.comp (hCap.prod (snd encProgramInput eCode))
  let hSites := univParameters_sites_polyTime.comp hShape
  let hNormalize := normalizeProgramCode_polyTime.comp (hSites.prod (hN.prod hRaw))
  have h := (readProgramCode_polyTime.comp (snd univParameterEncoding encBits)).optionElimWithInput
    (body := fun (p : ProgramInput) (code : CircuitCode) => some (normalizeProgramCode (bridgeSiteCount p.1.1) p.1.2.1
      (clampProgramCode (p.1.2.1 + p.1.1) code)))
    (const none) ((optionSome encNormalizationOutput).comp hNormalize)
  exact h.of_enc_eq fun p => by cases hRead : readProgramCode p.2 <;> simp [normalizeSourceWord, hRead]

private theorem publicSiteCount_ge (S : ℕ) : S ≤ bridgeSiteCount S := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (16 * S)
  exact (show S ≤ 16 * S by omega).trans h

theorem normalizeSourceWord_spec {S n o : ℕ} (C : BoundedCircuit S n o) :
    ∃ normalized, normalizeCircuit (bridgeSiteCount S) C.val = some normalized ∧
      normalizeSourceWord ((S, n, o), List.ofFn (def_code C)) =
        some (normalized.wires.toList.map WireDemand.asData, normalized.tables.toList) := by
  have hCap := C.property.trans (publicSiteCount_ge S)
  obtain ⟨normalized, hNorm, _⟩ := normalizeCircuit_some C.val hCap
  refine ⟨normalized, hNorm, ?_⟩
  simp only [normalizeSourceWord, readProgramCode_def_code, Option.map_some, clampProgramCode_code]
  rw [normalizeProgramCode_eq C.val hCap hNorm]

abbrev ProgramRouter := ℕ × List DemandData → Option (List Bool)

abbrev encProgramRouterInput : (ℕ × List DemandData) ↪ List Bool :=
  encProd encUnary (encList encDemandData)

def routerMatches (router : ProgramRouter) : Prop :=
  ∀ S (wires : Array WireDemand),
    router (S, wires.toList.map WireDemand.asData) = (routerProgram (bridgeDepth S) wires).map Array.toList

def rawProgramWord (router : ProgramRouter) (p : ProgramInput) : List Bool :=
  let width := bridgeProgramWidth p.1.1
  let fallback := List.replicate width false
  (normalizeSourceWord p).elim fallback fun normalized =>
    (router (p.1.1, normalized.1)).elim fallback fun controls =>
      let bits := controls ++ normalized.2
      if bits.length = width then bits else fallback

def paddedProgramWord (router : ProgramRouter) (p : ProgramInput) : List Bool :=
  rawProgramWord router p ++
    List.replicate (bridgePaddedProgramWidth p.1.1 - bridgeProgramWidth p.1.1) false

private theorem programRouterWord_polyTime {router : ProgramRouter}
    (hRouter : ComputableInPolyTime router encProgramRouterInput (encSilentOption encBits)) :
    ComputableInPolyTime (paddedProgramWord router) encProgramInput encBits := by
  let hs := (fst univParameterEncoding encBits).fst'
  let hPw := bridgeProgramWidth_polyTime.comp hs
  let hPad := bridgePaddedProgramWidth_polyTime.comp hs
  let hDefault := (bitsReplicate false).comp hPw
  let ePair := encProd encProgramInput encNormalizationOutput
  let hp := fst encProgramInput encNormalizationOutput
  let hn := snd encProgramInput encNormalizationOutput
  let hControls := hRouter.comp (hp.fst'.fst'.prod hn.fst')
  let hBits := ComputableInPolyTime.bitsAppend (snd ePair encBits)
    (listToBits.comp (fst ePair encBits).snd'.snd')
  let hWidth := hPw.comp (fst ePair encBits).fst'
  let hResult := ite' (unary_beq (length_bits.comp hBits) hWidth) hBits
    (hDefault.comp (fst ePair encBits).fst')
  have hBranch := hControls.optionElimWithInput
    (body := fun (p : ProgramInput × (List DemandData × List Bool)) (controls : List Bool) =>
      if (controls ++ p.2.2).length == bridgeProgramWidth p.1.1.1 then controls ++ p.2.2
      else List.replicate (bridgeProgramWidth p.1.1.1) false)
    (hDefault.comp hp) hResult
  have hRaw := normalizeSourceWord_polyTime.optionElimWithInput
    (body := fun (p : ProgramInput) (normalized : List DemandData × List Bool) =>
      (router (p.1.1, normalized.1)).elim (List.replicate (bridgeProgramWidth p.1.1) false)
        (fun controls =>
          if (controls ++ normalized.2).length == bridgeProgramWidth p.1.1
          then controls ++ normalized.2 else List.replicate (bridgeProgramWidth p.1.1) false))
    hDefault hBranch
  have hRaw' : ComputableInPolyTime (rawProgramWord router) encProgramInput encBits :=
    hRaw.of_enc_eq fun p => by
      cases hp : normalizeSourceWord p with
      | none => simp [rawProgramWord, hp]
      | some z =>
        cases hr : router (p.1.1, z.1) with
        | none => simp [rawProgramWord, hp, hr]
        | some controls => simp [rawProgramWord, hp, hr, beq_iff_eq]
  exact ComputableInPolyTime.bitsAppend hRaw' ((bitsReplicate false).comp (unary_sub' hPad hPw))

private theorem getD_word_eq {n : ℕ} (bits : Array Bool) (h : bits.size = n) :
    (List.ofFn fun i : Fin n => bits[i.val]?.getD false) = bits.toList := by
  apply List.ext_getElem (by simpa using h.symm)
  intro j hj hj'
  have hjSize : j < bits.size := by simpa using hj'
  simp [Array.getElem?_eq_getElem hjSize]

private theorem rawProgramWord_spec {router : ProgramRouter} (hRouter : routerMatches router)
    {S n o : ℕ} (C : BoundedCircuit S n o) :
    rawProgramWord router ((S, n, o), List.ofFn (def_code C)) =
      List.ofFn ((def_univ_construction S n o).compile C) := by
  obtain ⟨normalized, hNorm, hRead⟩ := normalizeSourceWord_spec C
  let prg := routerProgram (bridgeDepth S) normalized.wires
  have hRoute := hRouter S normalized.wires
  have hCompile : (def_univ_construction S n o).compile C =
      (prg.bind fun controls =>
        let bits := controls ++ normalized.tables
        if bits.size = bridgeProgramWidth S then some (fun i : Fin (bridgeProgramWidth S) =>
          bits[i.val]?.getD false) else none).getD (fun _ => false) := by
    change (programAtDepth (bridgeDepth S) C.val).getD _ = _
    unfold programAtDepth
    rw [show 2 ^ bridgeDepth S = bridgeSiteCount S from rfl, hNorm]
    rfl
  simp only [rawProgramWord, hRead, Option.elim_some]
  rw [hRoute, hCompile]
  change (prg.map Array.toList).elim _ _ = _
  cases hp : prg with
  | none => simp [List.ofFn_const]
  | some controls =>
    simp only [Option.map_some, Option.elim_some, Option.bind_some]
    have hLists : controls.toList ++ normalized.tables.toList = (controls ++ normalized.tables).toList :=
      Array.toList_append.symm
    rw [hLists, Array.length_toList]
    split
    · rename_i hSize
      exact (getD_word_eq _ hSize).symm
    · simp [List.ofFn_const]

private theorem paddedProgram_ofFn {S n o : ℕ} (U : BridgeUniversal S n o)
    (hS : 0 < S) (C : BoundedCircuit S n o) :
    List.ofFn (U.paddedProgram C) = List.ofFn (U.compile C) ++
      List.replicate (bridgePaddedProgramWidth S - bridgeProgramWidth S) false := by
  have hWidth := bridgeProgramWidth_le_padded hS
  apply List.ext_getElem
  · simp
    omega
  · intro i hi _
    simp only [List.getElem_ofFn, BridgeUniversal.paddedProgram]
    by_cases hRaw : i < bridgeProgramWidth S
    · simp only [dite_eq_left hRaw]
      rw [List.getElem_append_left (by simpa using hRaw), List.getElem_ofFn]
    · rw [dite_eq_right hRaw, List.getElem_append_right (by simpa using Nat.le_of_not_gt hRaw),
        List.getElem_replicate]

/-- Supplying the exact router word algorithm suffices for the program side of uniformity. -/
theorem universalProgramUniform_of_router {router : ProgramRouter}
    (hRouter : ComputableInPolyTime router encProgramRouterInput (encSilentOption encBits))
    (hMatches : routerMatches router) :
    ∃ buildProgram : UnivParameters × List Bool → List Bool,
      ComputableInPolyTime buildProgram (encProd univParameterEncoding encBits) encBits ∧
      ∀ S n o (hS : 0 < S) (C : BoundedCircuit S n o),
        buildProgram ((S, n, o), List.ofFn (def_code C)) = List.ofFn ((paddedUniversal S n o hS).program C) := by
  refine ⟨paddedProgramWord router, programRouterWord_polyTime hRouter, ?_⟩
  intro S n o hS C
  rw [paddedProgramWord, rawProgramWord_spec hMatches C]
  exact (paddedProgram_ofFn _ hS C).symm

end Obfuscation.Universal

end
