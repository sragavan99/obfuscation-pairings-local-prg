module

public import Obfuscation.Lib.FE1.TerminalAnnotatedForest
public import Obfuscation.Lib.FE1.TerminalCandidateWords
public import Obfuscation.Lib.FE1.TerminalDirectProducts
public import Obfuscation.Lib.FE1.TerminalInstructionWord
public import Obfuscation.Lib.FE1.TerminalLayoutMachine
public import Obfuscation.Lib.FE1.TerminalLiveForest
public import Obfuscation.Lib.FE1.TerminalProductListLaw
import Obfuscation.Lib.Bilinear.ForestDepthLaw

/-!
Outside Lean: cslib-frontier's polynomial-time `mapConst`,
`filterWithInput`, `listAppend'`, and unary-to-binary conversion.
Checks computation of the complete terminal instruction word from the
live wiring and fixed root, seed, and schedule data.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalProductMembersInput := ℕ × List TerminalAnnotatedNode
abbrev TerminalProductMembersInputEncoding := encProd encUnary (encList TerminalAnnotatedNodeEncoding)

def terminalProductMembers (p : TerminalProductMembersInput) : List TerminalProductMember :=
  (p.2.filter fun node => terminalNodeLevel node.1 == p.1).map fun node => ((node.1.1.1, node.1.2.1), node.2)

theorem terminalProductMembers_polyTime :
    ComputableInPolyTime terminalProductMembers TerminalProductMembersInputEncoding
      (encList TerminalProductMemberEncoding) := by
  let h := id' (encIn := TerminalProductMembersInputEncoding)
  let old := fst TerminalProductMembersInputEncoding TerminalAnnotatedNodeEncoding
  let node := snd TerminalProductMembersInputEncoding TerminalAnnotatedNodeEncoding
  let test := decide_eq' (terminalNodeLevel_polyTime.comp node.fst') old.fst'
  let row := id' (encIn := TerminalAnnotatedNodeEncoding)
  let member := (row.fst'.fst'.fst'.prod row.fst'.snd'.fst').prod row.snd'
  have hFilter := filterWithInput
    (test := fun (p : TerminalProductMembersInput) (node : TerminalAnnotatedNode) => decide (terminalNodeLevel node.1 = p.1))
    h.snd' (by simpa only [Function.comp_def] using test)
  apply ((map member).comp hFilter).of_enc_eq
  intro p
  simp only [terminalProductMembers, Function.comp_apply]
  rfl

theorem terminalProductMembers_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (literals : RootLiterals k M m roots) (t : ℕ) :
    terminalProductMembers (t, (D.terminalSymbolicForest literals).map TerminalSymbolicNode.rawAnnotated) =
      (D.terminalProductNodes literals t).map TerminalSymbolicNode.rawProductMember := by
  simp only [terminalProductMembers, List.filter_map, List.map_map, DescentPlan.terminalProductNodes]
  congr 2
  funext node
  change (terminalNodeLevel (terminalRawNode node.publicShape) == t) = _
  rw [terminalNodeLevel_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rfl

abbrev TerminalInstructionAdvice := (TerminalLiveLevelAdvice × TerminalLayoutAdvice) ×
  (TerminalLiteralTable × List RawPointer) × ℕ × ℕ
abbrev TerminalInstructionAdviceEncoding := encProd (encProd TerminalLiveLevelAdviceEncoding TerminalLayoutAdviceEncoding)
  (encProd (encProd TerminalLiteralTableEncoding (encList rawPointerEncoding)) (encProd encUnary encUnary))
abbrev TerminalInstructionInput := TerminalInstructionAdvice × List Bool
abbrev TerminalInstructionInputEncoding := encProd TerminalInstructionAdviceEncoding Turing.MultiTapeTM.encBits

def terminalInstructionAnnotated (k : ℕ) (p : TerminalInstructionInput) : List TerminalAnnotatedNode :=
  let forest := p.1.1.1.1
  let address := terminalLiveAddresses (forest, p.2)
  terminalAnnotatedForest k ((forest.2.1.1, forest.2.1.2, address), p.1.2.2.1, p.1.2.1.1)

private theorem terminalInstructionAnnotated_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalInstructionAnnotated k) TerminalInstructionInputEncoding
      (encList TerminalAnnotatedNodeEncoding) := by
  let h := id' (encIn := TerminalInstructionInputEncoding)
  let forest := h.fst'.fst'.fst'.fst'
  let addr := terminalLiveAddresses_polyTime.comp (forest.prod h.snd')
  exact (terminalAnnotatedForest_polyTime k).comp
    ((forest.snd'.fst'.fst'.prod (forest.snd'.fst'.snd'.prod addr)).prod
      (h.fst'.snd'.snd'.fst'.prod h.fst'.snd'.fst'.fst'))

def terminalInstructionCandidates (k : ℕ) (p : TerminalInstructionInput) : List RawPointer :=
  let payload := p.1.1.2.2.1.1
  let bits := p.1.2.2.2
  let headers := (List.range k).map fun t => terminalSelectorHeaders k
    (terminalLiveLevelInput k t (p.1.1.1, p.2))
  p.1.2.1.2 ++ terminalWeightCandidates ((payload, bits), headers)

private theorem terminalInstructionCandidates_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalInstructionCandidates k) TerminalInstructionInputEncoding
      (encList rawPointerEncoding) := by
  let h := id' (encIn := TerminalInstructionInputEncoding)
  have headers : ComputableInPolyTime (fun p : TerminalInstructionInput => (List.range k).map fun t =>
    terminalSelectorHeaders k (terminalLiveLevelInput k t (p.1.1.1, p.2))) TerminalInstructionInputEncoding
      (encList (encList TerminalSelectorHeaderEncoding)) := by
    apply mapConst (List.range k)
    intro t _
    exact (terminalSelectorHeaders_polyTime k).comp
      ((terminalLiveLevelInput_polyTime k t).comp (h.fst'.fst'.fst'.prod h.snd'))
  have args := h.fst'.fst'.snd'.snd'.fst'.fst'.prod h.fst'.snd'.snd'.snd'
  exact listAppend' h.fst'.snd'.fst'.snd' (terminalWeightCandidates_polyTime.comp (args.prod headers))

def terminalInstructionLevelProducts (k t : ℕ) (p : TerminalInstructionInput) :
    List RawProduct × List (Option RawProduct) :=
  let forest := p.1.1.1.1
  let dims := forest.2.1.1
  let literals := p.1.2.1.1
  let addr := terminalLiveAddresses (forest, p.2)
  let candidates := terminalInstructionCandidates k p
  if forest.2.2 then
    terminalDirectProducts k t terminalReadLiteral ((literals, addr), (dims.1, dims.2.1), candidates)
  else
    let level := terminalLiveLevelInput k t (p.1.1.1, p.2)
    let members := terminalProductMembers (t, terminalInstructionAnnotated k p)
    terminalExtractProducts k terminalReadLiteral ((literals, addr, members, candidates),
      terminalLevelFirstKeys level, terminalLevelSecondKeys k level)

private theorem terminalInstructionLevelProducts_polyTime (k t : ℕ) :
    ComputableInPolyTime (terminalInstructionLevelProducts k t) TerminalInstructionInputEncoding
      TerminalProductListsEncoding := by
  let h := id' (encIn := TerminalInstructionInputEncoding)
  let forest := h.fst'.fst'.fst'.fst'
  let dims := forest.snd'.fst'.fst'
  let literals := h.fst'.snd'.fst'.fst'
  let addr := terminalLiveAddresses_polyTime.comp (forest.prod h.snd')
  let candidates := terminalInstructionCandidates_polyTime k
  have direct := (terminalDirectProducts_polyTime k t terminalReadLiteral_polyTime).comp
    ((literals.prod addr).prod ((dims.fst'.prod dims.snd'.fst').prod candidates))
  have level := (terminalLiveLevelInput_polyTime k t).comp (h.fst'.fst'.fst'.prod h.snd')
  have members := terminalProductMembers_polyTime.comp ((const t).prod (terminalInstructionAnnotated_polyTime k))
  have first := terminalLevelFirstKeys_polyTime.comp level
  have second := (terminalLevelSecondKeys_polyTime k).comp level
  have ordinary := (terminalExtractProducts_polyTime k terminalReadLiteral_polyTime).comp
    ((literals.prod (addr.prod (members.prod candidates))).prod (first.prod second))
  exact forest.snd'.snd'.ite' direct ordinary

def terminalInstructionLevel (k t : ℕ) (p : TerminalInstructionInput) : RawLevel :=
  let layout := terminalLayoutMachine k (p.1.1.2, p.2)
  let products := terminalInstructionLevelProducts k t p
  (terminalNativeRowStart layout t, products.1, products.2, terminalLevelRawSelectors layout t)

private theorem terminalInstructionLevel_polyTime (k t : ℕ) :
    ComputableInPolyTime (terminalInstructionLevel k t) TerminalInstructionInputEncoding rawLevelEncoding := by
  let h := id' (encIn := TerminalInstructionInputEncoding)
  have layout := (terminalLayoutMachine_polyTime k).comp (h.fst'.fst'.snd'.prod h.snd')
  have products := terminalInstructionLevelProducts_polyTime k t
  have row := unary_to_binary.comp ((terminalNativeRowStart_polyTime t).comp layout)
  have selectors := (terminalLevelRawSelectors_polyTime t).comp layout
  exact row.prod (products.fst'.prod (products.snd'.prod selectors))

def terminalLiveInstructions (k : ℕ) (p : TerminalInstructionInput) : RawInstructions :=
  (p.1.1.2.2.2.1.1, (List.range k).map fun t => terminalInstructionLevel k t p)

theorem terminalLiveInstructions_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLiveInstructions k) TerminalInstructionInputEncoding rawInstructionsEncoding := by
  let h := id' (encIn := TerminalInstructionInputEncoding)
  refine (unary_to_binary.comp h.fst'.fst'.snd'.snd'.snd'.fst'.fst').prod ?_
  apply mapConst (List.range k)
  intro t _
  exact terminalInstructionLevel_polyTime k t

def terminalLiveInstructionWord (k : ℕ) (p : TerminalInstructionInput) : List Bool :=
  terminalRawInstructionWord (terminalLiveInstructions k p)

theorem terminalLiveInstructionWord_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLiveInstructionWord k) TerminalInstructionInputEncoding Turing.MultiTapeTM.encBits :=
  terminalRawInstructionWord_polyTime.comp (terminalLiveInstructions_polyTime k)

def terminalInstructionAdvice (C : Configuration) (I : Instance) (hk : 0 < C.levels) : TerminalInstructionAdvice :=
  let literals := rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  let seeds := seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)
  let width := (constructionSchedule hk C.alpha_pos).B (C.matrixSide I) (firstRound hk)
  ((terminalLiveLevelAdvice C I hk, terminalLayoutAdvice C I hk),
    (terminalLiteralTable literals, seeds.map BitPointer.raw), width, C.orderBits I)

section Native

variable {C : Configuration} {I : Instance}

abbrev terminalInstructionNativeInput (hk : 0 < C.levels) (data : TerminalWiringData C I) : TerminalInstructionInput :=
  (terminalInstructionAdvice C I hk, List.ofFn (terminalWiringSource data))

private abbrev terminalNativeLiterals (C : Configuration) (I : Instance) :
    RootLiterals C.levels (C.matrixSide I) (C.nativeLength I)
      (rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
        (C.formulaBound I) C.generator.arity) :=
  rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)

private abbrev terminalNativeSeeds (C : Configuration) (I : Instance) :=
  seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)

private theorem terminalInstructionAnnotated_eq (hk : 0 < C.levels) (data : TerminalWiringData C I)
    (hd : (C.descentPlan I (C.rows I data.1) hk).direct = false) :
    let D := C.descentPlan I (C.rows I data.1) hk
    terminalInstructionAnnotated C.levels (terminalInstructionNativeInput hk data) =
      (D.terminalSymbolicForest (terminalNativeLiterals C I)).map TerminalSymbolicNode.rawAnnotated := by
  intro D
  let ell₁ := C.pairing.elementLength .one (C.groupIndex I)
  let ell₂ := C.pairing.elementLength .two (C.groupIndex I)
  let advice := terminalLiveForestAdvice C I hk
  let lit := terminalNativeLiterals C I
  let rootWidth := D.schedule.B (C.matrixSide I) (firstRound hk)
  change terminalAnnotatedForest C.levels ((advice.2.1.1, advice.2.1.2,
      terminalLiveAddresses (advice, List.ofFn (terminalWiringSource data))), rootWidth, terminalLiteralTable lit) = _
  rw [terminalLiveAddresses_eq]
  have hInput : ((advice.2.1.1, advice.2.1.2, terminalAddressTable D.addresses), rootWidth, terminalLiteralTable lit) =
      terminalAnnotatedForestInput D ell₁ ell₂ lit := by
    simp only [advice, terminalLiveForestAdvice, TerminalRoot, Fintype.card_fin]
    rfl
  exact (congrArg (terminalAnnotatedForest C.levels) hInput).trans (terminalAnnotatedForest_eq D ell₁ ell₂ lit rfl hd)

private theorem terminalInstructionCandidates_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) :
    let D := C.descentPlan I (C.rows I data.1) hk
    terminalInstructionCandidates C.levels (terminalInstructionNativeInput hk data) =
      (terminalNativeSeeds C I ++ D.weightPointers).map BitPointer.raw := by
  intro D
  let ell₁ := C.pairing.elementLength .one (C.groupIndex I)
  let ell₂ := C.pairing.elementLength .two (C.groupIndex I)
  rw [List.map_append]
  apply congrArg (List.append ((terminalNativeSeeds C I).map BitPointer.raw))
  change terminalWeightCandidates ((payloadLength ell₁ ell₂, C.orderBits I), (List.range C.levels).map fun t =>
    terminalSelectorHeaders C.levels (terminalLiveLevelInput C.levels t
      (terminalLiveLevelAdvice C I hk, List.ofFn (terminalWiringSource data)))) = _
  simp only [terminalLiveLevelInput_eq]
  exact terminalWeightCandidates_eq D ell₁ ell₂ rfl

private theorem terminalInstructionLevelProducts_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) (t : ℕ) :
    let D := C.descentPlan I (C.rows I data.1) hk
    let literals := terminalNativeLiterals C I
    let candidates := terminalNativeSeeds C I ++ D.weightPointers
    terminalInstructionLevelProducts C.levels t (terminalInstructionNativeInput hk data) =
      ((D.firstProducts literals candidates t).toList.map BitProduct.raw,
        (D.secondProducts literals candidates t).toList.map (Option.map BitProduct.raw)) := by
  intro D lit candidates
  let p := terminalInstructionNativeInput hk data
  let advice := terminalLiveForestAdvice C I hk
  let addr := terminalLiveAddresses (advice, List.ofFn (terminalWiringSource data))
  let level := terminalLiveLevelInput C.levels t (terminalLiveLevelAdvice C I hk, List.ofFn (terminalWiringSource data))
  let seeds := terminalInstructionCandidates C.levels p
  change (if D.direct then terminalDirectProducts C.levels t terminalReadLiteral
      ((terminalLiteralTable lit, addr), (advice.2.1.1.1, advice.2.1.1.2.1), seeds)
    else terminalExtractProducts C.levels terminalReadLiteral
      ((terminalLiteralTable lit, addr, terminalProductMembers (t, terminalInstructionAnnotated C.levels p), seeds),
        terminalLevelFirstKeys level, terminalLevelSecondKeys C.levels level)) = _
  have hAddr : addr = terminalAddressTable D.addresses := terminalLiveAddresses_eq hk data
  have hSeed : seeds = candidates.map BitPointer.raw := terminalInstructionCandidates_eq hk data
  have hlevel : level = terminalLevelInput D.schedule D.addresses D.forestShapes t := terminalLiveLevelInput_eq hk data t
  have hDims : (advice.2.1.1.1, advice.2.1.1.2.1) =
      (rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
        (C.formulaBound I) C.generator.arity, C.matrixSide I) := by
    simp only [advice, terminalLiveForestAdvice, TerminalRoot, Fintype.card_fin]
  rw [hAddr, hSeed, hlevel, hDims]
  split
  · rename_i hd
    exact D.terminalDirectProducts_eq hd t lit candidates
  · rename_i hn
    have hd : D.direct = false := Bool.eq_false_of_not_eq_true hn
    have hf := terminalInstructionAnnotated_eq hk data hd
    change terminalInstructionAnnotated C.levels p =
      (D.terminalSymbolicForest lit).map TerminalSymbolicNode.rawAnnotated at hf
    rw [hf, terminalProductMembers_eq D lit t]
    exact D.terminalExtractProducts_eq hd t lit candidates

private theorem selectionNodes_eq_nil_of_last {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (t : Fin k) (last : ¬t.val + 1 < k) : D.selectionNodes t.val = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro node hn
  have hData := D.selectionNode_data hn
  have hp : D.nodeAt node ∈ D.forestShapes := List.get_mem ..
  let X : Fin roots → Arrays k M m := fun _ _ _ _ => 0
  let W : D.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
  have hd : D.direct = false := by
    cases h : D.direct
    · rfl
    · simp only [DescentPlan.forestShapes, h, ite_true, List.not_mem_nil] at hp
  have hs : forestPublicShape (D.numericalForest W X) = D.forestShapes := by
    simp only [DescentPlan.forestShapes, hd, Bool.false_eq_true, ite_false]
    exact descentForest_shape_eq D.addresses D.rule W D.roundsPos D.rowsPos D.admissible X
  rw [← hs, forestPublicShape] at hp
  obtain ⟨native, hn', he⟩ := List.mem_map.mp hp
  have hBound := descentForest_level_le_round D.addresses D.rule W D.roundsPos D.rowsPos D.admissible X hn'
  change native.publicShape.address.level ≤ native.publicShape.round.val at hBound
  rw [he, hData.1, hData.2.1] at hBound
  have hStep := node.2.isLt
  change t.val ≤ node.2.val at hBound
  omega

private theorem terminalNativeSelectors_eq_all {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (F : def_pairing) (κ ell prefixWidth rootBlocks rootColumns : ℕ)
    (literals : RootLiterals k M m roots) (seeds : List BitPointer) (t : Fin k) :
    let ins := D.instructionList F κ ell prefixWidth literals seeds
    terminalLevelRawSelectors (terminalLayoutOf F κ ell rootBlocks rootColumns ins) t.val =
      (ins.levels t).selectors.map SelectionInstructions.raw := by
  intro ins
  by_cases ht : t.val + 1 < k
  · exact terminalLevelRawSelectors_eq D F κ ell prefixWidth rootBlocks rootColumns literals seeds t ht
  · have hEmpty : (ins.levels t).selectors = [] := by
      rw [D.level_selectors F κ ell prefixWidth literals seeds t]
      rw [(D.selectorInstructions_emit F κ ell t.val _).1, selectionNodes_eq_nil_of_last D t ht]
      rfl
    unfold terminalLevelRawSelectors
    rw [terminalLevelHeader_eq_native, hEmpty]
    rfl

private theorem terminalInstructionLevel_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) (t : Fin C.levels) :
    let plan := publicPlan C I (C.rows I data.1) hk
    terminalInstructionLevel C.levels t.val (terminalInstructionNativeInput hk data) = (plan.instructions.levels t).raw := by
  intro plan
  let D := C.descentPlan I (C.rows I data.1) hk
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  let lit := terminalNativeLiterals C I
  let seeds := terminalNativeSeeds C I
  let ins := D.instructionList F κ ell (C.encryptionPrefixWidth I) lit seeds
  let inp := terminalInstructionNativeInput hk data
  let raw := terminalLayoutMachine C.levels (terminalLayoutAdvice C I hk, List.ofFn (terminalWiringSource data))
  have hL : raw = terminalLayoutOf F κ ell (C.rootBlocks I) (C.rootColumns I) ins :=
    terminalLayoutMachine_eq_native hk data
  have hP := terminalInstructionLevelProducts_eq hk data t.val
  have hRow := terminalNativeRowStart_eq D F κ ell (C.encryptionPrefixWidth I) (C.rootBlocks I) (C.rootColumns I) lit seeds t
  have hSel := terminalNativeSelectors_eq_all D F κ ell (C.encryptionPrefixWidth I) (C.rootBlocks I) (C.rootColumns I) lit seeds t
  change (terminalNativeRowStart raw t.val, (terminalInstructionLevelProducts C.levels t.val inp).1,
    (terminalInstructionLevelProducts C.levels t.val inp).2, terminalLevelRawSelectors raw t.val) = (ins.levels t).raw
  rw [hL, hP, hRow, hSel]
  rfl

theorem terminalLiveInstructions_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) :
    terminalLiveInstructions C.levels (terminalInstructionNativeInput hk data) =
      (publicPlan C I (C.rows I data.1) hk).instructions.raw := by
  unfold terminalLiveInstructions InstructionList.raw
  rw [range_eq_finRange, ← List.ofFn_eq_map]
  simp only [List.map_ofFn]
  apply congrArg (Prod.mk (C.encryptionPrefixWidth I))
  apply congrArg (List.ofFn (n := C.levels))
  funext t
  exact terminalInstructionLevel_eq hk data t

theorem terminalLiveInstructionWord_eq (hk : 0 < C.levels) (data : TerminalWiringData C I) :
    terminalLiveInstructionWord C.levels (terminalInstructionNativeInput hk data) =
      (publicPlan C I (C.rows I data.1) hk).instructions.word := by
  rw [terminalLiveInstructionWord, terminalLiveInstructions_eq, terminalRawInstructionWord_eq]

end Native

end Obfuscation.FE1

end
