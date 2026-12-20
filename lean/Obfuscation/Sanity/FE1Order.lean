module

public import Obfuscation.Statements.lem_order
import Obfuscation.Lib.FE1.OrderComparison

/-!
An omitted second-list position can be the last position of that list.
Both first-source entries must come from the left part of the quadratic
stack, and the written payload must agree with the sharing of that triple.
-/

open Obfuscation Obfuscation.FE1
open scoped Cslib.Probability.PMF NNReal

example {F : def_pairing} {κ u v : ℕ} {d : F.Desc κ}
    (ct : QuadCiphertext F κ d u (v + 1)) :
    quadEncodedOmittedAt (F := F) (κ := κ) (u := u)
      (quadEncodeCiphertext ct) (Fin.last v) =
      selectorEncodeOmitted (quadOmittedAt ct (Fin.last v)) := by
  apply Prod.ext
  · funext b
    simp only [quadEncodedOmittedAt, quadSplitCiphertext, quadEncodeCiphertext,
      selectorEncodeOmitted, quadOmittedAt, Cslib.BitString.block, bitsRight, bitsAppend,
      Fin.append_right, quadEncodeVector, Equiv.symm_apply_apply]
  · funext i b
    simp only [quadEncodedOmittedAt, quadSplitCiphertext, quadEncodeCiphertext,
      selectorEncodeOmitted, quadOmittedAt, Cslib.BitString.block, bitsLeft, bitsRight,
      bitsAppend, Fin.append_left, Fin.append_right, quadEncodeVector, Equiv.symm_apply_apply,
      Function.comp_apply]

private theorem rawEncodedElement {F : def_pairing} {κ : ℕ} {d : F.Desc κ}
    (s : PairingSide) (x : F.Carrier s κ d) :
    Cslib.Encoding.undelimit (List.ofFn (F.encode s κ d x)) =
      s.word F.family (F.publicDesc κ d) x := by
  change Cslib.Encoding.undelimit (List.ofFn (Cslib.BitString.ofList _
    (Cslib.BitString.padWord ((F.format κ).elementCap s) (s.word F.family (F.publicDesc κ d) x)))) = _
  rw [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_padWord ((F.format κ).elementFits s d x))]
  simp [Cslib.BitString.padWord]

example {F : def_pairing} {κ : ℕ} {d : F.Desc κ}
    (E : QuadOmitted F κ d) (m : SelectorMasks F κ d) :
    selectorWrittenUniformPayload (selectorEncodeOmitted E) m = selectorOmittedPayload E m := by
  let U := bracketOmitted m
  have low : selectorMultiplyShares F κ (F.encodeDesc κ d) (selectorEncodeOmitted E)
      (selectorEncodeOmitted U.neg) = selectorEncodeOmitted (E.add U.neg) := by
    apply Prod.ext
    · exact (F.operations κ .two).addCorrect d E.two U.neg.two
    · funext i
      exact (F.operations κ .one).addCorrect d (E.one i) (U.neg.one i)
  change selectorJoinPayload (selectorWriteShare U) (selectorWriteEncodedShare F κ _) =
    selectorJoinPayload (selectorWriteShare U) (selectorWriteShare (E.add U.neg))
  rw [low]
  simp only [selectorWriteEncodedShare, selectorWriteEncodedElement, selectorEncodeOmitted, Function.comp_apply,
    rawEncodedElement, selectorWriteShare, selectorWriteElement]

example {F : def_pairing} {κ : ℕ} {view : QuadOrderPhase → BitLaw 6}
    (h : QuadOrderLinks F κ 5 7 2 view) :
    (∃ (X : Type) (a : ℕ)
      (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) 5 7 2 a))
      (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ 5 7 2)) → BitLaw 6),
      ∀ phase, view phase = quadOrderView aux finish phase) ∧
    WidthComparison F κ 3 (some .one) (view .honest) (view .uniformStack) ∧
    (∀ desc ∈ (F.setup κ).support,
      quadOrderAbortProbability F κ desc ≤ 1 / ((F.order κ desc : ℝ) - 1)) ∧
    dist (view .uniformStack) (view .abortSingular) ≤ groupAverage F κ
      (fun desc => 1 / ((F.order κ desc : ℝ) - 1)) ∧
    WidthComparison F κ 5 none (view .abortSingular) (view .uniformFirstRow) ∧
    WidthComparison F κ 7 (some .two) (view .uniformFirstRow) (view .uniformSecondRow) :=
  ⟨h.auxiliary, h.stack, h.abortProbability, h.abort, h.first, h.second⟩

private def orderNode : SelectionInstructions := ⟨0, 6, 2, 3, #[0, 1, 2, 3, 4, 5], 0, 0, 0, 0⟩

example {F : def_pairing} {κ : ℕ} {view : SelectorOrderPhase → BitLaw 6}
    (h : SelectorOrderLinks F κ orderNode view) :
    let L := SelectorPayloadLength F κ
    (∃ (A : Type)
      (aux : F.Desc κ → PMF (SelectorData F κ 6 (Fin 2) (Fin 3) A))
      (run : SelectorProcessor F κ 6 6 (Fin 2) (Fin 3) A),
      (∀ d ∈ (F.setup κ).support, ∀ data ∈ (aux d).support, ∀ pair, (data.sum pair).val ≤ 6) ∧
      view .repaired = selectorRepairedView aux run ∧
      (∀ count, view (.rows count) = selectorRowsView aux run count) ∧
      view .placed = selectorSimulatedView aux run) ∧
    dist (view .repaired) (view (.rows 0)) ≤ groupAverage F κ
        (fun d => ((((L * 7 * 4 : ℕ) : ℝ≥0) / (F.order κ d : ℝ≥0)) : ℝ)) ∧
    (∀ i : Fin (2 * L * 2 * 4),
      WidthComparison F κ 12 (some .two) (view (.rows i.val)) (view (.rows (i.val + 1)))) ∧
    view (.rows (2 * L * 2 * 4)) = view .placed :=
  ⟨h.auxiliary, h.repair, h.rows, h.placed⟩

example {C : Configuration} {I : Instance} {o width : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (P : PublicPlan C I) (h : PublicPlan.OrderChain f x hasRoot indices P width) :
    let quad := orderQuadViewGiven (n := width) f x hasRoot indices
    let select := orderSelectorViewGiven (n := width) f x hasRoot indices
    let reshare := orderReshareViewGiven (n := width) f x hasRoot indices
    let deepest : Fin C.levels := ⟨C.levels - 1, Nat.sub_lt hasRoot (by decide)⟩
    let exact := orderExactViewGiven (n := width) f x hasRoot indices
    dist (orderBoundedViewGiven (n := width) f x hasRoot indices)
      exact ≤ (P.orderFieldDrawCount : ℝ) / (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) ∧
    exact = quad deepest .honest ∧
    (∀ t, QuadOrderLinks C.pairing (C.groupIndex I) (P.firstWidth t) (P.secondWidth t) (P.columns t)
      (quad t)) ∧
    (∀ t old, InstructionList.previousLevel t = some old →
      let nodes := P.instructions.incoming t
      let omissions := (nodes.map SelectionInstructions.triples).sum
      quad t .uniformSecondRow = select t 0 .repaired ∧
      (∀ i : Fin nodes.length,
        SelectorOrderLinks C.pairing (C.groupIndex I) (nodes.get i) (select t i.val) ∧
        select t i.val .placed = select t (i.val + 1) .repaired) ∧
      select t nodes.length .repaired = reshare t 0 ∧
      (∀ i : Fin omissions, reshare t i.val = reshare t (i.val + 1)) ∧
      reshare t omissions = quad old .honest) ∧
    quad ⟨0, hasRoot⟩ .uniformSecondRow = orderTerminalViewGiven f x hasRoot indices := h

example (h : Obfuscation.Statements.lem_order) (C : Configuration) (I : Instance) (width : ℕ)
    (f : BoundedCircuit I.functionCap I.messageWidth 2) (x : def_bits I.messageWidth)
    (valid : C.Valid) (shapeValid : C.ValidInstance I) (fits : NativeViewFits C I width) :
    let hasRoot := C.levels_pos valid
    selectiveView C I f x width = (orderIndexLaw C I).bind (orderBoundedViewGiven f x hasRoot) ∧
    ∀ indices ∈ (orderIndexLaw C I).support,
      ∃ wirings, C.wiringsFromIndices I indices = some wirings ∧
        PublicPlan.OrderChain f x hasRoot indices (publicPlan C I (C.rows I wirings) hasRoot) width :=
  h C I 2 width f x valid shapeValid fits

example (F : def_pairing) (κ : ℕ) (X Y : BitLaw 6)
    (h : WidthComparison F κ 3 (some .one) X Y) :
    ∃ kernel : def_bits (mddhLength F κ .one 2 3 1) → BitLaw 6,
      X = (mddhLaw F κ .one 2 3 1 true).bind kernel ∧
      Y = (mddhLaw F κ .one 2 3 1 false).bind kernel := h

example (F : def_pairing) (κ : ℕ) (X Y : BitLaw 6)
    (h : WidthComparison F κ 3 (some .one) X Y) :
    ∃ processors : PMF (def_circuit (mddhLength F κ .one 2 3 1) 6),
      X = processMixture processors (fun _ => mddhLaw F κ .one 2 3 1 true) id ∧
      Y = processMixture processors (fun _ => mddhLaw F κ .one 2 3 1 false) id :=
  (widthComparison_iff_processMixture F κ 3 (some .one) X Y).mp h
