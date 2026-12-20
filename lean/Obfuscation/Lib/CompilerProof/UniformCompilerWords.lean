module

public import Obfuscation.Lib.CompilerProof.UniformIssuance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Turing.MultiTapeTM

abbrev UnivProgramPrinter := UnivParameters × List Bool → List Bool

/-- The shape and padded source passed to the program printer, and the independent coin tape. -/
abbrev CompilerRequest := PublicShape × List Bool × List Bool

abbrev compilerRequestEncoding : CompilerRequest ↪ List Bool :=
  encProd publicShapeEncoding (encProd encBits encBits)

abbrev IssuedWord := ℕ × List Bool

abbrev issuedWordEncoding : IssuedWord ↪ List Bool := encProd encUnary encBits

/-- The current circuit word, unconsumed coins, and issued functional keys in evaluation order. -/
abbrev DescentState := List Bool × List Bool × List IssuedWord

abbrev descentStateEncoding : DescentState ↪ List Bool :=
  encProd encBits (encProd encBits (encList issuedWordEncoding))

def generatorWordsAt (a : CompilerScale) (printG : ℕ → List Bool) (p : PublicShape) : GeneratorWords :=
  let d := dimensionsFor a p
  readGeneratorWords (d.w ^ a.gateExponent) (printG d.d)

theorem computable_generatorWordsAt (a : CompilerScale) {printG : ℕ → List Bool}
    (hG : ComputableInPolyTime printG encUnary encBits) :
    ComputableInPolyTime (generatorWordsAt a printG) publicShapeEncoding generatorWordsEncoding :=
  computable_readGeneratorWords
    ((ComputableInPolyTime.unary_pow a.gateExponent).comp (computable_width a))
    (hG.comp (computable_seed a))

def feWordsAt (a : CompilerScale) (printFE : FEParameters → List Bool) (p : PublicShape × ℕ) :
    FEWords :=
  let d := dimensionsFor a p.1
  readFEWords d.R d.secretKeyCap (printFE (levelParameters a p))

theorem computable_feWordsAt (a : CompilerScale) {printFE : FEParameters → List Bool}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits) :
    ComputableInPolyTime (feWordsAt a printFE) (encProd publicShapeEncoding encUnary) feWordsEncoding := by
  have hp := ComputableInPolyTime.fst publicShapeEncoding encUnary
  exact computable_readFEWords ((computable_tapeWidth a).comp hp) ((computable_rawKeyCap a).comp hp)
    (hFE.comp (computable_levelParameters a))

def maxLevelOutput (a : CompilerScale) (p : PublicShape) : ℕ :=
  p.2.2.2 + 2 * (dimensionsFor a p).R

theorem computable_maxLevelOutput (a : CompilerScale) :
    ComputableInPolyTime (maxLevelOutput a) publicShapeEncoding encUnary := by
  open ComputableInPolyTime in
  have ho := (snd encUnary (encProd encUnary (encProd encUnary encUnary))).snd'.snd'
  exact unary_add' ho (unary_mul' (const 2) (computable_tapeWidth a))

def sourceWordLimit (a : CompilerScale) (p : PublicShape) : ℕ :=
  rawCodeLimit (dimensionsFor a p).S p.2.2.1 (maxLevelOutput a p)

theorem computable_sourceWordLimit (a : CompilerScale) :
    ComputableInPolyTime (sourceWordLimit a) publicShapeEncoding encUnary := by
  have hn := (ComputableInPolyTime.snd encUnary (encProd encUnary (encProd encUnary encUnary))).snd'.fst'
  exact computable_rawCodeLimit (computable_sourceCap a) hn (computable_maxLevelOutput a)

def evaluatorWordLimit (a : CompilerScale) (p : PublicShape) : ℕ :=
  rawCodeLimit (dimensionsFor a p).outputSize p.2.2.1 (maxLevelOutput a p)

theorem computable_evaluatorWordLimit (a : CompilerScale) :
    ComputableInPolyTime (evaluatorWordLimit a) publicShapeEncoding encUnary := by
  have hn := (ComputableInPolyTime.snd encUnary (encProd encUnary (encProd encUnary encUnary))).snd'.fst'
  exact computable_rawCodeLimit (computable_outputCap a) hn (computable_maxLevelOutput a)

/-- The compiler issues the last level's keys first and stops before the one-bit table. -/
def descendingLevels (i : ℕ) : List ℕ :=
  (List.range (i - 1)).map fun j => i - j

@[simp]
theorem descendingLevels_succ_succ (j : ℕ) :
    descendingLevels (j + 2) = (j + 2) :: descendingLevels (j + 1) := by
  unfold descendingLevels
  rw [show j + 2 - 1 = j + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.sub_zero, List.map_map, Function.comp_def]
  rw [show j + 1 - 1 = j by omega]
  congr 2
  funext k
  omega

private theorem computable_descendingLevels :
    ComputableInPolyTime descendingLevels encUnary (encList encUnary) := by
  open ComputableInPolyTime in
  exact mapWithInput (range.comp (unary_sub' id' (const 1)))
    (unary_sub' (fst encUnary encUnary) (snd encUnary encUnary))

def descentStep (a : CompilerScale) (printFE : FEParameters → List Bool)
    (printU : UnivParameters → List Bool) (printProgram : UnivProgramPrinter)
    (ctx : PublicShape × GeneratorWords) (state : DescentState) (i : ℕ) : DescentState :=
  let p := ctx.1
  let d := dimensionsFor a p
  let gen := ctx.2
  let fe := feWordsAt a printFE (p, i)
  let out := d.levelOutput p.2.2.1 p.2.2.2 i
  let params := (d.S, i, out)
  let word := encodePadded d.S i out (projectCodeDecoder.decode state.1)
  let coins := LevelCoins.width d.d gen.2.1 i fe.2.2.2.1
  let child := issueChildWords d.d d.P d.T d.R i out gen fe
    (projectCodeDecoder.decode (printU params)) (printProgram (params, word)) (state.2.1.take coins)
  (Circuit.encCode circuitGateEncoding (clipCode (sourceWordLimit a p) child.1),
    state.2.1.drop coins, ((i, child.2.take d.secretKeyCap) :: state.2.2).take p.2.2.1)

private theorem computable_descentStep (a : CompilerScale) {printFE : FEParameters → List Bool}
    {printU : UnivParameters → List Bool} {printProgram : UnivProgramPrinter}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits)
    (hU : ComputableInPolyTime printU univParameterEncoding encBits)
    (hProg : ComputableInPolyTime printProgram (encProd univParameterEncoding encBits) encBits) :
    ComputableInPolyTime
      (fun p : ((PublicShape × GeneratorWords) × DescentState) × ℕ =>
        descentStep a printFE printU printProgram p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd publicShapeEncoding generatorWordsEncoding) descentStateEncoding) encUnary)
      descentStateEncoding := by
  open ComputableInPolyTime in
  let ctx := encProd publicShapeEncoding generatorWordsEncoding
  have hInput := fst (encProd ctx descentStateEncoding) encUnary
  have hp := hInput.fst'.fst'
  have hgen := hInput.fst'.snd'
  have hPrev := hInput.snd'.fst'
  have hTape := hInput.snd'.snd'.fst'
  have hKeys := hInput.snd'.snd'.snd'
  have hi := snd (encProd ctx descentStateEncoding) encUnary
  have hFeWords := (computable_feWordsAt a hFE).comp (hp.prod hi)
  have hk := (computable_seed a).comp hp
  have hP := (computable_programWidth a).comp hp
  have hT := (computable_functionCap a).comp hp
  have hR := (computable_tapeWidth a).comp hp
  have hS := (computable_sourceCap a).comp hp
  have hN := hp.snd'.snd'.fst'
  have hOut := ((computable_levelParameters a).comp (hp.prod hi)).snd'.snd'.snd'
  have hParams := hS.prod (hi.prod hOut)
  have hWord := computable_encodePadded hS hi hOut (computable_projectCodeDecoder.comp hPrev)
  have hProgram := hProg.comp (hParams.prod hWord)
  have hUCode := computable_projectCodeDecoder.comp (hU.comp hParams)
  have hSampler := hgen.snd'.fst'
  have hJoint := hFeWords.snd'.snd'.snd'.fst'
  have hCoins := unary_add'
    (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) (unary_add' hk hSampler))
      (const 1)) hk) (unary_mul' (unary_add' hi (const 1)) hSampler)) hJoint
  have hSlice := bitsTakeWithInput hTape hCoins
  have hChild := computable_issueChildWords hk hP hT hR hi hOut hgen hFeWords hUCode hProgram hSlice
  have hCode := computable_projectCodeWord.comp (computable_clipCode
    ((computable_sourceWordLimit a).comp hp) hChild.fst')
  have hKey := bitsTakeWithInput hChild.snd' ((computable_rawKeyCap a).comp hp)
  have hPushed := (cons issuedWordEncoding).comp ((hi.prod hKey).prod hKeys)
  exact hCode.prod ((bitsDropWithInput hTape hCoins).prod (listTakeWithInput hPushed hN))

def initialDescentState (a : CompilerScale) (p : CompilerRequest) : DescentState :=
  let d := dimensionsFor a p.1
  (Circuit.encCode circuitGateEncoding (clipCode (sourceWordLimit a p.1) (decodePadded p.2.1)),
    p.2.2.take d.outputSize, [])

private theorem computable_initialDescentState (a : CompilerScale) :
    ComputableInPolyTime (initialDescentState a) compilerRequestEncoding descentStateEncoding := by
  open ComputableInPolyTime in
  have hp := fst publicShapeEncoding (encProd encBits encBits)
  have hWords := snd publicShapeEncoding (encProd encBits encBits)
  have hCode := computable_projectCodeWord.comp (computable_clipCode
    ((computable_sourceWordLimit a).comp hp) (computable_decodePadded.comp hWords.fst'))
  exact hCode.prod ((bitsTakeWithInput hWords.snd' ((computable_outputCap a).comp hp)).prod (const []))

def descent (a : CompilerScale) (printFE : FEParameters → List Bool)
    (printG : ℕ → List Bool) (printU : UnivParameters → List Bool) (printProgram : UnivProgramPrinter)
    (p : CompilerRequest) : DescentState :=
  (descendingLevels p.1.2.2.1).foldl
    (descentStep a printFE printU printProgram (p.1, generatorWordsAt a printG p.1))
    (initialDescentState a p)

theorem computable_descent (a : CompilerScale) {printFE : FEParameters → List Bool}
    {printG : ℕ → List Bool} {printU : UnivParameters → List Bool} {printProgram : UnivProgramPrinter}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits)
    (hG : ComputableInPolyTime printG encUnary encBits)
    (hU : ComputableInPolyTime printU univParameterEncoding encBits)
    (hProg : ComputableInPolyTime printProgram (encProd univParameterEncoding encBits) encBits) :
    ComputableInPolyTime (descent a printFE printG printU printProgram) compilerRequestEncoding
      descentStateEncoding := by
  open ComputableInPolyTime in
  let hp := fst publicShapeEncoding (encProd encBits encBits)
  have hn := hp.snd'.snd'.fst'
  have hOut := (computable_outputCap a).comp hp
  have hKeyCap := (computable_rawKeyCap a).comp hp
  have hCodeCap := (computable_sourceWordLimit a).comp hp
  let size (p : CompilerRequest) :=
    2 * (sourceWordLimit a p.1 + 1) + 2 * (dimensionsFor a p.1).outputSize + 2 +
      p.1.2.2.1 * (2 * (2 * p.1.2.2.1 + 1 + (dimensionsFor a p.1).secretKeyCap) + 1)
  have hSize : ComputableInPolyTime size compilerRequestEncoding encUnary := by
    exact unary_add' (unary_add' (unary_add' (unary_mul' (const 2) (unary_add' hCodeCap (const 1)))
      (unary_mul' (const 2) hOut)) (const 2))
      (unary_mul' hn (unary_add' (unary_mul' (const 2)
        (unary_add' (unary_add' (unary_mul' (const 2) hn) (const 1)) hKeyCap)) (const 1)))
  let inv (p : CompilerRequest) (state : DescentState) : Prop :=
    state.1.length ≤ sourceWordLimit a p.1 + 1 ∧
    state.2.1.length ≤ (dimensionsFor a p.1).outputSize ∧
    state.2.2.length ≤ p.1.2.2.1 ∧
    ∀ q ∈ state.2.2, q.1 ≤ p.1.2.2.1 ∧ q.2.length ≤ (dimensionsFor a p.1).secretKeyCap
  refine foldlWith_inv (hp.prod ((computable_generatorWordsAt a hG).comp hp))
    (computable_descendingLevels.comp hn) (computable_initialDescentState a)
    (computable_descentStep a hFE hU hProg) inv ?_ ?_ hSize.polyBounded ?_
  · intro p
    refine ⟨clipCode_length _ _, ?_, by simp [initialDescentState], by simp [initialDescentState]⟩
    simp [initialDescentState]
  · intro p state i hi hinv
    refine ⟨clipCode_length _ _, ?_, ?_, ?_⟩
    · simp only [descentStep, List.length_drop]
      exact (Nat.sub_le _ _).trans hinv.2.1
    · simp [descentStep]
    · intro q hq
      have hcons := List.mem_of_mem_take hq
      rcases List.mem_cons.mp hcons with rfl | htail
      · constructor
        · rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
          exact Nat.sub_le _ _
        · simp
      · exact hinv.2.2.2 q htail
  · intro p state h
    have hkeys : (encList issuedWordEncoding state.2.2).length ≤
        p.1.2.2.1 * (2 * (2 * p.1.2.2.1 + 1 + (dimensionsFor a p.1).secretKeyCap) + 1) := by
      apply length_encList_le_mul issuedWordEncoding h.2.2.1
      intro q hq
      obtain ⟨hi, hk⟩ := h.2.2.2 q hq
      rw [length_encProd]
      simp only [encUnary_apply, List.length_replicate, encBits, Function.Embedding.refl_apply]
      omega
    simp only [descentStateEncoding, length_encProd, encBits, Function.Embedding.refl_apply, size]
    obtain ⟨hCode, hTape, _, _⟩ := h
    omega

def ascentStep (a : CompilerScale) (printFE : FEParameters → List Bool)
    (p : PublicShape) (prev : RawCode) (issued : IssuedWord) : RawCode :=
  let d := dimensionsFor a p
  let fe := feWordsAt a printFE (p, issued.1)
  evaluatorStepCode (issued.1 - 1) d.R fe.2.2.1 issued.2 prev fe.2.2.2.2.2.2.1

private theorem computable_ascentStep (a : CompilerScale) {printFE : FEParameters → List Bool}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits) :
    ComputableInPolyTime
      (fun p : (PublicShape × RawCode) × IssuedWord => ascentStep a printFE p.1.1 p.1.2 p.2)
      (encProd (encProd publicShapeEncoding Boolean.encCode) issuedWordEncoding) Boolean.encCode := by
  open ComputableInPolyTime in
  have hp := (fst (encProd publicShapeEncoding Boolean.encCode) issuedWordEncoding).fst'
  have hPrev := (fst (encProd publicShapeEncoding Boolean.encCode) issuedWordEncoding).snd'
  have hi := (snd (encProd publicShapeEncoding Boolean.encCode) issuedWordEncoding).fst'
  have hKey := (snd (encProd publicShapeEncoding Boolean.encCode) issuedWordEncoding).snd'
  have hFe := (computable_feWordsAt a hFE).comp (hp.prod hi)
  exact computable_evaluatorStepCode (unary_sub' hi (const 1)) ((computable_tapeWidth a).comp hp)
    hFe.snd'.snd'.fst' hKey hPrev hFe.snd'.snd'.snd'.snd'.snd'.snd'.fst'

def baseLevel (p : PublicShape) : ℕ := min p.2.2.1 1

def ascent (a : CompilerScale) (printFE : FEParameters → List Bool) (p : PublicShape)
    (state : DescentState) : RawCode :=
  let d := dimensionsFor a p
  let i := baseLevel p
  let cap := evaluatorWordLimit a p
  let base := baseEvaluatorCode i (d.levelOutput p.2.2.1 p.2.2.2 i) (projectCodeDecoder.decode state.1)
  state.2.2.foldl (fun prev key => clipCode cap (ascentStep a printFE p prev key)) (clipCode cap base)

theorem computable_ascent (a : CompilerScale) {printFE : FEParameters → List Bool}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits) :
    ComputableInPolyTime (fun p : PublicShape × DescentState => ascent a printFE p.1 p.2)
      (encProd publicShapeEncoding descentStateEncoding) Boolean.encCode := by
  open ComputableInPolyTime in
  have hp := fst publicShapeEncoding descentStateEncoding
  have hState := snd publicShapeEncoding descentStateEncoding
  have hn := hp.snd'.snd'.fst'
  have hi : ComputableInPolyTime (fun p : PublicShape × DescentState => baseLevel p.1)
      (encProd publicShapeEncoding descentStateEncoding) encUnary :=
    ((unary_le' hn (const 1)).ite_decide hn (const 1)).of_enc_eq
      (fun p => by simp [baseLevel, Nat.min_def])
  have ho := ((computable_levelParameters a).comp (hp.prod hi)).snd'.snd'.snd'
  have hBase := computable_baseEvaluatorCode hi ho (computable_projectCodeDecoder.comp hState.fst')
  exact computable_clipFold hp hState.snd'.snd' ((computable_evaluatorWordLimit a).comp hp)
    hBase (computable_ascentStep a hFE)

def compilerWord (a : CompilerScale) (printFE : FEParameters → List Bool)
    (printG : ℕ → List Bool) (printU : UnivParameters → List Bool) (printProgram : UnivProgramPrinter)
    (p : CompilerRequest) : List Bool :=
  let d := dimensionsFor a p.1
  encodePadded d.outputSize p.1.2.2.1 p.1.2.2.2
    (ascent a printFE p.1 (descent a printFE printG printU printProgram p))

theorem computable_compilerWord (a : CompilerScale) {printFE : FEParameters → List Bool}
    {printG : ℕ → List Bool} {printU : UnivParameters → List Bool} {printProgram : UnivProgramPrinter}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits)
    (hG : ComputableInPolyTime printG encUnary encBits)
    (hU : ComputableInPolyTime printU univParameterEncoding encBits)
    (hProg : ComputableInPolyTime printProgram (encProd univParameterEncoding encBits) encBits) :
    ComputableInPolyTime (compilerWord a printFE printG printU printProgram) compilerRequestEncoding encBits := by
  have hp := ComputableInPolyTime.fst publicShapeEncoding (encProd encBits encBits)
  have hResult := (computable_ascent a hFE).comp
    (hp.prod (computable_descent a hFE hG hU hProg))
  exact computable_encodePadded ((computable_outputCap a).comp hp) hp.snd'.snd'.fst'
    hp.snd'.snd'.snd' hResult

end Obfuscation.Compiler
