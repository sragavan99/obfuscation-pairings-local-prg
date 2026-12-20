module

public import Obfuscation.Lib.CompilerProof.UniformPrimitives
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

/-- The first width is consumed by this level, and the rest is the lower-level tape. -/
theorem list_split_bits {n m : ℕ} (word : def_bits (n + m)) :
    ((List.ofFn word).take n, (List.ofFn word).drop n) =
      (List.ofFn (bitsLeft word), List.ofFn (bitsRight word)) := by
  have hAppend : List.ofFn word = List.ofFn (bitsLeft word) ++ List.ofFn (bitsRight word) := by
    rw [← List.ofFn_fin_append]
    congr 1
    exact Fin.append_castAdd_natAdd.symm
  rw [hAppend]
  simp

/-- The seed and wiring offsets are the same for either of the two program slots. -/
def slotOffset (k coins : ℕ) (b : Bool) : ℕ :=
  if b then k + coins else 0

def slotSeedWord (k coins : ℕ) (b : Bool) (levelTape : List Bool) : List Bool :=
  fieldBits k (slotOffset k coins b) levelTape

def slotWiringWord (k : ℕ) (gen : GeneratorWords) (b : Bool) (levelTape : List Bool) : List Bool :=
  sampleWiringWord gen (fieldBits gen.2.1 (slotOffset k gen.2.1 b + k) levelTape)

def selectedSlotBit (k coins : ℕ) (levelTape : List Bool) : Bool :=
  levelTape.getD (2 * (k + coins)) false

def rootOffset (k coins : ℕ) : ℕ :=
  2 * (k + coins) + 1

def levelJointWord (k coins i joint : ℕ) (levelTape : List Bool) : List Bool :=
  fieldBits joint (rootOffset k coins + k + (i + 1) * coins) levelTape

/-- The explicit regular tape fields. The stored hole and siblings are zero. -/
def regularLevelWords (k i : ℕ) (gen : GeneratorWords) (levelTape : List Bool) : TapeWords :=
  let c := gen.2.1
  let start := rootOffset k c
  (List.replicate i false, fieldBits k start levelTape, List.replicate i (List.replicate k false),
    (List.range (i + 1)).map fun j =>
      sampleWiringWord gen (fieldBits c (start + k + j * c) levelTape))

@[simp]
theorem slotSeedWord_eq {k c i joint : ℕ} (word : def_bits (LevelCoins.width k c i joint)) (b : Bool) :
    slotSeedWord k c b (List.ofFn word) = List.ofFn ((LevelCoins.parse word).slotSecret b) := by
  rw [slotSeedWord, fieldBits_eq]
  rfl

@[simp]
theorem slotWiringWord_eq {k i joint : ℕ} (G : def_gen k)
    (word : def_bits (LevelCoins.width k G.sampleWiring.coins i joint)) (b : Bool) :
    slotWiringWord k (defGenWords G) b (List.ofFn word) =
      List.ofFn (G.sampleWiring.run Fin.elim0 ((LevelCoins.parse word).slotWiring b)) := by
  change sampleWiringWord (defGenWords G)
    (fieldBits _ _ (List.ofFn word)) = _
  rw [fieldBits_eq]
  exact sampleWiringWord_eq G ((LevelCoins.parse word).slotWiring b)

@[simp]
theorem selectedSlotBit_eq {k c i joint : ℕ} (word : def_bits (LevelCoins.width k c i joint)) :
    selectedSlotBit k c (List.ofFn word) = (LevelCoins.parse word).selectedSlot := by
  simp only [selectedSlotBit, LevelCoins.parse, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    field, Fin.val_zero, Nat.add_zero]
  split <;> rfl

@[simp]
theorem levelJointWord_eq {k c i joint : ℕ} (word : def_bits (LevelCoins.width k c i joint)) :
    levelJointWord k c i joint (List.ofFn word) = List.ofFn (LevelCoins.parse word).jointTape := by
  rw [levelJointWord, fieldBits_eq]
  rfl

@[simp]
theorem regularLevelWords_eq {k i joint : ℕ} (G : def_gen k)
    (word : def_bits (LevelCoins.width k G.sampleWiring.coins i joint)) :
    regularLevelWords k i (defGenWords G) (List.ofFn word) =
      (TapeKey.regular (LevelCoins.parse word).root
        (fun j => G.sampleWiring.run Fin.elim0 ((LevelCoins.parse word).treeWirings j))).words := by
  simp only [regularLevelWords, defGenWords, TapeKey.words, TapeKey.regular, fieldBits_eq,
    List.ofFn_const, List.map_range_eq_ofFn]
  congr 3
  apply congrArg List.ofFn
  funext j
  exact sampleWiringWord_eq G ((LevelCoins.parse word).treeWirings j)

@[fun_prop]
theorem computable_slotOffset {α : Type} {input : α ↪ List Bool} {k coins : α → ℕ} {b : α → Bool}
    (hk : ComputableInPolyTime k input encUnary) (hc : ComputableInPolyTime coins input encUnary)
    (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun p => slotOffset (k p) (coins p) (b p)) input encUnary :=
  hb.ite (ComputableInPolyTime.unary_add' hk hc) (ComputableInPolyTime.const 0)

@[fun_prop]
theorem computable_slotSeedWord {α : Type} {input : α ↪ List Bool} {k coins : α → ℕ}
    {b : α → Bool} {tape : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hc : ComputableInPolyTime coins input encUnary)
    (hb : ComputableInPolyTime b input encBool) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun p => slotSeedWord (k p) (coins p) (b p) (tape p)) input encBits :=
  computable_fieldBits hk (computable_slotOffset hk hc hb) ht

@[fun_prop]
theorem computable_slotWiringWord {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    {gen : α → GeneratorWords} {b : α → Bool} {tape : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hg : ComputableInPolyTime gen input generatorWordsEncoding)
    (hb : ComputableInPolyTime b input encBool) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun p => slotWiringWord (k p) (gen p) (b p) (tape p)) input encBits :=
  computable_sampleWiringWord hg (computable_fieldBits hg.snd'.fst'
    (ComputableInPolyTime.unary_add' (computable_slotOffset hk hg.snd'.fst' hb) hk) ht)

@[fun_prop]
theorem computable_selectedSlotBit {α : Type} {input : α ↪ List Bool} {k coins : α → ℕ}
    {tape : α → List Bool} (hk : ComputableInPolyTime k input encUnary)
    (hc : ComputableInPolyTime coins input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun p => selectedSlotBit (k p) (coins p) (tape p)) input encBool := by
  open ComputableInPolyTime in
  exact bitsGetDWithInput ht (unary_mul' (const 2) (unary_add' hk hc)) false

@[fun_prop]
theorem computable_rootOffset {α : Type} {input : α ↪ List Bool} {k coins : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hc : ComputableInPolyTime coins input encUnary) :
    ComputableInPolyTime (fun p => rootOffset (k p) (coins p)) input encUnary := by
  polytime [rootOffset]

@[fun_prop]
theorem computable_levelJointWord {α : Type} {input : α ↪ List Bool} {k coins i joint : α → ℕ}
    {tape : α → List Bool} (hk : ComputableInPolyTime k input encUnary)
    (hc : ComputableInPolyTime coins input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime joint input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun p => levelJointWord (k p) (coins p) (i p) (joint p) (tape p)) input encBits := by
  polytime [levelJointWord]

@[fun_prop]
theorem computable_regularLevelWords {α : Type} {input : α ↪ List Bool} {k i : α → ℕ}
    {gen : α → GeneratorWords} {tape : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hg : ComputableInPolyTime gen input generatorWordsEncoding)
    (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun p => regularLevelWords (k p) (i p) (gen p) (tape p))
      input tapeWordsEncoding := by
  open ComputableInPolyTime in
  have hCoins := hg.snd'.fst'
  have hStart := computable_rootOffset hk hCoins
  have hRoot := computable_fieldBits hk hStart ht
  have hHole := (bitsReplicate false).comp hi
  have hSibling := (bitsReplicate false).comp hk
  have hSiblings := replicate hi hSibling
  have hIndex := snd input encUnary
  have hState := fst input encUnary
  have hOff := unary_add' ((unary_add' hStart hk).comp hState) (unary_mul' hIndex (hCoins.comp hState))
  have hW := computable_sampleWiringWord (hg.comp hState)
    (computable_fieldBits (hCoins.comp hState) hOff (ht.comp hState))
  exact hHole.prod (hRoot.prod (hSiblings.prod (mapWithInput (range.comp (unary_add' hi (const 1))) hW)))

/-- Joint is evaluated on the circuit's padded description and the explicit issuance tape. -/
def jointWords (fe : FEWords) (wrapperWord jointTape : List Bool) : List Bool × List Bool :=
  let result := evalCircuitOutputs fe.2.2.2.2.2.1 (wrapperWord ++ jointTape)
  (result.take fe.1, result.drop fe.1)

@[simp]
theorem jointWords_eq {mu N T o : ℕ} (E : def_fe_1key mu N T o) (f : BoundedCircuit T N o)
    (coins : def_bits E.joint.coins) :
    jointWords (defFEWords E) (List.ofFn (def_code f)) (List.ofFn coins) =
      (List.ofFn (FEJoint E f coins).1, List.ofFn (FEJoint E f coins).2) := by
  rw [jointWords, defFEWords]
  dsimp only
  rw [← List.ofFn_fin_append, evalCircuitOutputs_code]
  exact list_split_bits _

@[fun_prop]
theorem computable_jointWords {α : Type} {input : α ↪ List Bool}
    {fe : α → FEWords} {wrapperWord jointTape : α → List Bool}
    (hFE : ComputableInPolyTime fe input feWordsEncoding)
    (hw : ComputableInPolyTime wrapperWord input encBits)
    (hTape : ComputableInPolyTime jointTape input encBits) :
    ComputableInPolyTime (fun p => jointWords (fe p) (wrapperWord p) (jointTape p))
      input (encProd encBits encBits) := by
  have hResult := computableInPolyTime_evalCircuitOutputs hFE.snd'.snd'.snd'.snd'.snd'.fst'
    (hw.bitsAppend hTape)
  exact (ComputableInPolyTime.bitsTakeWithInput hResult hFE.fst').prod
    (ComputableInPolyTime.bitsDropWithInput hResult hFE.fst')

/-- Decode the encryption circuit produced by Comp on an issued key. -/
def issuedEncryptionCode (fe : FEWords) (pk : List Bool) : RawCode :=
  decodePadded (evalCircuitOutputs fe.2.2.2.2.2.2.2 pk)

@[simp]
theorem issuedEncryptionCode_eq {mu N T o : ℕ} (E : def_fe_1key mu N T o) (B : ℕ)
    (hEff : FEEfficient E B) (f : BoundedCircuit T N o) (j : def_bits E.joint.coins) :
    issuedEncryptionCode (defFEWords E) (List.ofFn (FEJoint E f j).1) =
      (E.compileEnc (FEJoint E f j).1).code := by
  obtain ⟨hSize, hEq⟩ := hEff.2.2.2.2.2 f j
  rw [issuedEncryptionCode, defFEWords]
  dsimp only
  rw [evalCircuitOutputs_code, show E.comp.eval Boolean.interpretation (FEJoint E f j).1 =
    def_code ⟨E.compileEnc (FEJoint E f j).1, hSize⟩ from hEq, decodePadded_code]

@[fun_prop]
theorem computable_issuedEncryptionCode {α : Type} {input : α ↪ List Bool}
    {fe : α → FEWords} {pk : α → List Bool}
    (hFE : ComputableInPolyTime fe input feWordsEncoding)
    (hPk : ComputableInPolyTime pk input encBits) :
    ComputableInPolyTime (fun p => issuedEncryptionCode (fe p) (pk p)) input Boolean.encCode :=
  computable_decodePadded.comp (computableInPolyTime_evalCircuitOutputs
    hFE.snd'.snd'.snd'.snd'.snd'.snd'.snd' hPk)

/-- Assemble one child's code and expose the same issued functional key that the
named constructor stores in its padded chain field. -/
def issueChildWords (k P T R i out : ℕ) (gen : GeneratorWords) (fe : FEWords)
    (universal : RawCode) (program levelTape : List Bool) : RawCode × List Bool :=
  let slot (b : Bool) := programSlotWords k P gen.2.2.2
    (slotWiringWord k gen b levelTape) (slotSeedWord k gen.2.1 b levelTape) program
  let wrapper := wrapperCode k P i gen.2.2.2 universal (slot false) (slot true)
  let (pk, key) := jointWords fe (encodePadded T (i + (k + 1)) out wrapper)
    (levelJointWord k gen.2.1 i fe.2.2.2.1 levelTape)
  let enc := issuedEncryptionCode fe pk
  let b := selectedSlotBit k gen.2.1 levelTape
  let msgSuffix := slotSeedWord k gen.2.1 b levelTape ++ [b]
  let tape := tapeCode k gen.1 i R gen.2.2.2 false (regularLevelWords k i gen levelTape)
  (childCode (i - 1) (pencCode i R fe.2.2.2.2.1 fe.2.2.1 msgSuffix enc tape), key)

@[fun_prop]
theorem computable_issueChildWords {α : Type} {input : α ↪ List Bool} {k P T R i out : α → ℕ}
    {gen : α → GeneratorWords} {fe : α → FEWords} {universal : α → RawCode}
    {program levelTape : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hP : ComputableInPolyTime P input encUnary)
    (hT : ComputableInPolyTime T input encUnary) (hR : ComputableInPolyTime R input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (ho : ComputableInPolyTime out input encUnary)
    (hGen : ComputableInPolyTime gen input generatorWordsEncoding)
    (hFE : ComputableInPolyTime fe input feWordsEncoding)
    (hU : ComputableInPolyTime universal input Boolean.encCode)
    (hProg : ComputableInPolyTime program input encBits)
    (hTape : ComputableInPolyTime levelTape input encBits) :
    ComputableInPolyTime (fun p => issueChildWords (k p) (P p) (T p) (R p) (i p) (out p)
      (gen p) (fe p) (universal p) (program p) (levelTape p))
      input (encProd Boolean.encCode encBits) := by
  open ComputableInPolyTime in
  have hGstep := hGen.snd'.snd'.snd'
  have hGcoins := hGen.snd'.fst'
  have hSlot (b : Bool) := computable_programSlotWords hk hP hGstep
    (computable_slotWiringWord hk hGen (const b) hTape)
    (computable_slotSeedWord hk hGcoins (const b) hTape) hProg
  have hWrap := computable_wrapperCode hk hP hi hGstep hU (hSlot false) (hSlot true)
  have hMsg := unary_add' hi (unary_add' hk (const 1))
  have hWrapperWord := computable_encodePadded hT hMsg ho hWrap
  have hJoint := computable_jointWords hFE hWrapperWord
    (computable_levelJointWord hk hGcoins hi hFE.snd'.snd'.snd'.fst' hTape)
  have hEnc := computable_issuedEncryptionCode hFE hJoint.fst'
  have hb := computable_selectedSlotBit hk hGcoins hTape
  have hSuffix := (computable_slotSeedWord hk hGcoins hb hTape).bitsAppend (bitsCons hb (const []))
  have hTapeCode := computable_tapeCode hk hGen.fst' hi hR hGstep (const false)
    (computable_regularLevelWords hk hi hGen hTape)
  have hPenc := computable_pencCode hi hR hFE.snd'.snd'.snd'.snd'.fst' hFE.snd'.snd'.fst'
    hSuffix hEnc hTapeCode
  exact (computable_childCode (unary_sub' hi (const 1)) hPenc).prod hJoint.snd'

/-- On actual issuance data, the raw-code step is exactly the guarded constructor's child. -/
theorem issueChildWords_eq {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i B : ℕ)
    (program : def_bits d.P)
    (word : def_bits (LevelCoins.width d.d I.generator.sampleWiring.coins (i + 1)
      (I.feAt (i + 1)).joint.coins))
    (hWrap : ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (wrapper I.generator (I.universal (i + 1)).evaluator slots) ≤ d.T)
    (hEff : FEEfficient (I.feAt (i + 1)) B) (hPk : (I.feAt (i + 1)).pkLen ≤ d.R) :
    let E := I.feAt (i + 1)
    let coins := LevelCoins.parse word
    let slots := coins.programSlots I.generator (fun _ => program)
    let f : BoundedCircuit d.T (d.messageWidth (i + 1)) (d.levelOutput n o (i + 1)) :=
      ⟨wrapper I.generator (I.universal (i + 1)).evaluator slots, hWrap slots⟩
    let issued := FEJoint E f coins.jointTape
    let tape := TapeKey.regular coins.root
      (fun j => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings j))
    let key : EncryptionKey d I.generator.wiringWidth (i + 1) :=
      ⟨resize issued.1, tape, coins.slotSecret coins.selectedSlot, coins.selectedSlot⟩
    issueChildWords d.d d.P d.T d.R (i + 1) (d.levelOutput n o (i + 1))
      (defGenWords I.generator) (defFEWords E) (I.universal (i + 1)).evaluator.code
      (List.ofFn program) (List.ofFn word) =
      ((childCircuit I i key).code, List.ofFn issued.2) := by
  dsimp only
  let E := I.feAt (i + 1)
  let coins := LevelCoins.parse word
  let slots := coins.programSlots I.generator (fun _ => program)
  let f : BoundedCircuit d.T (d.messageWidth (i + 1)) (d.levelOutput n o (i + 1)) :=
    ⟨wrapper I.generator (I.universal (i + 1)).evaluator slots, hWrap slots⟩
  have hSlot (b : Bool) :
      programSlotWords d.d d.P I.generator.step.code (slotWiringWord d.d (defGenWords I.generator) b
        (List.ofFn word)) (slotSeedWord d.d I.generator.sampleWiring.coins b (List.ofFn word))
        (List.ofFn program) = (List.ofFn (slots b).wiring, List.ofFn (slots b).ciphertext) := by
    rw [slotWiringWord_eq, slotSeedWord_eq]
    exact programSlotWords_eq _ _ _ _
  have hWord : encodePadded d.T (i + 1 + (d.d + 1)) (d.levelOutput n o (i + 1))
      (wrapper I.generator (I.universal (i + 1)).evaluator slots).code = List.ofFn (def_code f) :=
    encodePadded_code f
  unfold issueChildWords
  dsimp only [defGenWords]
  dsimp only [defGenWords] at hSlot
  erw [hSlot false, hSlot true, ← wrapper_code, hWord]
  have hJoint : levelJointWord d.d I.generator.sampleWiring.coins (i + 1)
      (defFEWords E).2.2.2.1 (List.ofFn word) = List.ofFn coins.jointTape :=
    levelJointWord_eq word
  have hTape := regularLevelWords_eq I.generator word
  dsimp only [defGenWords] at hTape
  erw [hJoint, jointWords_eq E f coins.jointTape, issuedEncryptionCode_eq E B hEff f coins.jointTape,
    selectedSlotBit_eq word, slotSeedWord_eq word, hTape]
  have hCode := TapeKey.circuit_code I.generator (TapeKey.regular coins.root
    (fun j => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings j))) d.R
  erw [← hCode]
  rw [childCircuit_code, compilePEnc_code]
  simp only [Nat.add_sub_cancel, List.ofFn_fin_append, List.ofFn_const, List.replicate_succ,
    List.replicate_zero]
  rw [resize_resize_of_le hPk]
  rfl

end Obfuscation.Compiler
