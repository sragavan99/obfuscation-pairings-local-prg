module

public import Obfuscation.Lib.CompilerProof.ChainGame
public import Obfuscation.Lib.CompilerProof.LevelCoins
public import Obfuscation.Lib.CompilerProof.PrimitiveHybrids
public import Obfuscation.Lib.CompilerProof.CutCircuits
import CslibFrontier.Tactic.PMFSwap

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

abbrev LevelTape {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) :=
  def_bits (LevelCoins.width d.d I.generator.sampleWiring.coins i (I.feAt i).joint.coins)

abbrev LevelDraw {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) :=
  LevelCoins d.d I.generator.sampleWiring.coins i (I.feAt i).joint.coins

abbrev LevelWrapperBound {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) :=
  ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
    circuitSize (wrapper I.generator (I.universal i).evaluator slots) ≤ d.T

def levelFunction {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (bound : LevelWrapperBound I i) (slots : Bool → ProgramSlot I.generator.wiringWidth d.P) :
    BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i) :=
  ⟨wrapper I.generator (I.universal i).evaluator slots, bound slots⟩

def LevelCoins.ordinaryTape {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (coins : LevelDraw I i) : TapeKey d.d I.generator.wiringWidth i :=
  TapeKey.regular coins.root
    (fun j => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings j))

def levelKey {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) (coins : LevelDraw I i)
    (slot : Bool) (pk : def_bits (I.feAt i).pkLen) : EncryptionKey d I.generator.wiringWidth i :=
  ⟨resize pk, coins.ordinaryTape, coins.slotSecret slot, slot⟩

def levelDrawLaw {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) :
    PMF (LevelDraw I i) :=
  (uniformBits _).map LevelCoins.parse

/-- Each program is assigned to the slot chosen by a fair permutation. -/
def slotPrograms {P : ℕ} (position : Bool) (first second : def_bits P) : Bool → def_bits P :=
  fun slot => if slot = position then first else second

def flipLevelSelector {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (coins : LevelDraw I i) : LevelDraw I i :=
  { coins with selectedSlot := !coins.selectedSlot }

theorem levelDrawLaw_flip {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) :
    (levelDrawLaw I i).map flipLevelSelector = levelDrawLaw I i := by
  let e : def_bits 1 ≃ def_bits 1 :=
    ⟨fun w j => !w j, fun w j => !w j, fun w => by ext j; simp, fun w => by ext j; simp⟩
  have fair : (uniformBits 1).map e = uniformBits 1 :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv _
  unfold levelDrawLaw
  simp only [uniform_parseLevel, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext s0
  congr 1
  funext s1
  conv_rhs => rw [← fair]
  rw [PMF.bind_map]
  rfl

/-- Run the recursive call and the original observer on a supplied child and padded key. -/
def Input.observeChild {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n (i + 2))
    (within : i + 2 ≤ n) (child : def_circuit (i + 1) (d.R + d.R))
    (padded : def_bits d.secretWidth) (r : def_bits (I.coinWidth (i + 1))) : Bool :=
  let lower := child.comapOutputs (Fin.cast (lowerOutput_eq d (o := o) (show i + 1 < n by omega)))
  if fit : circuitSize lower ≤ d.S then
    I.testChain cap D (suffix.push within padded) (I.build (i + 1) ⟨lower, fit⟩ r)
  else false

theorem Input.observeChild_eq {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n (i + 2))
    (within : i + 2 ≤ n) (child : def_circuit (i + 1) (d.R + d.R))
    (padded : def_bits d.secretWidth) (r : def_bits (I.coinWidth (i + 1)))
    (fit : circuitSize child ≤ d.S) :
    let lower := child.comapOutputs (Fin.cast (lowerOutput_eq d (o := o) (show i + 1 < n by omega)))
    let bounded : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)) :=
      ⟨lower, (compiler_circuitSize_comapOutputs_cast _ _).trans_le fit⟩
    I.observeChild cap D suffix within child padded r =
      I.testChain cap D (suffix.push within padded) (I.build (i + 1) bounded r) := by
  dsimp only [Input.observeChild]
  rw [dite_eq_left ((compiler_circuitSize_comapOutputs_cast _ _).trans_le fit)]

/-- Use exactly the frozen child and evaluator after jointly issuing the observed slot. -/
theorem Input.chainGame_step {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n (i + 2))
    (within : i + 2 ≤ n) (C : BoundedCircuit d.S (i + 2) (d.levelOutput n o (i + 2)))
    (bound : LevelWrapperBound I (i + 2)) (hfit : I.levelFits (i + 2)) :
    I.chainGame cap D suffix C =
      (levelDrawLaw I (i + 2)).bind fun coins =>
        let program := (I.universal (i + 2)).program C
        let f := levelFunction I bound (coins.programSlots I.generator (fun _ => program))
        let issued := FEJoint (I.feAt (i + 2)) f coins.jointTape
        let ek := levelKey I coins coins.selectedSlot issued.1
        let padded := paddedSecret ek.publicKey issued.2
        (uniformBits (I.coinWidth (i + 1))).map
          (I.observeChild cap D suffix within (childCircuit I (i + 1) ek) padded) := by
  unfold Input.chainGame levelDrawLaw
  let obs (r : def_bits (LevelCoins.width d.d I.generator.sampleWiring.coins (i + 2)
        (I.feAt (i + 2)).joint.coins + I.coinWidth (i + 1))) :=
    I.testChain cap D suffix (I.build (i + 2) C r)
  change (uniformBits _).map obs = _
  rw [← uniformBits_append_expansion, PMF.map_bind, PMF.bind_map]
  congr 1
  funext upper
  rw [PMF.map_comp]
  congr 1
  funext lower
  dsimp only [Function.comp_def, obs]
  simp only [Input.build, left_append, right_append, dite_eq_left within]
  have issued := issueLevel_eq_some I (fun _ => (I.universal (i + 2)).program C) upper bound hfit
  erw [issued]
  change I.testChain cap D suffix (if hs : circuitSize _ ≤ d.S then
    (I.build (i + 1) ⟨_, hs⟩ lower).bind (fun chain => some (.next within chain _))
    else none) = _
  unfold Input.observeChild
  split
  · rw [dite_eq_left (by assumption)]
    rw [Input.testChain_push, Option.map_eq_bind]
    rfl
  · rw [dite_eq_right (by assumption)]
    rfl

/-- The test for an exposed slot can keep the other slot as an encoded input. -/
def exposeSlot {w P : ℕ} (visible hidden : ProgramSlot w P) (position : Bool) :
    Bool → ProgramSlot w P :=
  fun slot => if slot = position then visible else hidden

theorem programSlots_eq_exposeSlot {d : CompilerDimensions} {n o i : ℕ}
    (I : Input d n o) (coins : LevelDraw I i) (position : Bool) (visible hidden : def_bits d.P) :
    coins.programSlots I.generator (slotPrograms position visible hidden) =
      exposeSlot
        (ProgramSlot.make I.generator (I.generator.sampleWiring.run Fin.elim0 (coins.slotWiring position))
          (coins.slotSecret position) visible)
        (ProgramSlot.make I.generator (I.generator.sampleWiring.run Fin.elim0 (coins.slotWiring (!position)))
          (coins.slotSecret (!position)) hidden) position := by
  funext slot
  by_cases same : slot = position
  · subst slot
    simp [LevelCoins.programSlots, slotPrograms, exposeSlot]
  · have : slot = !position := by cases slot <;> cases position <;> simp_all
    simp only [LevelCoins.programSlots, slotPrograms, exposeSlot]
    rw [ite_eq_right same, ite_eq_right same, this]

/-- Data shared by the two endpoint tests. The other slot has already discarded its seed. -/
structure ExposedLevel {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) where
  slot : Bool
  seed : def_bits d.d
  wiring : def_bits I.generator.wiringWidth
  tape : TapeKey d.d I.generator.wiringWidth i
  issuance : def_bits (I.feAt i).joint.coins

def exposeLevel {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) (coins : LevelDraw I i) :
    ExposedLevel I i :=
  let b := coins.selectedSlot
  ⟨b, coins.slotSecret b, I.generator.sampleWiring.run Fin.elim0 (coins.slotWiring b),
    coins.ordinaryTape, coins.jointTape⟩

def ExposedLevel.observe {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (draw : ExposedLevel I i) (bound : LevelWrapperBound I i) (program : def_bits d.P)
    (consume : EncryptionKey d I.generator.wiringWidth i → def_bits d.secretWidth → Bool)
    (hiddenWord : def_bits (I.generator.wiringWidth + d.P)) : Bool :=
  let exposedSlot := ProgramSlot.make I.generator draw.wiring draw.seed program
  let f := levelFunction I bound (exposeSlot exposedSlot (decodeProgramSlot hiddenWord) draw.slot)
  let issued := FEJoint (I.feAt i) f draw.issuance
  let pk : def_bits d.R := resize issued.1
  consume ⟨pk, draw.tape, draw.seed, draw.slot⟩ (paddedSecret pk issued.2)

def exposedLevelGame {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (bound : LevelWrapperBound I i) (visible hidden : def_bits d.P)
    (consume : EncryptionKey d I.generator.wiringWidth i → def_bits d.secretWidth → Bool) :
    Game :=
  (levelDrawLaw I i).map fun coins =>
    let programs := slotPrograms coins.selectedSlot visible hidden
    let f := levelFunction I bound (coins.programSlots I.generator programs)
    let issued := FEJoint (I.feAt i) f coins.jointTape
    let ek := levelKey I coins coins.selectedSlot issued.1
    consume ek (paddedSecret ek.publicKey issued.2)

private theorem levelDrawLaw_aux_first {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) :
    levelDrawLaw I i =
      (uniformBits 1).bind fun pick =>
      (uniformBits d.d).bind fun root =>
      (uniformBits ((i + 1) * I.generator.sampleWiring.coins)).bind fun tree =>
      (uniformBits (I.feAt i).joint.coins).bind fun joint =>
      (uniformBits (d.d + I.generator.sampleWiring.coins)).bind fun s0 =>
      (uniformBits (d.d + I.generator.sampleWiring.coins)).map fun s1 =>
        { slotSecret := fun b => bitsLeft (if b then s1 else s0)
          slotWiring := fun b => bitsRight (if b then s1 else s0)
          selectedSlot := pick 0
          root := root
          treeWirings := fun j => Cslib.BitString.block tree j
          jointTape := joint } := by
  unfold levelDrawLaw
  rw [uniform_parseLevel]
  simp only [PMF.map, Function.comp_def]
  pmf_swap

private theorem programSlot_decoded_law {k P : ℕ} (G : def_gen k) (p : def_bits P) :
    (programSlotView G p).map decodeProgramSlot =
      (uniformBits (k + G.sampleWiring.coins)).map fun word =>
        ProgramSlot.make G (G.sampleWiring.run Fin.elim0 (bitsRight word)) (bitsLeft word) p := by
  rw [programSlotView_decode, ← uniformBits_append_expansion k G.sampleWiring.coins]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, left_append, right_append]
  pmf_swap

theorem exposedLevelGame_factor {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (bound : LevelWrapperBound I i) (visible hidden : def_bits d.P)
    (consume : EncryptionKey d I.generator.wiringWidth i → def_bits d.secretWidth → Bool) :
    exposedLevelGame I bound visible hidden consume =
      (levelDrawLaw I i).bind fun coins =>
        (programSlotView I.generator hidden).map ((exposeLevel I coins).observe bound visible consume) := by
  let fromSlots (draw : ExposedLevel I i) (hiddenSlot : ProgramSlot I.generator.wiringWidth d.P) :=
    let visibleSlot := ProgramSlot.make I.generator draw.wiring draw.seed visible
    let f := levelFunction I bound (exposeSlot visibleSlot hiddenSlot draw.slot)
    let issued := FEJoint (I.feAt i) f draw.issuance
    let pk : def_bits d.R := resize issued.1
    consume ⟨pk, draw.tape, draw.seed, draw.slot⟩ (paddedSecret pk issued.2)
  have hdecode (draw : ExposedLevel I i) :
      draw.observe bound visible consume = fromSlots draw ∘ decodeProgramSlot := rfl
  have hreal (coins : LevelDraw I i) :
      (let f := levelFunction I bound (coins.programSlots I.generator
          (slotPrograms coins.selectedSlot visible hidden))
        let issued := FEJoint (I.feAt i) f coins.jointTape
        let ek := levelKey I coins coins.selectedSlot issued.1
        consume ek (paddedSecret ek.publicKey issued.2)) =
      fromSlots (exposeLevel I coins) (ProgramSlot.make I.generator
        (I.generator.sampleWiring.run Fin.elim0 (coins.slotWiring (!coins.selectedSlot)))
        (coins.slotSecret (!coins.selectedSlot)) hidden) := by
    rw [programSlots_eq_exposeSlot]
    rfl
  simp only [exposedLevelGame, hreal, hdecode, ← PMF.map_comp, programSlot_decoded_law]
  rw [levelDrawLaw_aux_first I]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1
  funext pick
  congr 1
  funext root
  congr 1
  funext tree
  congr 1
  funext joint
  simp only [exposeLevel, LevelCoins.ordinaryTape, PMF.map, Function.comp_def]
  cases pick 0
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true, PMF.bind_const]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    simp only [PMF.bind_const]
    exact PMF.bind_comm _ _ _

/-- At an endpoint, changing the hidden program uses the expansion comparisons with a
fixed exposed slot and fixed independent continuation coins. -/
theorem exposedLevel_switch {d : CompilerDimensions} {n o i t : ℕ} (I : Input d n o)
    (bound : LevelWrapperBound I i) (visible hidden₀ hidden₁ : def_bits d.P)
    (consume : EncryptionKey d I.generator.wiringWidth i → def_bits d.secretWidth → Bool)
    (eps : ℝ≥0)
    (hexp : def_indist (t + (3 * I.generator.wiringWidth + 19 * d.P)) eps
      (realExpansion I.generator d.P) (uniformExpansion I.generator d.P))
    (tests : ∀ coins : LevelDraw I i,
      ∃ D : def_circuit (I.generator.wiringWidth + d.P) 1, circuitSize D ≤ t ∧
        ∀ w, evalCircuit D w 0 = (exposeLevel I coins).observe bound visible consume w) :
    Game.advantage (exposedLevelGame I bound visible hidden₀ consume)
      (exposedLevelGame I bound visible hidden₁ consume) ≤ 2 * eps := by
  rw [exposedLevelGame_factor, exposedLevelGame_factor]
  apply advantage_bind_le _ _ _
  intro coins
  obtain ⟨D, size, agree⟩ := tests coins
  rw [← funext agree]
  exact programSlot_switch I.generator hidden₀ hidden₁ eps hexp D size

end Obfuscation.Compiler

end
