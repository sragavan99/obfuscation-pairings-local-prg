module

public import Obfuscation.Lib.CompilerProof.LevelGames
import CslibFrontier.Tactic.PMFSwap

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

/-- The independent permutation, slot secrets and slot wiring samples used in the common wrapper. -/
structure PairedSlots {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) where
  leftSlot : Bool
  secrets : Bool → def_bits d.d
  wirings : Bool → def_bits I.generator.sampleWiring.coins

def PairedSlots.ofLevel {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (coins : LevelDraw I i) : PairedSlots I :=
  ⟨coins.selectedSlot, coins.slotSecret, coins.slotWiring⟩

def PairedSlots.position {d : CompilerDimensions} {n o : ℕ} {I : Input d n o}
    (slots : PairedSlots I) (side : Bool) : Bool :=
  if side then !slots.leftSlot else slots.leftSlot

def PairedSlots.function {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (slots : PairedSlots I) (bound : LevelWrapperBound I i) (p₀ p₁ : def_bits d.P) :
    BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i) :=
  levelFunction I bound fun b =>
    ProgramSlot.make I.generator (I.generator.sampleWiring.run Fin.elim0 (slots.wirings b))
      (slots.secrets b) (slotPrograms slots.leftSlot p₀ p₁ b)

def PairedSlots.key {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (slots : PairedSlots I) (tape : TapeKey d.d I.generator.wiringWidth i)
    (pk : def_bits (I.feAt i).pkLen) (side : Bool) : EncryptionKey d I.generator.wiringWidth i :=
  let b := slots.position side
  ⟨resize pk, tape, slots.secrets b, b⟩

def PairedSlots.message {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (slots : PairedSlots I) (input : def_bits i) (side : Bool) : def_bits (d.messageWidth i) :=
  let b := slots.position side
  bitsAppend input (bitsAppend (slots.secrets b) (fun _ : Fin 1 => b))

theorem PairedSlots.same_image {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (slots : PairedSlots I) (bound : LevelWrapperBound I i)
    (C₀ C₁ : BoundedCircuit d.S i (d.levelOutput n o i)) (y : def_bits i)
    (hc : (I.universal i).correct) (same : ∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) :
    let f := slots.function bound ((I.universal i).program C₀) ((I.universal i).program C₁)
    evalCircuit f.val (slots.message y false) = evalCircuit f.val (slots.message y true) := by
  dsimp only [PairedSlots.function, levelFunction, PairedSlots.message, CompilerDimensions.messageWidth]
  rw [eval_wrapper_programs, eval_wrapper_programs]
  have diff : (!slots.leftSlot) ≠ slots.leftSlot := by cases slots.leftSlot <;> decide
  simp only [PairedSlots.position, Bool.false_eq_true, ite_false, ite_true, slotPrograms,
    ite_eq_right diff]
  rw [hc C₀, hc C₁, same]

def pairedSlotLaw {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) : PMF (PairedSlots I) :=
  (uniformBits (d.d + I.generator.sampleWiring.coins)).bind fun first =>
    (uniformBits (d.d + I.generator.sampleWiring.coins)).bind fun second =>
      (uniformBits 1).map fun pick =>
        { leftSlot := pick 0
          secrets := fun b => bitsLeft (if b then second else first)
          wirings := fun b => bitsRight (if b then second else first) }

def PairedSlots.toLevel {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (slots : PairedSlots I) (tree : def_bits ((i + 1) * I.generator.sampleWiring.coins))
    (root : def_bits d.d) (j : def_bits (I.feAt i).joint.coins) : LevelDraw I i :=
  ⟨slots.secrets, slots.wirings, slots.leftSlot, root, (fun pos => Cslib.BitString.block tree pos), j⟩

theorem levelDrawLaw_paired {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) :
    levelDrawLaw I i =
      (pairedSlotLaw I).bind fun slots =>
        (uniformBits ((i + 1) * I.generator.sampleWiring.coins)).bind fun tree =>
          (uniformBits d.d).bind fun root =>
            (uniformBits (I.feAt i).joint.coins).map (slots.toLevel tree root) := by
  simp only [levelDrawLaw, uniform_parseLevel, pairedSlotLaw, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  pmf_swap

/-- An ordinary cut uses the indicated child with the same issued keys and padded secret. -/
def cutGame {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (bound : LevelWrapperBound I (i + 2)) (p₀ p₁ : def_bits d.P) (cut : ℕ)
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth → Game) : Game :=
  (levelDrawLaw I (i + 2)).bind fun coins =>
    let slots := PairedSlots.ofLevel I coins
    let f := slots.function bound p₀ p₁
    let issued := FEJoint (I.feAt (i + 2)) f coins.jointTape
    let key := fun b => slots.key coins.ordinaryTape issued.1 b
    consume (cutChildCircuit I (i + 1) (key false) (key true) cut)
      (paddedSecret (resize issued.1) issued.2)

/-- A punctured cut has the same child computation away from the hole and an explicit
ciphertext at the hole, here obtained from the ordinary tape. -/
def puncturedCutGame {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (bound : LevelWrapperBound I (i + 2)) (p₀ p₁ : def_bits d.P)
    (hole : def_bits (i + 2)) (side : Bool)
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth → Game) : Game :=
  (levelDrawLaw I (i + 2)).bind fun coins =>
    let slots := PairedSlots.ofLevel I coins
    let f := slots.function bound p₀ p₁
    let issued := FEJoint (I.feAt (i + 2)) f coins.jointTape
    let tape := coins.ordinaryTape
    let key := slots.key (tape.puncture I.generator hole rfl) issued.1
    let ct := penc I (slots.key tape issued.1 side) hole
    consume (puncturedCutChildCircuit I (i + 1) (key false) (key true) hole ct)
      (paddedSecret (resize issued.1) issued.2)

theorem slotPrograms_flip {P : ℕ} (b : Bool) (p₀ p₁ : def_bits P) :
    slotPrograms (!b) p₁ p₀ = slotPrograms b p₀ p₁ := by
  funext slot
  cases slot <;> cases b <;> rfl

theorem slotPrograms_same {P : ℕ} (b : Bool) (p : def_bits P) :
    slotPrograms b p p = fun _ => p := by
  funext slot
  simp [slotPrograms]

theorem cutGame_zero {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (bound : LevelWrapperBound I (i + 2)) (p₀ p₁ : def_bits d.P)
    (lower : PMF (def_bits (I.coinWidth (i + 1))))
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth →
      def_bits (I.coinWidth (i + 1)) → Bool) :
    cutGame bound p₀ p₁ 0 (fun child key => lower.map (consume child key)) =
      lower.bind fun r => exposedLevelGame I bound p₀ p₁
        (fun key secret => consume (childCircuit I (i + 1) key) secret r) := by
  simp only [cutGame, cutChildCircuit_zero, exposedLevelGame, PairedSlots.ofLevel,
    PairedSlots.function, PairedSlots.key, PairedSlots.position, Bool.false_eq_true, ite_false,
    levelKey]
  simp only [PMF.map, Function.comp_def]
  pmf_swap

theorem cutGame_end {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (bound : LevelWrapperBound I (i + 2)) (p₀ p₁ : def_bits d.P)
    (lower : PMF (def_bits (I.coinWidth (i + 1))))
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth →
      def_bits (I.coinWidth (i + 1)) → Bool) :
    cutGame bound p₀ p₁ (2 ^ (i + 2)) (fun child key => lower.map (consume child key)) =
      lower.bind fun r => exposedLevelGame I bound p₁ p₀
        (fun key secret => consume (childCircuit I (i + 1) key) secret r) := by
  unfold exposedLevelGame
  conv_rhs => enter [2, r]; rw [← levelDrawLaw_flip I]
  have endCut (left right : EncryptionKey d I.generator.wiringWidth (i + 2)) :
      cutChildCircuit I (i + 1) left right (2 ^ (i + 2)) = childCircuit I (i + 1) right :=
    cutChildCircuit_end I (i + 1) left right _ le_rfl
  simp only [cutGame, endCut, PMF.map_comp, Function.comp_def, flipLevelSelector,
    PairedSlots.ofLevel, PairedSlots.function, PairedSlots.key, PairedSlots.position, ite_true,
    levelKey, slotPrograms_flip]
  simp only [PMF.map, Function.comp_def]
  pmf_swap

theorem Input.chainGame_eq_endpoint {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n (i + 2))
    (within : i + 2 ≤ n) (C : BoundedCircuit d.S (i + 2) (d.levelOutput n o (i + 2)))
    (bound : LevelWrapperBound I (i + 2)) (hfit : I.levelFits (i + 2)) :
    let p := (I.universal (i + 2)).program C
    I.chainGame cap D suffix C =
      (uniformBits (I.coinWidth (i + 1))).bind fun r =>
        exposedLevelGame I bound p p (fun key secret =>
          I.observeChild cap D suffix within (childCircuit I (i + 1) key) secret r) := by
  rw [I.chainGame_step cap D suffix within C bound hfit]
  simp only [exposedLevelGame, slotPrograms_same, PMF.map, Function.comp_def]
  pmf_swap

/-- The cut ciphertext processor is shared between the two messages of the point comparison. -/
def observePuncturedCut {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (slots : PairedSlots I) (hole : def_bits (i + 2))
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth → Bool) :
    PointObserver (i := i + 2) I.generator (I.feAt (i + 2)) :=
  fun pk key tape ct => consume (puncturedCutChildCircuit I (i + 1)
    (slots.key tape pk false) (slots.key tape pk true) hole (resize ct))
    (paddedSecret (resize pk) key)

theorem puncturedCutGame_factor {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    (bound : LevelWrapperBound I (i + 2)) (p₀ p₁ : def_bits d.P)
    (hole : def_bits (i + 2)) (side : Bool)
    (pkFit : (I.feAt (i + 2)).pkLen ≤ d.R)
    (lower : PMF (def_bits (I.coinWidth (i + 1))))
    (consume : def_circuit (i + 1) (d.R + d.R) → def_bits d.secretWidth →
      def_bits (I.coinWidth (i + 1)) → Bool) :
    puncturedCutGame bound p₀ p₁ hole side (fun child key => lower.map (consume child key)) =
      (pairedSlotLaw I).bind fun slots =>
        lower.bind fun r =>
          pointGame I.generator (I.feAt (i + 2)) (slots.function bound p₀ p₁)
            (slots.message hole side) (observePuncturedCut slots hole (fun child key => consume child key r))
            (realPointTape I.generator hole d.R) := by
  simp only [puncturedCutGame, levelDrawLaw_paired, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext slots
  simp only [pointGame_real_eq]
  simp only [PMF.map, Function.comp_def, PairedSlots.ofLevel, PairedSlots.toLevel,
    LevelCoins.ordinaryTape, observePuncturedCut, penc, PairedSlots.key, EncryptionKey.message,
    PairedSlots.message, resize_resize_of_le pkFit]
  pmf_swap

end Obfuscation.Compiler

end
