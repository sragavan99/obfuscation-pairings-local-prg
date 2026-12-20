module

public import Obfuscation.Lib.CompilerProof.LevelGames
public import Obfuscation.Lib.CompilerProof.ChainEncoding
public import Obfuscation.Lib.CompilerProof.DecodeCircuitTable

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits

/-- The data printed by a lower call, with table entries first and issued key fields above them. -/
abbrev Input.chainDataWidth {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) : ℕ → ℕ
  | 0 => d.levelOutput n o 0
  | 1 => d.levelOutput n o 1 + d.levelOutput n o 1
  | i + 2 => I.chainDataWidth (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)

def ChainFields.fromData {d : CompilerDimensions} {n o w : ℕ} {I : Input d n o}
    (fits : ∀ l, 2 ≤ l → l ≤ n → I.levelFits l) :
    (i : ℕ) → i ≤ n → (Fin (I.chainDataWidth i) → Fin w) → ChainFields I w i
  | 0, _, atIndex => .zero (fun j => .inr (atIndex j))
  | 1, _, atIndex => .table (fun j => .inr (atIndex (Fin.castAdd (d.levelOutput n o 1) j)))
      (fun j => .inr (atIndex (Fin.natAdd (d.levelOutput n o 1) j)))
  | i + 2, within, atIndex =>
    .next within
      (fromData fits (i + 1) (by omega)
        (atIndex ∘ Fin.castAdd (d.R + (I.feAt (i + 2)).keyLen)))
      (fits (i + 2) (by omega) within)
      (fun word j => word (atIndex (Fin.natAdd (I.chainDataWidth (i + 1)) (Fin.castAdd _ j))))
      (fun j => .inr (atIndex (Fin.natAdd (I.chainDataWidth (i + 1)) (Fin.natAdd d.R j))))

def Input.chainFromData {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (fits : ∀ l, 2 ≤ l → l ≤ n → I.levelFits l) (within : i ≤ n)
    (word : def_bits (I.chainDataWidth i)) : Chain d n o i :=
  (ChainFields.fromData fits i within id).chain word

private theorem chainFromData_reindex {d : CompilerDimensions} {n o w i : ℕ}
    {I : Input d n o} (fits : ∀ l, 2 ≤ l → l ≤ n → I.levelFits l) (within : i ≤ n)
    (atIndex : Fin (I.chainDataWidth i) → Fin w) (word : def_bits w) :
    (ChainFields.fromData fits i within atIndex).chain word =
      I.chainFromData fits within (word ∘ atIndex) := by
  unfold Input.chainFromData
  suffices gen : ∀ i (within : i ≤ n) {w m : ℕ} (atIndex : Fin (I.chainDataWidth i) → Fin w)
      (g : Fin w → Fin m) (word : def_bits m),
      (ChainFields.fromData fits i within (g ∘ atIndex)).chain word =
        (ChainFields.fromData fits i within atIndex).chain (word ∘ g) from
    gen i within id atIndex word
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    cases i with
    | zero => intros; rfl
    | succ i =>
      intro within w m atIndex g word
      simp only [ChainFields.fromData, ChainFields.chain, BitSource.read, Function.comp_apply]
      rw [← ih (by omega) (atIndex ∘ Fin.castAdd (d.R + (I.feAt (i + 2)).keyLen)) g word]
      rfl

theorem chainFromData_next {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (fits : ∀ l, 2 ≤ l → l ≤ n → I.levelFits l) (within : i + 2 ≤ n)
    (lower : def_bits (I.chainDataWidth (i + 1))) (pk : def_bits d.R)
    (raw : def_bits (I.feAt (i + 2)).keyLen) :
    I.chainFromData fits within (bitsAppend lower (bitsAppend pk raw)) =
      .next within (I.chainFromData fits (by omega : i + 1 ≤ n) lower) (paddedSecret pk raw) := by
  let word := bitsAppend lower (bitsAppend pk raw)
  let lo := Fin.castAdd (n := I.chainDataWidth (i + 1)) (d.R + (I.feAt (i + 2)).keyLen)
  let p := Fin.natAdd (I.chainDataWidth (i + 1)) ∘
    Fin.castAdd (n := d.R) (I.feAt (i + 2)).keyLen
  let k := Fin.natAdd (I.chainDataWidth (i + 1)) ∘ Fin.natAdd (m := (I.feAt (i + 2)).keyLen) d.R
  have hLo : word ∘ lo = lower := funext (Fin.append_left lower _)
  have hPk : word ∘ p = pk := funext fun j => by
    change bitsAppend lower (bitsAppend pk raw)
      (Fin.natAdd (I.chainDataWidth (i + 1)) (Fin.castAdd _ j)) = _
    simp only [bitsAppend, Fin.append_right, Fin.append_left]
  have hKey : word ∘ k = raw := funext fun j => by
    change bitsAppend lower (bitsAppend pk raw)
      (Fin.natAdd (I.chainDataWidth (i + 1)) (Fin.natAdd d.R j)) = _
    simp only [bitsAppend, Fin.append_right]
  change Chain.next within
    ((ChainFields.fromData fits (i + 1) _ lo).chain word)
    (paddedSecret (word ∘ p) (word ∘ k)) = _
  rw [chainFromData_reindex, hLo, hPk, hKey]

/-- The checked work of an ordinary non-base level, before the recursive call. -/
structure BuildLevel {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o) (within : i + 2 ≤ n) : Prop where
  bound : LevelWrapperBound I (i + 2)
  fits : I.levelFits (i + 2)
  childSize : ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
    (j : def_bits (I.feAt (i + 2)).joint.coins) (ek : EncryptionKey d I.generator.wiringWidth (i + 2)),
    resize ek.publicKey = (FEJoint (I.feAt (i + 2)) f j).1 →
    circuitSize (childCircuit I (i + 1) ek) ≤ d.S

structure LevelResult {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) where
  child : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1))
  publicKey : def_bits d.R
  functionalKey : def_bits (I.feAt (i + 2)).keyLen

def BuildLevel.run {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o} {within : i + 2 ≤ n}
    (level : BuildLevel I within) (C : BoundedCircuit d.S (i + 2) (d.levelOutput n o (i + 2)))
    (tape : LevelTape I (i + 2)) : LevelResult I i :=
  let coins := LevelCoins.parse tape
  let f := levelFunction I level.bound (coins.programSlots I.generator
    (fun _ => (I.universal (i + 2)).program C))
  let issued := FEJoint (I.feAt (i + 2)) f coins.jointTape
  let ek := levelKey I coins coins.selectedSlot issued.1
  let child := (childCircuit I (i + 1) ek).comapOutputs
    (Fin.cast (lowerOutput_eq d (o := o) (show i + 1 < n by omega)))
  ⟨⟨child, (compiler_circuitSize_comapOutputs_cast _ _).trans_le
    (level.childSize f coins.jointTape ek (resize_resize_of_le level.fits.1 _))⟩, ek.publicKey, issued.2⟩

set_option maxHeartbeats 750000 in
theorem BuildLevel.build_eq {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    {within : i + 2 ≤ n} (level : BuildLevel I within)
    (C : BoundedCircuit d.S (i + 2) (d.levelOutput n o (i + 2)))
    (tape : LevelTape I (i + 2)) (r : def_bits (I.coinWidth (i + 1))) :
    let result := level.run C tape
    I.build (i + 2) C (bitsAppend tape r) =
      (I.build (i + 1) result.child r).map
        (fun chain => Chain.next within chain (paddedSecret result.publicKey result.functionalKey)) := by
  dsimp only
  simp only [Input.build, dite_eq_left within, left_append, right_append]
  have issued := issueLevel_eq_some I (fun _ => (I.universal (i + 2)).program C)
    tape level.bound level.fits
  erw [issued]
  let result := level.run C tape
  change (if ok : circuitSize result.child.val ≤ d.S then
    (I.build (i + 1) ⟨result.child.val, ok⟩ r).bind (fun c =>
      some (Chain.next within c (paddedSecret result.publicKey result.functionalKey))) else none) = _
  rw [dite_eq_left result.child.property, Option.map_eq_bind]
  rfl

abbrev SourceCodeWidth (d : CompilerDimensions) (n o i : ℕ) :=
  codeLength d.S i (d.levelOutput n o i)

/-- A circuit for one level emits the exact child source code and the two key fields. -/
def BuildLevel.HasProcessor {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o} {within : i + 2 ≤ n}
    (level : BuildLevel I within) (budget : ℕ) : Prop :=
  ∀ tape : LevelTape I (i + 2),
    ∃ C : def_circuit (SourceCodeWidth d n o (i + 2))
          (SourceCodeWidth d n o (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)),
      circuitGateCost C ≤ budget ∧
      ∀ source : BoundedCircuit d.S (i + 2) (d.levelOutput n o (i + 2)),
        let r := level.run source tape
        evalCircuit C (def_code source) =
          bitsAppend (def_code r.child) (bitsAppend r.publicKey r.functionalKey)

def prependInput {n m o : ℕ} (C : def_circuit n o) : def_circuit (n + m) (o + m) :=
  (C.mapInputs (Fin.castAdd m)).append (Circuit.wiring Boolean.signature (Fin.natAdd n))

theorem eval_prependInput {n m o : ℕ} (C : def_circuit n o) (word : def_bits n)
    (aux : def_bits m) :
    evalCircuit (prependInput C) (bitsAppend word aux) = bitsAppend (evalCircuit C word) aux := by
  unfold prependInput
  rw [eval_append, eval_mapInputs]
  congr 1
  · exact congrArg (evalCircuit C) (funext (Fin.append_left word aux))
  · exact funext (Fin.append_right word aux)

@[simp] theorem gateCost_prependInput {n m o : ℕ} (C : def_circuit n o) :
    circuitGateCost (prependInput (m := m) C) = circuitGateCost C := by
  simp [prependInput]

private def evaluateAt {S i o : ℕ} (x : def_bits i) :
    def_circuit (codeLength S i o) o :=
  (evaluatePaddedCode S i o).comp
    ((Circuit.id Boolean.signature _).append (literal x))

private theorem eval_evaluateAt {S i o : ℕ} (C : BoundedCircuit S i o) (x : def_bits i) :
    evalCircuit (evaluateAt x) (def_code C) = evalCircuit C.val x := by
  unfold evaluateAt
  rw [eval_comp, eval_append, eval_id, eval_literal, eval_evaluatePaddedCode]

private theorem gateCost_evaluateAt {S i o : ℕ} (x : def_bits i) :
    circuitGateCost (evaluateAt (S := S) (o := o) x) =
      circuitGateCost (evaluatePaddedCode S i o) + i := by
  have hId (w : ℕ) : circuitGateCost (Circuit.id Boolean.signature w) = 0 := rfl
  simp [evaluateAt, hId, Nat.add_comm]

/-- A straight-line circuit performs the lower calls from the current source code. No stage
needs to duplicate the remaining calls or the final test. -/
theorem exists_chainDataCircuit {d : CompilerDimensions} {n o : ℕ} (I : Input d n o)
    (levels : ∀ i (within : i + 2 ≤ n), BuildLevel I within)
    (fits : ∀ l, 2 ≤ l → l ≤ n → I.levelFits l)
    (maxStep baseCost : ℕ)
    (steps : ∀ i within, (levels i within).HasProcessor maxStep)
    (base : 2 * (circuitGateCost (evaluatePaddedCode d.S 1 (d.levelOutput n o 1)) + 1) ≤ baseCost)
    (i : ℕ) (positive : 1 ≤ i) (within : i ≤ n) (r : def_bits (I.coinWidth i)) :
    ∃ C : def_circuit (SourceCodeWidth d n o i) (I.chainDataWidth i),
      circuitGateCost C ≤ baseCost + (i - 1) * maxStep ∧
      ∀ source : BoundedCircuit d.S i (d.levelOutput n o i),
        I.build i source r =
          some (I.chainFromData fits within (evalCircuit C (def_code source))) := by
  induction i with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      let C₀ : def_circuit (SourceCodeWidth d n o 1) (d.levelOutput n o 1) :=
        evaluateAt (fun _ => false)
      let C₁ : def_circuit (SourceCodeWidth d n o 1) (d.levelOutput n o 1) :=
        evaluateAt (fun _ => true)
      refine ⟨C₀.append C₁, ?_, ?_⟩
      · change circuitGateCost (C₀.append C₁) ≤ baseCost + (1 - 1) * maxStep
        simpa only [C₀, C₁, circuitGateCost_append, gateCost_evaluateAt,
          Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.two_mul] using base
      · intro source
        change some (Chain.table (evalCircuit source.val fun _ => false)
          (evalCircuit source.val fun _ => true)) = _
        rw [eval_append, show evalCircuit C₀ (def_code source) =
          evalCircuit source.val (fun _ => false) from eval_evaluateAt source _,
          show evalCircuit C₁ (def_code source) =
            evalCircuit source.val (fun _ => true) from eval_evaluateAt source _]
        congr 1
        exact congrArg₂ Chain.table (funext (Fin.append_left _ _))
          (funext (Fin.append_right _ _)) |>.symm
    | succ i =>
      let level := levels i within
      let tape : LevelTape I (i + 2) := bitsLeft r
      let lower : def_bits (I.coinWidth (i + 1)) := bitsRight r
      obtain ⟨step, stepSize, hstep⟩ := steps i within tape
      obtain ⟨rest, restSize, hrest⟩ := ih (by omega) (by omega) lower
      let C := (prependInput rest).comp step
      refine ⟨C, ?_, ?_⟩
      · change circuitGateCost ((prependInput rest).comp step) ≤ baseCost + (i + 2 - 1) * maxStep
        rw [circuitGateCost_comp, gateCost_prependInput]
        have hc : (i + 2 - 1) * maxStep = (i + 1 - 1) * maxStep + maxStep := by
          rw [show i + 2 - 1 = (i + 1 - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      · intro source
        let result := level.run source tape
        have rEq : bitsAppend tape lower = r := by
          funext j
          induction j using Fin.addCases with
          | left j => simp [tape, bitsLeft]
          | right j => simp [lower, bitsRight]
        rw [← rEq, level.build_eq source tape lower, hrest result.child]
        change some (Chain.next within (I.chainFromData fits _ (evalCircuit rest (def_code result.child)))
          (paddedSecret result.publicKey result.functionalKey)) =
          some (I.chainFromData fits within (evalCircuit C (def_code source)))
        unfold C
        rw [eval_comp, hstep source, eval_prependInput, chainFromData_next]

/-- Extend the rebuilt lower chain by its freshly issued key and the fixed upper suffix.
The original test circuit occurs once in this observer. -/
theorem exists_observeChildCircuit {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (within : i + 2 ≤ n) (fits : ∀ l, 2 ≤ l → l ≤ n → I.levelFits l)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1)
    (suffix : ChainSuffix d n (i + 2)) (valid : suffix.Valid I)
    (r : def_bits (I.coinWidth (i + 1)))
    (rebuild : def_circuit (SourceCodeWidth d n o (i + 1)) (I.chainDataWidth (i + 1)))
    (rebuild_ok : ∀ source : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)),
      I.build (i + 1) source r =
        some (I.chainFromData fits (by omega : i + 1 ≤ n) (evalCircuit rebuild (def_code source)))) :
    ∃ test : def_circuit
        (SourceCodeWidth d n o (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)) 1,
      circuitGateCost test ≤ circuitGateCost D + circuitGateCost rebuild +
        codeLength d.outputSize n o ∧
      ∀ (child : def_circuit (i + 1) (d.R + d.R)) (hchild : circuitSize child ≤ d.S)
        (pk : def_bits d.R) (key : def_bits (I.feAt (i + 2)).keyLen),
        let child' : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)) :=
          ⟨child.comapOutputs (Fin.cast (lowerOutput_eq d (o := o) (by omega))),
            (compiler_circuitSize_comapOutputs_cast _ _).trans_le hchild⟩
        evalCircuit test (bitsAppend (def_code child') (bitsAppend pk key)) 0 =
          I.observeChild cap D suffix within child (paddedSecret pk key) r := by
  let fields : ChainFields I (I.chainDataWidth (i + 2)) (i + 2) :=
    ChainFields.fromData fits _ within id
  obtain ⟨full, hfull⟩ := valid.exists_finishFields fields
  obtain ⟨emit, hemit, hemitSize⟩ := exists_emitCodeCircuit I full cap
  have hEmit : circuitGateCost emit ≤ codeLength d.outputSize n o := by
    rw [circuitSize_eq_ports_add_gateCost] at hemitSize
    omega
  refine ⟨(D.comp emit).comp (prependInput rebuild), ?_, ?_⟩
  · simp only [circuitGateCost_comp, gateCost_prependInput]
    omega
  · intro child hchild pk key child'
    rw [eval_comp, eval_prependInput, eval_comp, hemit, hfull]
    change I.testChain cap D suffix
      (some (I.chainFromData fits within
        (bitsAppend (evalCircuit rebuild (def_code child')) (bitsAppend pk key)))) = _
    rw [chainFromData_next, I.observeChild_eq cap D suffix within child _ r hchild,
      I.testChain_push cap D suffix within, rebuild_ok child']
    rfl

end Obfuscation.Compiler

end
