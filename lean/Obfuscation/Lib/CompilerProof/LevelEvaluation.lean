module

public import Obfuscation.Defs.Compiler
public import Obfuscation.Lib.CompilerTapeEvaluation

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits

theorem eval_comp {n m o : ℕ} (d : def_circuit m o) (c : def_circuit n m)
    (x : def_bits n) :
    evalCircuit (d.comp c) x = evalCircuit d (evalCircuit c x) :=
  Circuit.eval_comp d c x

theorem eval_append {n m o : ℕ} (c : def_circuit n m) (d : def_circuit n o)
    (x : def_bits n) :
    evalCircuit (c.append d) x = bitsAppend (evalCircuit c x) (evalCircuit d x) :=
  Circuit.eval_append c d x

theorem eval_comapOutputs {n m o : ℕ} (c : def_circuit n o) (f : Fin m → Fin o)
    (x : def_bits n) :
    evalCircuit (c.comapOutputs f) x = evalCircuit c x ∘ f :=
  Circuit.eval_comapOutputs c f Boolean.interpretation x

theorem eval_mapInputs {n m o : ℕ} (c : def_circuit n o) (f : Fin n → Fin m)
    (x : def_bits m) :
    evalCircuit (c.mapInputs f) x = evalCircuit c (x ∘ f) :=
  Circuit.eval_mapInputs c f Boolean.interpretation x

theorem eval_id {n : ℕ} (x : def_bits n) :
    evalCircuit (Circuit.id Boolean.signature n) x = x := by
  simp [evalCircuit, Circuit.id]

theorem resize_resize_of_le {m n : ℕ} (h : m ≤ n) (word : def_bits m) :
    (resize (resize (out := n) word) : def_bits m) = word := by
  funext j
  simp [resize, j.isLt, j.isLt.trans_le h]

@[simp] theorem eval_resizeCircuit {m n : ℕ} (word : def_bits m) :
    evalCircuit (resizeCircuit m n) word = resize word := by
  funext j
  unfold resizeCircuit
  split
  · rename_i h
    simp [evalCircuit, inputs, resize, j.isLt.trans_le h]
  · simp only [eval_comapOutputs, eval_append, eval_id, eval_literal]
    unfold resize
    split
    · rename_i hj
      simp only [Function.comp_apply, dite_eq_left hj]
      exact Fin.append_left word _ ⟨j.val, hj⟩
    · rename_i hj
      simp only [Function.comp_apply, dite_eq_right hj]
      have last_eq : Fin.last m = Fin.natAdd m (0 : Fin 1) := rfl
      rw [last_eq]
      exact Fin.append_right word (fun _ : Fin 1 => false) 0

theorem eval_select_bits {n w : ℕ} (c : def_circuit n 1) (left right : def_circuit n w)
    (x : def_bits n) :
    evalCircuit (select c left right) x =
      if evalCircuit c x 0 then evalCircuit right x else evalCircuit left x := by
  have control : evalCircuit c x = fun _ => evalCircuit c x 0 :=
    funext fun j => congrArg (evalCircuit c x) (Subsingleton.elim j 0)
  unfold select evalCircuit
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append]
  change (Boolean.muxCircuit w).eval Boolean.interpretation
      (bitsAppend (evalCircuit c x) (bitsAppend (evalCircuit right x) (evalCircuit left x))) = _
  conv_lhs => rw [control]
  exact Boolean.eval_muxCircuit _ _ _

theorem eval_xorCircuit_append {w : ℕ} (a b : def_bits w) :
    evalCircuit (xorCircuit w) (bitsAppend a b) = fun j => a j ^^ b j := by
  funext j
  have hr : bitsAppend a b (j.addNat w) = b j := by
    rw [show j.addNat w = Fin.natAdd w j from Fin.ext (Nat.add_comm _ _)]
    exact Fin.append_right a b j
  simp [xorCircuit, evalCircuit, Formula.eval_xor, hr]

/-- An issued message decrypts its own slot and evaluates the chosen universal program. -/
theorem eval_wrapper_programs {k P i o : ℕ} (G : Generator k) (U : def_circuit (P + i) o)
    (wiring : Bool → def_bits G.wiringWidth) (seed : Bool → def_bits k)
    (program : Bool → def_bits P) (x : def_bits i) (b : Bool) :
    evalCircuit (wrapper G U (fun t => ProgramSlot.make G (wiring t) (seed t) (program t)))
      (bitsAppend x (bitsAppend (seed b) (fun _ : Fin 1 => b))) =
      evalCircuit U (bitsAppend (program b) x) := by
  let word := bitsAppend x (bitsAppend (seed b) (fun _ : Fin 1 => b))
  have hseed : evalCircuit (inputs i (by omega) : def_circuit (i + (k + 1)) k) word = seed b := by
    funext j
    change bitsAppend x (bitsAppend (seed b) _) (Fin.natAdd i (Fin.castAdd 1 j)) = _
    simp only [bitsAppend, Fin.append_right, Fin.append_left]
  have hslot : evalCircuit (inputs (i + k) (by omega) : def_circuit (i + (k + 1)) 1)
      word 0 = b := by
    change bitsAppend x (bitsAppend (seed b) (fun _ : Fin 1 => b))
      (Fin.natAdd i (Fin.natAdd k 0)) = _
    simp only [bitsAppend, Fin.append_right]
  have hdata : evalCircuit (inputs 0 (by omega) : def_circuit (i + (k + 1)) i) word = x := by
    funext j
    simpa only [evalCircuit, inputs, Circuit.eval_wiring, Nat.zero_add, Function.comp_def,
      bitsAppend, Fin.castAdd, Fin.castLE] using
      Fin.append_left x (bitsAppend (seed b) (fun _ : Fin 1 => b)) j
  change evalCircuit (wrapper G U _) word = _
  unfold wrapper
  simp only [Circuit.eval_comp, Circuit.eval_append]
  change evalCircuit U
    (bitsAppend (evalCircuit (select _ _ _) word) (evalCircuit (inputs 0 _) word)) = _
  rw [eval_select_bits, hslot, hdata]
  have hdecrypt (t : Bool) (ht : t = b) :
      evalCircuit ((xorCircuit P).comp
        ((literal ((ProgramSlot.make G (wiring t) (seed t) (program t)).ciphertext)).append
        ((expandCircuit G ((ProgramSlot.make G (wiring t) (seed t) (program t)).wiring) P).comp
          (inputs i (by omega))))) word = program t := by
    subst t
    simp only [eval_comp, eval_append, hseed, eval_literal,
      eval_xorCircuit_append]
    funext j
    change ((program b j ^^ expand G (wiring b) P (seed b) j) ^^
      expand G (wiring b) P (seed b) j) = program b j
    simp
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    rw [hdecrypt false rfl]
  · rw [ite_eq_left rfl]
    rw [hdecrypt true rfl]

/-- The compiled encryptor wires the FE tape and message into its supplied public circuit. -/
theorem eval_compilePEnc {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i) (x : def_bits i) :
    evalCircuit (compilePEnc I key) x =
      resize (evalCircuit ((I.feAt i).compileEnc (resize key.publicKey))
        (bitsAppend (key.message x) (resize (evalCircuit (key.tape.circuit I.generator d.R) x)))) := by
  unfold compilePEnc EncryptionKey.message
  rw [eval_comp, eval_resizeCircuit]
  erw [eval_comp, eval_append]
  simp only [eval_append, eval_comp, eval_id, eval_literal, eval_resizeCircuit]
  rfl

/-- The compiled encryption circuit computes the puncturable encryption function on issued keys. -/
theorem eval_compilePEnc_eq {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i)
    (hencrypt : ∀ x r, evalCircuit ((I.feAt i).compileEnc (resize key.publicKey))
      (bitsAppend x r) = FEEnc (I.feAt i) (resize key.publicKey) x r)
    (x : def_bits i) :
    evalCircuit (compilePEnc I key) x = penc I key x := by
  rw [eval_compilePEnc, hencrypt]
  rfl

/-- Both outputs of the child encrypt an extension of the same input. -/
theorem eval_childCircuit_eq {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth (i + 1)) (x : def_bits i) :
    evalCircuit (childCircuit I i key) x =
      bitsAppend
        (evalCircuit (compilePEnc I key) (bitsAppend x (fun _ : Fin 1 => false)))
        (evalCircuit (compilePEnc I key) (bitsAppend x (fun _ : Fin 1 => true))) := by
  unfold childCircuit
  simp only [eval_append, eval_comp, eval_id, eval_literal]

private theorem field_resize_fit {n m w : ℕ} (word : def_bits n) (offset : ℕ)
    (h : offset + w ≤ m) :
    field (w := w) (resize (out := m) word) offset = field word offset := by
  funext j
  have hj : offset + j.val < m :=
    (Nat.add_lt_add_left j.isLt offset).trans_le h
  simp [field, resize, hj]

private theorem field_append_right {n m w : ℕ} (a : def_bits n) (b : def_bits m) (offset : ℕ) :
    field (w := w) (bitsAppend a b) (n + offset) = field b offset := by
  funext j
  by_cases hj : offset + j.val < m
  · have hp : n + offset + j.val < n + m := by omega
    simp only [field, dite_eq_left hj, dite_eq_left hp]
    have hindex : (⟨n + offset + j.val, hp⟩ : Fin (n + m)) =
        Fin.natAdd n ⟨offset + j.val, hj⟩ := Fin.ext (by simp [Nat.add_assoc])
    rw [hindex]
    exact Fin.append_right a b _
  · have hp : ¬ n + offset + j.val < n + m := by omega
    simp [field, hj, hp]

private theorem field_append_start {n m : ℕ} (a : def_bits n) (b : def_bits m) :
    field (w := n) (bitsAppend a b) 0 = a := by
  funext j
  have hp : 0 + j.val < n + m := by have := j.isLt; omega
  simp only [field, dite_eq_left hp]
  have hindex : (⟨0 + j.val, hp⟩ : Fin (n + m)) = Fin.castAdd m j := Fin.ext (by simp)
  rw [hindex]
  exact Fin.append_left a b j

private theorem field_append_end {n m : ℕ} (a : def_bits n) (b : def_bits m) :
    field (w := m) (bitsAppend a b) n = b := by
  rw [show field (w := m) (bitsAppend a b) n = field b 0 by
    simpa only [Nat.add_zero] using field_append_right (w := m) a b 0]
  funext j
  simp [field, j.isLt]

private theorem foldl_and_true {n : ℕ} (test : Fin n → Bool) (pass : ∀ j, test j = true) :
    Fin.foldl n (fun ok j => ok && test j) true = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ_last, ih (fun j => test j.castSucc) (fun j => pass j.castSucc), pass]
    rfl

/-- Reading a padded functional key recovers the original key when its fields fit. -/
theorem readSecret_paddedSecret {d : CompilerDimensions} {keyWidth : ℕ}
    (pk : def_bits d.R) (key : def_bits keyWidth) (hk : keyWidth ≤ d.secretKeyCap)
    (hfit : d.R + d.secretLengthWidth + keyWidth ≤ d.secretWidth) :
    readSecret keyWidth (paddedSecret pk key) = some key := by
  let len : def_bits d.secretLengthWidth := fun j => keyWidth.testBit j.val
  let raw := bitsAppend pk (bitsAppend len key)
  let finish := d.R + d.secretLengthWidth + keyWidth
  let word := resize (out := d.secretWidth) raw
  have hlen : field (w := d.secretLengthWidth) word d.R = len := by
    rw [field_resize_fit _ _ (by omega : d.R + d.secretLengthWidth ≤ d.secretWidth)]
    simpa only [Nat.add_zero, field_append_start] using
      field_append_right (w := d.secretLengthWidth) pk (bitsAppend len key) 0
  have hzero : field (w := d.secretWidth - finish) word finish = fun _ => false := by
    rw [field_resize_fit _ _ (by dsimp [finish]; omega :
      finish + (d.secretWidth - finish) ≤ d.secretWidth)]
    funext j
    have hj : ¬ finish + j.val < d.R + (d.secretLengthWidth + keyWidth) := by
      dsimp [finish]
      omega
    simp [field, hj]
  have hkey : field (w := keyWidth) word (d.R + d.secretLengthWidth) = key := by
    rw [field_resize_fit _ _ hfit, field_append_right, field_append_end]
  unfold readSecret
  change (if keyWidth ≤ d.secretKeyCap ∧ finish ≤ d.secretWidth then
    if (Fin.foldl d.secretLengthWidth (fun ok j =>
        ok && (field word d.R j == len j)) true) &&
      (Fin.foldl (d.secretWidth - finish) (fun ok j =>
        ok && !field (w := d.secretWidth - finish) word finish j) true) then
      some (field word (d.R + d.secretLengthWidth)) else none else none) = _
  rw [ite_eq_left ⟨hk, hfit⟩, hlen, hzero,
    foldl_and_true _ (fun _ => by simp),
    foldl_and_true (fun _ : Fin (d.secretWidth - finish) => !false) (fun _ => rfl), hkey]
  rfl

theorem lowerOutput_eq (d : CompilerDimensions) {i n o : ℕ} (hi : i < n) :
    d.levelOutput n o i = d.R + d.R := by
  simp [CompilerDimensions.levelOutput, Nat.ne_of_lt hi]

/-- The top key combines with the selected child ciphertext to give one FE decryption. -/
theorem eval_evaluator_next {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (hi : i + 2 ≤ n) (lower : Chain d n o (i + 1)) (padded : def_bits d.secretWidth)
    (key : def_bits (I.feAt (i + 2)).keyLen)
    (hread : readSecret (d := d) (I.feAt (i + 2)).keyLen padded = some key)
    (x : def_bits (i + 1)) (b : Bool) (left right : def_bits d.R)
    (hpair : evalCircuit (I.evaluator lower) x ∘
      Fin.cast ((lowerOutput_eq d (o := o) (show i + 1 < n by omega)).symm) =
      bitsAppend left right) :
    evalCircuit (I.evaluator (.next (i := i) hi lower padded))
      (bitsAppend (n := i + 1) x (fun _ : Fin 1 => b)) =
      FEDec (I.feAt (i + 2)) key (resize (if b then right else left)) := by
  let word := bitsAppend x (fun _ : Fin 1 => b)
  have hprefix : word ∘ Fin.castSucc = x := funext fun j => Fin.append_left x _ j
  have hselector : evalCircuit (inputs (i + 1) (by omega) : def_circuit (i + 2) 1) word =
      fun _ => b := by
    funext j
    change bitsAppend x (fun _ : Fin 1 => b) (Fin.natAdd (i + 1) j) = _
    exact Fin.append_right x _ j
  have hswap : bitsAppend left right ∘ Fin.addCases (Fin.natAdd d.R) (Fin.castAdd d.R) =
      bitsAppend right left := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.addCases_left, bitsAppend, Fin.append_right,
        Fin.append_left]
    · simp only [Function.comp_apply, Fin.addCases_right, bitsAppend, Fin.append_right,
        Fin.append_left]
  change evalCircuit (I.evaluator (.next hi lower padded)) word = _
  simp only [Input.evaluator, hread]
  simp only [eval_comp, eval_append, eval_literal, eval_resizeCircuit, eval_comapOutputs,
    eval_mapInputs, hprefix, hpair, hselector]
  unfold FEDec
  congr 1
  change bitsAppend key (resize (evalCircuit (Boolean.muxCircuit d.R)
    (bitsAppend (fun _ : Fin 1 => b) ((bitsAppend left right) ∘
      Fin.addCases (Fin.natAdd d.R) (Fin.castAdd d.R))))) = _
  rw [hswap]
  unfold evalCircuit
  rw [Boolean.eval_muxCircuit]

theorem eval_evaluator_table {d : CompilerDimensions} {n o : ℕ} (I : Input d n o)
    (left right : def_bits (d.levelOutput n o 1)) (x : def_bits 1) :
    evalCircuit (I.evaluator (.table left right)) x = if x 0 then right else left := by
  simp only [Input.evaluator, eval_select_bits, eval_literal]
  rfl

/-- The guarded issuer succeeds with the prescribed keys when the wrapper and widths fit. -/
theorem issueLevel_eq_some {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (programs : Bool → def_bits d.P)
    (word : def_bits (LevelCoins.width d.d I.generator.sampleWiring.coins i
      (I.feAt i).joint.coins))
    (hwrap : ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (wrapper I.generator (I.universal i).evaluator slots) ≤ d.T)
    (hfit : I.levelFits i) :
    let coins : LevelCoins d.d I.generator.sampleWiring.coins i (I.feAt i).joint.coins :=
      LevelCoins.parse word
    let slots := coins.programSlots I.generator programs
    let f : BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i) :=
      ⟨wrapper I.generator (I.universal i).evaluator slots, hwrap slots⟩
    let issued := FEJoint (I.feAt i) f coins.jointTape
    let paddedPk : def_bits d.R := resize issued.1
    let tape := TapeKey.regular coins.root
      (fun j => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings j))
    issueLevel I i programs word =
      some (⟨paddedPk, tape, coins.slotSecret coins.selectedSlot, coins.selectedSlot⟩,
        paddedSecret (d := d) paddedPk issued.2) := by
  dsimp only
  unfold issueLevel
  dsimp only
  rw [dite_eq_left (hwrap _), ite_eq_left hfit]

end Obfuscation.Compiler

end
