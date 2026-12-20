module

public import Obfuscation.Lib.CompilerProof.LevelEvaluation
public import Obfuscation.Lib.CompilerProof.SizeBounds

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits

theorem decrypt_compilePEnc {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (f : BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i))
    (j : def_bits (I.feAt i).joint.coins) (key : EncryptionKey d I.generator.wiringWidth i)
    (hpk : resize key.publicKey = (FEJoint (I.feAt i) f j).1)
    (hct : (I.feAt i).ctLen ≤ d.R)
    (hcorrect : FECorrect (I.feAt i))
    {A : ℕ} {delta : ℝ} (hsuccinct : FESuccinct (I.feAt i) A delta)
    (x : def_bits i) :
    FEDec (I.feAt i) (FEJoint (I.feAt i) f j).2 (resize (evalCircuit (compilePEnc I key) x)) =
      evalCircuit f.val (key.message x) := by
  have hencrypt := (hsuccinct.2.2.2.2.2 f j).2
  rw [← hpk] at hencrypt
  rw [eval_compilePEnc_eq I key hencrypt]
  unfold penc
  dsimp only
  rw [resize_resize_of_le hct, hpk]
  exact hcorrect f (key.message x) j _

private theorem append_prefix_last {i : ℕ} (x : def_bits (i + 1)) :
    bitsAppend (bitsLeft (n := i) (m := 1) x) (fun _ : Fin 1 => bitsRight (n := i) x 0) = x := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · exact Fin.append_left (bitsLeft (n := i) (m := 1) x) _ j
  · have h : j = 0 := Subsingleton.elim _ _
    subst j
    exact Fin.append_right (bitsLeft (n := i) (m := 1) x) _ 0

/-- Build a chain on every tape. Correct universal programs make its evaluator agree with the source. -/
theorem build_succeeds_and_correct {d : CompilerDimensions} {n o : ℕ} (I : Input d n o)
    {A : ℕ} {delta : ℝ}
    (hwrap : ∀ i, 2 ≤ i → i ≤ n → ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (wrapper I.generator (I.universal i).evaluator slots) ≤ d.T)
    (hFE : ∀ i, 2 ≤ i → i ≤ n → I.levelFits i ∧ FECorrect (I.feAt i) ∧
      FESuccinct (I.feAt i) A delta)
    (hchild : ∀ i, 1 ≤ i → i + 1 ≤ n →
      ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 1)) (d.levelOutput n o (i + 1)))
        (j : def_bits (I.feAt (i + 1)).joint.coins)
        (key : EncryptionKey d I.generator.wiringWidth (i + 1)),
        resize key.publicKey = (FEJoint (I.feAt (i + 1)) f j).1 →
        circuitSize (childCircuit I i key) ≤ d.S)
    {i : ℕ} (hi : i ≤ n) (C : BoundedCircuit d.S i (d.levelOutput n o i))
    (r : def_bits (I.coinWidth i)) :
    ∃ chain, I.build i C r = some chain ∧
      ((∀ j, 2 ≤ j → j ≤ i → (I.universal j).correct) →
        ∀ x, evalCircuit (I.evaluator chain) x = evalCircuit C.val x) := by
  induction i with
  | zero =>
    refine ⟨.zero (evalCircuit C.val Fin.elim0), rfl, ?_⟩
    intro _ x
    rw [show x = Fin.elim0 from Subsingleton.elim _ _]
    exact eval_literal _ _
  | succ i ih =>
    cases i with
    | zero =>
      refine ⟨.table (evalCircuit C.val fun _ => false) (evalCircuit C.val fun _ => true),
        rfl, ?_⟩
      intro _ x
      rw [eval_evaluator_table]
      have hx : x = fun _ => x 0 := funext fun j => congrArg x (Subsingleton.elim (α := Fin 1) j 0)
      cases h : x 0
      · rw [ite_eq_right Bool.false_ne_true]
        exact congrArg (evalCircuit C.val) (by simpa only [h] using hx.symm)
      · rw [ite_eq_left rfl]
        exact congrArg (evalCircuit C.val) (by simpa only [h] using hx.symm)
    | succ i =>
      have hbase : 2 ≤ i + 2 := by omega
      obtain ⟨hfit, hcorrect, hsuccinct⟩ := hFE (i + 2) hbase hi
      let program := (I.universal (i + 2)).program C
      let coins : LevelCoins d.d I.generator.sampleWiring.coins (i + 2)
          (I.feAt (i + 2)).joint.coins := LevelCoins.parse (bitsLeft r)
      let slots := coins.programSlots I.generator (fun _ => program)
      let f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)) :=
        ⟨wrapper I.generator (I.universal (i + 2)).evaluator slots,
          hwrap (i + 2) hbase hi slots⟩
      let issued := FEJoint (I.feAt (i + 2)) f coins.jointTape
      let key : EncryptionKey d I.generator.wiringWidth (i + 2) :=
        ⟨resize issued.1, TapeKey.regular coins.root
          (fun j => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings j)),
          coins.slotSecret coins.selectedSlot, coins.selectedSlot⟩
      let padded := paddedSecret key.publicKey issued.2
      have hIssue : issueLevel I (i + 2) (fun _ => program) (bitsLeft r) = some (key, padded) :=
        issueLevel_eq_some I _ _ (hwrap (i + 2) hbase hi) hfit
      have hpk : resize key.publicKey = issued.1 := resize_resize_of_le hfit.1 _
      let lower : def_circuit (i + 1) (d.levelOutput n o (i + 1)) :=
        (childCircuit I (i + 1) key).comapOutputs
          (Fin.cast (lowerOutput_eq d (o := o) (show i + 1 < n by omega)))
      have hlower : circuitSize lower ≤ d.S :=
        (compiler_circuitSize_comapOutputs_cast _ _).trans_le (hchild (i + 1) (by omega) hi f coins.jointTape key hpk)
      obtain ⟨chain, hchain, hchainCorrect⟩ := ih (by omega) ⟨lower, hlower⟩ (bitsRight r)
      refine ⟨.next hi chain padded, ?_, ?_⟩
      · simp only [Input.build, dite_eq_left hi]
        erw [hIssue]
        change (if hk : circuitSize lower ≤ d.S then
          (I.build (i + 1) ⟨lower, hk⟩ (bitsRight r)).bind (fun c => some (Chain.next hi c padded))
          else none) = some (Chain.next hi chain padded)
        rw [dite_eq_left hlower, hchain]
        rfl
      · intro huniv data
        let x := bitsLeft (n := i + 1) (m := 1) data
        let b := bitsRight (n := i + 1) (m := 1) data 0
        let left := evalCircuit (compilePEnc I key) (bitsAppend (n := i + 1) x (fun _ : Fin 1 => false))
        let right := evalCircuit (compilePEnc I key) (bitsAppend (n := i + 1) x (fun _ : Fin 1 => true))
        have hpair : evalCircuit (I.evaluator chain) x ∘
            Fin.cast ((lowerOutput_eq d (o := o) (show i + 1 < n by omega)).symm) =
            bitsAppend left right := by
          rw [hchainCorrect (fun j hbase hlevel => huniv j hbase (by omega)) x]
          change evalCircuit lower x ∘ Fin.cast _ = _
          unfold lower
          rw [eval_comapOutputs, Function.comp_assoc]
          have hcast : Fin.cast (lowerOutput_eq d (o := o) (show i + 1 < n by omega)) ∘
              Fin.cast ((lowerOutput_eq d (o := o) (show i + 1 < n by omega)).symm) = id :=
            funext fun _ => Fin.ext rfl
          rw [hcast, Function.comp_id]
          exact eval_childCircuit_eq I key x
        have hread : readSecret (d := d) (I.feAt (i + 2)).keyLen padded = some issued.2 :=
          readSecret_paddedSecret key.publicKey issued.2 hfit.2.2.2.1 hfit.2.2.2.2
        have hdata : bitsAppend (n := i + 1) x (fun _ : Fin 1 => b) = data :=
          append_prefix_last data
        have hselect : (if b then right else left) =
            evalCircuit (compilePEnc I key) (bitsAppend (n := i + 1) x (fun _ : Fin 1 => b)) := by
          cases b <;> rfl
        calc
          evalCircuit (I.evaluator (.next hi chain padded)) data =
              FEDec (I.feAt (i + 2)) issued.2 (resize (if b then right else left)) := by
            rw [← hdata]
            exact eval_evaluator_next I hi chain padded issued.2 hread x b left right hpair
          _ = evalCircuit f.val (key.message data) := by
            rw [hselect, hdata]
            exact decrypt_compilePEnc I f coins.jointTape key hpk hfit.2.1 hcorrect hsuccinct data
          _ = evalCircuit C.val data := by
            have hSlots := eval_wrapper_programs I.generator (I.universal (i + 2)).evaluator
              (fun b => I.generator.sampleWiring.run Fin.elim0 (coins.slotWiring b))
              coins.slotSecret (fun _ => program) data coins.selectedSlot
            exact hSlots.trans (huniv (i + 2) hbase (le_refl _) C data)

/-- The base builder sees only values in its source's zero- or one-input truth table. -/
theorem build_base_eq {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (hi : i ≤ 1) (C₀ C₁ : BoundedCircuit d.S i (d.levelOutput n o i))
    (h : ∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x)
    (r : def_bits (I.coinWidth i)) :
    I.build i C₀ r = I.build i C₁ r := by
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [Input.build, h]
  · simp only [Input.build, h]

/-- The cap checks accept a successfully built chain and its evaluator. -/
theorem compile_succeeds_and_correct {d : CompilerDimensions} {s n o : ℕ} (I : Input d n o)
    (hbuild : ∀ (C : BoundedCircuit d.S n (d.levelOutput n o n))
      (r : def_bits (I.coinWidth n)),
      ∃ chain, I.build n C r = some chain ∧
        ((∀ j, 2 ≤ j → j ≤ n → (I.universal j).correct) →
          ∀ x, evalCircuit (I.evaluator chain) x = evalCircuit C.val x))
    (hcap : ∀ chain : Chain d n o n, circuitSize (I.evaluator chain) ≤ d.outputSize)
    (C : BoundedCircuit s n o) (r : def_bits (I.coinWidth n))
    (hsource : circuitSize (C.val.comapOutputs
      (Fin.cast (by simp [CompilerDimensions.levelOutput]) : Fin (d.levelOutput n o n) → Fin o)) ≤ d.S) :
    ∃ result, I.compile C r = some result ∧
      ((∀ j, 2 ≤ j → j ≤ n → (I.universal j).correct) →
        ∀ x, evalCircuit result.val x = evalCircuit C.val x) := by
  let hShape : d.levelOutput n o n = o := by simp [CompilerDimensions.levelOutput]
  let src := C.val.comapOutputs (Fin.cast hShape)
  obtain ⟨chain, hchain, hcorrect⟩ := hbuild ⟨src, hsource⟩ r
  let result := (I.evaluator chain).comapOutputs (Fin.cast hShape.symm)
  have hsize : circuitSize result ≤ d.outputSize :=
    (compiler_circuitSize_comapOutputs_cast _ _).trans_le (hcap chain)
  refine ⟨⟨result, hsize⟩, ?_, ?_⟩
  · unfold Input.compile
    change (if h : circuitSize src ≤ d.S then
      (I.build n ⟨src, h⟩ r).bind (fun chain =>
        let result := (I.evaluator chain).comapOutputs (Fin.cast hShape.symm)
        if hr : circuitSize result ≤ d.outputSize
          then some (⟨result, hr⟩ : BoundedCircuit d.outputSize n o) else none) else none) = _
    rw [dite_eq_left hsource, hchain]
    change (if hr : circuitSize result ≤ d.outputSize then
      some (⟨result, hr⟩ : BoundedCircuit d.outputSize n o) else none) = _
    rw [dite_eq_left hsize]
  · intro huniv x
    change evalCircuit result x = _
    unfold result
    rw [eval_comapOutputs, hcorrect huniv x]
    change evalCircuit src x ∘ Fin.cast hShape.symm = _
    unfold src
    rw [eval_comapOutputs]
    exact funext fun j => congrArg (evalCircuit C.val x) (Fin.ext (by rfl))

/-- At arity at most one, equivalent sources feed the same chain to the final check. -/
theorem compile_base_eq {d : CompilerDimensions} {s n o : ℕ} (I : Input d n o)
    (hn : n ≤ 1) (C₀ C₁ : BoundedCircuit s n o)
    (heq : ∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x)
    (hsrc : ∀ C : BoundedCircuit s n o, circuitSize (C.val.comapOutputs
      (Fin.cast (by simp [CompilerDimensions.levelOutput]) : Fin (d.levelOutput n o n) → Fin o)) ≤ d.S)
    (r : def_bits (I.coinWidth n)) :
    I.compile C₀ r = I.compile C₁ r := by
  let hShape : d.levelOutput n o n = o := by simp [CompilerDimensions.levelOutput]
  let src (C : BoundedCircuit s n o) : BoundedCircuit d.S n (d.levelOutput n o n) :=
    ⟨C.val.comapOutputs (Fin.cast hShape), hsrc C⟩
  have hbase : I.build n (src C₀) r = I.build n (src C₁) r :=
    build_base_eq I hn (src C₀) (src C₁) (fun x => by
      change evalCircuit (C₀.val.comapOutputs _) x = evalCircuit (C₁.val.comapOutputs _) x
      rw [eval_comapOutputs, eval_comapOutputs, heq x]) r
  unfold Input.compile
  simp only [dite_eq_left (hsrc C₀), dite_eq_left (hsrc C₁)]
  erw [hbase]

end Obfuscation.Compiler

namespace Obfuscation

open Compiler

/-- The named compiler builds a chain at every used level on every tape. -/
theorem compiler_build_succeeds_and_correct (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (level : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ (C : BoundedCircuit d.S i (d.levelOutput n o i)) (r : def_bits (I.coinWidth i)),
      ∃ chain, I.build i C r = some chain ∧
        ((∀ j, 2 ≤ j → j ≤ i → (I.universal j).correct) →
          ∀ x, evalCircuit (I.evaluator chain) x = evalCircuit C.val x) := by
  dsimp only
  intro C r
  refine build_succeeds_and_correct _ (A := a.succinctExponent) (delta := delta)
    (compiler_wrapper_size_bound a delta E G resources lambda s n o)
    (fun j base bound => ?_) (fun j base bound f tape key hpk => ?_) level C r
  · have hFE := compiler_level_resources a delta E G resources lambda s n o j base bound
    exact ⟨hFE.fits, hFE.correct, hFE.succinct⟩
  · exact (compiler_child_size_bound a delta E G resources lambda s n o j base bound f tape key hpk).2

/-- The named compiler is total and is correct under universal program correctness. -/
theorem compiler_total_and_correct (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o : ℕ) :
    let I := compilerInput a lambda s n o E G
    (∀ (C : BoundedCircuit s n o) (r : def_bits (I.coinWidth n)),
      ∃ result, def_compiler a lambda s n o E G C r = some result) ∧
    (Statements.thm_univ → IOCorrect (def_compiler_io a E G lambda s n o)) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  have hbuild := compiler_build_succeeds_and_correct a delta E G resources lambda s n o n (le_refl n)
  have hcap := compiler_evaluator_size a delta E G resources lambda s n o (le_refl n)
  have hcompile (C : BoundedCircuit s n o) (r : def_bits (I.coinWidth n)) :
      ∃ result, def_compiler a lambda s n o E G C r = some result ∧
        ((∀ i, 2 ≤ i → i ≤ n → (I.universal i).correct) →
          ∀ x, evalCircuit result.val x = evalCircuit C.val x) :=
    compile_succeeds_and_correct I hbuild hcap C r (compiler_source_size a lambda s n o C)
  refine ⟨fun C r => ?_, fun huniv C r x => ?_⟩
  · obtain ⟨result, h, _⟩ := hcompile C r
    exact ⟨result, h⟩
  · obtain ⟨result, h, hc⟩ := hcompile C r
    change evalCircuit ((def_compiler a lambda s n o E G C r).getD _).val x = _
    rw [h]
    exact hc (fun i _ level => (huniv.1 d.S i (d.levelOutput n o i)
      (compilerDimensions_sourceCap_pos a lambda n s o)
      (compiler_level_shape a lambda s n o i level)).1) x

/-- The base views are equal even when equivalent sources have different circuit descriptions. -/
theorem compiler_base_views_eq (a : CompilerScale) (E : FEFamily) (G : GenFamily)
    (lambda s n o : ℕ) (hn : n ≤ 1)
    (htotal : ∀ (C : BoundedCircuit s n o) (r : def_bits ((compilerInput a lambda s n o E G).coinWidth n)),
      ∃ result, def_compiler a lambda s n o E G C r = some result)
    (C₀ C₁ : BoundedCircuit s n o)
    (heq : ∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) :
    IOView (def_compiler_io a E G lambda s n o) C₀ =
      IOView (def_compiler_io a E G lambda s n o) C₁ := by
  let O := def_compiler_io a E G lambda s n o
  have hObfuscate (r : def_bits O.coins) : O.obfuscate C₀ r = O.obfuscate C₁ r := by
    have hEq : def_compiler a lambda s n o E G C₀ r = def_compiler a lambda s n o E G C₁ r :=
      compile_base_eq (compilerInput a lambda s n o E G) hn C₀ C₁ heq
        (compiler_source_size a lambda s n o) r
    obtain ⟨result, ht⟩ := htotal C₀ r
    change (def_compiler a lambda s n o E G C₀ r).getD _ =
      (def_compiler a lambda s n o E G C₁ r).getD _
    rw [← hEq, ht]
    rfl
  exact congrArg
    (fun f : def_bits O.coins → def_bits (codeLength O.outSize n o) => (uniformBits O.coins).map f)
    (funext fun r => congrArg def_code (hObfuscate r))

end Obfuscation

end
