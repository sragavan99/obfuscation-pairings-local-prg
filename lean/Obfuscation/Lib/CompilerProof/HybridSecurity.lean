module

public import Obfuscation.Lib.CompilerProof.CutGames
public import Obfuscation.Lib.CompilerProof.ChainEncoding

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

abbrev EmitTest {d : CompilerDimensions} (n o : ℕ) :=
  def_circuit (codeLength d.outputSize n o) 1

abbrev EmitCap {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) :=
  ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize

/-- For each primitive experiment, identify the circuit needed to rebuild the lower chain
and run the original observer. The challenge is the only varying input to that circuit.
The FE test needs agreement on transcripts with an issued public key. -/
structure LevelReductionTests {d : CompilerDimensions} {n o : ℕ} (I : Input d n o)
    (cap : EmitCap I) (D : EmitTest (d := d) n o) (gBudget fBudget : ℕ) : Prop where
  slot : ∀ i (within : i + 2 ≤ n) (suffix : ChainSuffix d n (i + 2)), suffix.Valid I →
    ∀ (bound : LevelWrapperBound I (i + 2)) (program : def_bits d.P)
      (coins : LevelDraw I (i + 2)) (r : def_bits (I.coinWidth (i + 1))),
      ∃ T : def_circuit (I.generator.wiringWidth + d.P) 1, circuitSize T ≤ gBudget ∧
        ∀ w, evalCircuit T w 0 = (exposeLevel I coins).observe bound program
          (fun key secret => I.observeChild cap D suffix within (childCircuit I (i + 1) key) secret r) w
  tape : ∀ i (within : i + 2 ≤ n) (suffix : ChainSuffix d n (i + 2)), suffix.Valid I →
    ∀ (bound : LevelWrapperBound I (i + 2)) (p₀ p₁ : def_bits d.P) (slots : PairedSlots I)
      (hole : def_bits (i + 2)) (side : Bool) (r : def_bits (I.coinWidth (i + 1)))
      (j : def_bits (I.feAt (i + 2)).joint.coins),
      ∃ T : def_circuit (punctureKeyWidth d.d I.generator.wiringWidth (i + 2) + d.R) 1,
        circuitSize T ≤ gBudget ∧
        PointTapeTest I.generator (I.feAt (i + 2)) (slots.function bound p₀ p₁) hole
          (slots.message hole side) (observePuncturedCut slots hole (fun child key =>
            I.observeChild cap D suffix within child key r)) j T
  fe : ∀ i (within : i + 2 ≤ n) (suffix : ChainSuffix d n (i + 2)), suffix.Valid I →
    ∀ (bound : LevelWrapperBound I (i + 2)) (p₀ p₁ : def_bits d.P) (slots : PairedSlots I)
      (hole : def_bits (i + 2)) (r : def_bits (I.coinWidth (i + 1)))
      (tape : TapeKey d.d I.generator.wiringWidth (i + 2)),
      let F := I.feAt (i + 2)
      let f := slots.function bound p₀ p₁
      ∃ T : def_circuit ((F.pkLen + F.keyLen) + F.ctLen) 1, circuitSize T ≤ fBudget ∧
        ∀ j ct, let issued := FEJoint F f j
          let w := bitsAppend (bitsAppend issued.1 issued.2) ct
          evalCircuit T w 0 = pointFEObserve I.generator F
            (observePuncturedCut slots hole (fun child key =>
              I.observeChild cap D suffix within child key r)) tape w

private theorem lower_game_of_equal {d : CompilerDimensions} {n o i : ℕ} {I : Input d n o}
    {eps : ℝ≥0}
    (cap : EmitCap I) (D : EmitTest (d := d) n o) (suffix : ChainSuffix d n (i + 2))
    (valid : suffix.Valid I) (within : i + 2 ≤ n) (fit : I.levelFits (i + 2))
    (advance : ∀ lower : ChainSuffix d n (i + 1), lower.Valid I →
      ∀ C₀ C₁ : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)),
        (∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) →
        Game.advantage (I.chainGame cap D lower C₀) (I.chainGame cap D lower C₁) ≤ eps)
    (left right : def_circuit (i + 1) (d.R + d.R))
    (sizeL : circuitSize left ≤ d.S) (sizeR : circuitSize right ≤ d.S)
    (same : ∀ x, evalCircuit left x = evalCircuit right x)
    (pk : def_bits d.R) (rawKey : def_bits (I.feAt (i + 2)).keyLen) :
    let padded := paddedSecret pk rawKey
    let r := uniformBits (I.coinWidth (i + 1))
    Game.advantage (r.map (I.observeChild cap D suffix within left padded))
      (r.map (I.observeChild cap D suffix within right padded)) ≤ eps := by
  dsimp only
  let padded := paddedSecret pk rawKey
  let hcast := Fin.cast (lowerOutput_eq d (o := o) (show i + 1 < n by omega))
  let C₀ : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)) :=
    ⟨left.comapOutputs hcast, (compiler_circuitSize_comapOutputs_cast _ _).trans_le sizeL⟩
  let C₁ : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)) :=
    ⟨right.comapOutputs hcast, (compiler_circuitSize_comapOutputs_cast _ _).trans_le sizeR⟩
  have eh (x) : evalCircuit C₀.val x = evalCircuit C₁.val x := by
    change evalCircuit (left.comapOutputs hcast) x = evalCircuit (right.comapOutputs hcast) x
    rw [eval_comapOutputs, eval_comapOutputs, same x]
  have h := advance (suffix.push within padded) (.push within fit pk rawKey valid) C₀ C₁ eh
  have map_eq (C : def_circuit (i + 1) (d.R + d.R)) (hC : circuitSize C ≤ d.S) :
      (uniformBits (I.coinWidth (i + 1))).map
          (I.observeChild cap D suffix within C padded) =
        I.chainGame cap D (suffix.push within padded)
          ⟨C.comapOutputs hcast, (compiler_circuitSize_comapOutputs_cast _ _).trans_le hC⟩ := by
    unfold Input.chainGame
    congr 1
    funext r
    exact I.observeChild_eq cap D suffix within C padded r hC
  rw [map_eq left sizeL, map_eq right sizeR]
  exact h

private theorem tape_hop_loss (d : CompilerDimensions) (i : ℕ) (positive : 1 ≤ d.R)
    (eps : ℝ≥0) :
    ((2 * i + d.R : ℕ) : ℝ≥0) * eps ≤
      ((i : ℝ≥0) + 1) * ((d.stepLoss : ℝ≥0) * eps) := by
  have q₁ : 2 ≤ d.stepLoss := by unfold CompilerDimensions.stepLoss; omega
  have q₂ : d.R ≤ d.stepLoss := by unfold CompilerDimensions.stepLoss; omega
  have h : 2 * i + d.R ≤ (i + 1) * d.stepLoss := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 i]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ q₁) q₂
  rw [← mul_assoc, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul]
  gcongr

end Obfuscation.Compiler

namespace Obfuscation

open Compiler Cslib.Crypto
open scoped NNReal

/-- The concrete compiler hybrid with its three postprocessing circuit obligations explicit.
All well-formed suffixes are carried through the recursion. -/
theorem compiler_chain_security (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o : ℕ)
    (huniv : Statements.thm_univ) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ (_shape : ∀ i, 2 ≤ i → i ≤ n → i + d.levelOutput n o i ≤ d.S)
      (cap : EmitCap I) (D : EmitTest (d := d) n o) (gBudget fBudget : ℕ) (epsF epsG : ℝ≥0),
      (def_indist (gBudget + (3 * I.generator.wiringWidth + 19 * d.P)) ((d.P : ℝ≥0) * epsG)
        (realExpansion I.generator d.P) (uniformExpansion I.generator d.P)) →
      (∀ i, 2 ≤ i → i ≤ n → ∀ hole : def_bits i,
        def_indist gBudget (((2 * i + d.R : ℕ) : ℝ≥0) * epsG)
          (realPointTape I.generator hole d.R) (uniformPointTape I.generator hole d.R)) →
      (∀ i, 2 ≤ i → i ≤ n → FESelective (I.feAt i) fBudget epsF) →
      LevelReductionTests I cap D gBudget fBudget →
      ∀ i (_within : i ≤ n) (suffix : ChainSuffix d n i), suffix.Valid I →
        ∀ C₀ C₁ : BoundedCircuit d.S i (d.levelOutput n o i),
          (∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) →
          Game.advantage (I.chainGame cap D suffix C₀) (I.chainGame cap D suffix C₁) ≤
            Statements.compilerGap d i epsF epsG := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  intro shape cap D gBudget fBudget epsF epsG hExp hPuncture hFE tests i
  induction i with
  | zero =>
    intro within suffix valid C₀ C₁ same
    have equal := I.chainGame_base_eq cap D suffix C₀ C₁ (by decide) same
    change Game.advantage (I.chainGame cap D suffix C₀) (I.chainGame cap D suffix C₁) ≤ _
    rw [equal]
    simp
  | succ m ih =>
    cases m with
    | zero =>
      intro within suffix valid C₀ C₁ same
      have equal := I.chainGame_base_eq cap D suffix C₀ C₁ (by decide) same
      change Game.advantage (I.chainGame cap D suffix C₀) (I.chainGame cap D suffix C₁) ≤ _
      rw [equal]
      simp
    | succ i =>
      intro within suffix valid C₀ C₁ same
      let bound := compiler_wrapper_size_bound a delta E G resources lambda s n o (i + 2)
        (by omega) within
      let level := compiler_level_resources a delta E G resources lambda s n o (i + 2)
        (by omega) within
      have fit : I.levelFits (i + 2) := level.fits
      let U := I.universal (i + 2)
      have hc : U.correct :=
        (huniv.1 d.S (i + 2) (d.levelOutput n o (i + 2))
          (compilerDimensions_sourceCap_pos a lambda n s o)
          (shape (i + 2) (by omega) within)).1
      let p₀ := U.program C₀
      let p₁ := U.program C₁
      let lower := uniformBits (I.coinWidth (i + 1))
      let consume := I.observeChild cap D suffix within
      let observe := fun child key => lower.map (consume child key)
      let holes := cutAddress (i + 2)
      let before := fun j : Fin (2 ^ (i + 2)) =>
        puncturedCutGame bound p₀ p₁ (holes.symm j) false observe
      let after := fun j : Fin (2 ^ (i + 2)) =>
        puncturedCutGame bound p₀ p₁ (holes.symm j) true observe
      have adjacent (j : Fin (2 ^ (i + 2))) (side : Bool) :
          Game.advantage (cutGame bound p₀ p₁ (j.val + if side then 1 else 0) observe)
            (puncturedCutGame bound p₀ p₁ (holes.symm j) side observe) ≤
          Statements.compilerGap d (i + 1) epsF epsG := by
        unfold cutGame puncturedCutGame
        apply advantage_bind_le
        intro coins
        let slots := PairedSlots.ofLevel I coins
        let f := slots.function bound p₀ p₁
        let issued := FEJoint (I.feAt (i + 2)) f coins.jointTape
        let tape := coins.ordinaryTape
        let hole := holes.symm j
        let keys := slots.key tape issued.1
        let pkeys := slots.key (tape.puncture I.generator hole rfl) issued.1
        let padded : def_bits d.secretWidth := paddedSecret (d := d) (resize issued.1) issued.2
        let ct := penc I (keys side) hole
        let ordinary := cutChildCircuit I (i + 1) (keys false) (keys true)
          (j.val + if side then 1 else 0)
        let punctured := puncturedCutChildCircuit I (i + 1) (pkeys false) (pkeys true) hole ct
        change Game.advantage (observe ordinary padded) (observe punctured padded) ≤ _
        have pk (b : Bool) : resize (keys b).publicKey = issued.1 :=
          resize_resize_of_le fit.1 issued.1
        have pkP (b : Bool) : resize (pkeys b).publicKey = issued.1 := pk b
        have fitsLeft := compiler_cut_child_sizes a delta E G resources lambda s n o (i + 1)
          (by omega) within f coins.jointTape (keys false) (keys true) (pk false) (pk true)
        have fitsRight := compiler_cut_child_sizes a delta E G resources lambda s n o (i + 1)
          (by omega) within f coins.jointTape (pkeys false) (pkeys true) (pkP false) (pkP true)
        have away (b : Bool) (x : def_bits (i + 2)) (diff : x ≠ hole) :
            evalCircuit (compilePEnc I (pkeys b)) x = evalCircuit (compilePEnc I (keys b)) x :=
          eval_compilePEnc_puncture_away I (keys b) coins.root
            (fun j => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings j)) rfl hole x diff
        have pointPayload : evalCircuit (compilePEnc I (keys side)) hole = ct := by
          apply eval_compilePEnc_eq
          rw [pk side]
          exact (level.succinct.2.2.2.2.2 f coins.jointTape).2
        have hSome : (cutAddress (i + 2) hole).val = j.val :=
          congrArg Fin.val (holes.apply_symm_apply j)
        have compare (x : def_bits (i + 1)) : evalCircuit ordinary x = evalCircuit punctured x := by
          have h := eval_cutChildCircuit_eq_punctured I (i + 1)
            (keys false) (keys true) (pkeys false) (pkeys true) hole side (away false) (away true) x
          have lookup : (if side then keys true else keys false) = keys side := by
            cases side <;> rfl
          rw [hSome, lookup, pointPayload] at h
          exact h
        exact lower_game_of_equal cap D suffix valid within fit (ih (by omega)) ordinary punctured
          (fitsLeft.1 _) (fitsRight.2 hole ct) compare _ issued.2
      refine advantage_level_cuts d i epsF epsG _ _ (fun cut => cutGame bound p₀ p₁ cut observe)
        before after ?_ ?_ ?_ ?_ ?_
      · rw [I.chainGame_eq_endpoint cap D suffix within C₀ bound fit,
          cutGame_zero bound p₀ p₁ lower consume]
        apply advantage_bind_le
        intro r
        have h := exposedLevel_switch I bound p₀ p₀ p₁
          (fun key secret => consume (childCircuit I (i + 1) key) secret r)
          ((d.P : ℝ≥0) * epsG) hExp (fun coins => tests.slot i within suffix valid bound p₀ coins r)
        have scale : (d.P : ℝ≥0) ≤ (d.stepLoss : ℝ≥0) := by
          exact_mod_cast (show d.P ≤ d.stepLoss by unfold CompilerDimensions.stepLoss; omega)
        exact h.trans (by gcongr)
      · rw [cutGame_end bound p₀ p₁ lower consume,
          I.chainGame_eq_endpoint cap D suffix within C₁ bound fit]
        apply advantage_bind_le
        intro r
        have h := exposedLevel_switch I bound p₁ p₀ p₁
          (fun key secret => consume (childCircuit I (i + 1) key) secret r)
          ((d.P : ℝ≥0) * epsG) hExp (fun coins => tests.slot i within suffix valid bound p₁ coins r)
        have scale : (d.P : ℝ≥0) ≤ (d.stepLoss : ℝ≥0) := by
          exact_mod_cast (show d.P ≤ d.stepLoss by unfold CompilerDimensions.stepLoss; omega)
        exact h.trans (by gcongr)
      · intro j
        simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using adjacent j false
      · intro j
        rw [Game.advantage_comm]
        simpa only [ite_true] using adjacent j true
      · intro j
        let hole := holes.symm j
        change Game.advantage (puncturedCutGame bound p₀ p₁ hole false observe)
          (puncturedCutGame bound p₀ p₁ hole true observe) ≤ _
        rw [puncturedCutGame_factor bound p₀ p₁ hole false fit.1 lower consume,
          puncturedCutGame_factor bound p₀ p₁ hole true fit.1 lower consume]
        apply advantage_bind_le
        intro slots
        apply advantage_bind_le
        intro r
        let observer := observePuncturedCut slots hole (fun child key => consume child key r)
        have h := puncturedPoint_switch I.generator (I.feAt (i + 2))
          (slots.function bound p₀ p₁) hole (slots.message hole false) (slots.message hole true)
          (slots.same_image bound C₀ C₁ hole hc same) observer fit.2.2.1 epsF
          (((2 * (i + 2) + d.R : ℕ) : ℝ≥0) * epsG)
          (hPuncture (i + 2) (by omega) within hole) (hFE (i + 2) (by omega) within)
          (fun message selection j => by
            rcases selection with eq | eq
            · rw [eq]
              exact tests.tape i within suffix valid bound p₀ p₁ slots hole false r j
            · rw [eq]
              exact tests.tape i within suffix valid bound p₀ p₁ slots hole true r j)
          (fun tape => tests.fe i within suffix valid bound p₀ p₁ slots hole r tape)
        have hg := tape_hop_loss d (i + 2) (compiler_ciphertext_pos a lambda s n o) epsG
        have sum := add_le_add (add_le_add hg (le_refl epsF)) hg
        refine h.trans (sum.trans ?_)
        push_cast
        ring_nf
        rfl

end Obfuscation

end
