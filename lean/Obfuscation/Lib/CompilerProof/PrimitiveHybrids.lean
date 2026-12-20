module

public import Obfuscation.Lib.CompilerProof.LevelEvaluation
public import Obfuscation.Lib.CompilerProof.SizeCircuits
public import Obfuscation.Lib.CompilerPuncture
public import Obfuscation.Proofs.lem_post
import CslibFrontier.Tactic.PMFSwap

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

theorem advantage_bind_le {α : Type} (Z : PMF α) (X Y : α → Game) (eps : ℝ≥0)
    (h : ∀ z, Game.advantage (X z) (Y z) ≤ eps) :
    Game.advantage (Z.bind X) (Z.bind Y) ≤ eps :=
  Game.advantage_bind_le_of_support Z X Y (fun z _ => h z)

/-- Applying a fixed computation to one additional finite sample is a shared mixture. -/
theorem advantage_map_mixture {α β : Type} (Z : PMF α) (X Y : α → PMF β)
    (observe : α → β → Bool) (eps : ℝ≥0)
    (h : ∀ z, Game.advantage ((X z).map (observe z)) ((Y z).map (observe z)) ≤ eps) :
    Game.advantage (Z.bind fun z => (X z).map (observe z))
      (Z.bind fun z => (Y z).map (observe z)) ≤ eps :=
  advantage_bind_le Z _ _ eps h

theorem indist_size_mono {m t u : ℕ} {eps : ℝ≥0} {X Y : BitLaw m}
    (le : t ≤ u) (h : def_indist u eps X Y) : def_indist t eps X Y :=
  fun D hD => h D (hD.trans le)

theorem uniformBits_resize {m n : ℕ} (le : n ≤ m) :
    (uniformBits m).map (resize (out := n)) = uniformBits n := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← uniformBits_append_expansion n l, PMF.map_bind]
  have hprefix (x : def_bits n) (y : def_bits l) : resize (out := n) (bitsAppend x y) = x := by
    funext j
    have hj : j.val < n + l := j.isLt.trans_le (Nat.le_add_right _ _)
    simp only [resize, hj, dite_true]
    exact Fin.append_left x y j
  simp only [PMF.map_comp, Function.comp_def, hprefix]
  simp only [PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure]

/-- A single draw for one public-wiring expansion. -/
def expansionView {k : ℕ} (G : def_gen k) (out : ℕ)
    (law : def_bits G.wiringWidth → BitLaw out) : BitLaw (G.wiringWidth + out) :=
  (uniformBits G.sampleWiring.coins).bind fun r =>
    let wiring := G.sampleWiring.run Fin.elim0 r
    (law wiring).map (bitsAppend wiring)

def realExpansion {k : ℕ} (G : def_gen k) (P : ℕ) : BitLaw (G.wiringWidth + P) :=
  expansionView G P (fun wiring => (uniformBits k).map (expand G wiring P))

def uniformExpansion {k : ℕ} (G : def_gen k) (P : ℕ) : BitLaw (G.wiringWidth + P) :=
  expansionView G P (fun _ => uniformBits P)

def xorWord {P : ℕ} (program pad : def_bits P) : def_bits P :=
  fun j => program j ^^ pad j

private theorem xorWord_uniform {P : ℕ} (program : def_bits P) :
    (uniformBits P).map (xorWord program) = uniformBits P := by
  have involution : Function.Involutive (xorWord program) := by
    intro pad
    funext j
    simp [xorWord]
  let e : def_bits P ≃ def_bits P := ⟨xorWord program, xorWord program, involution, involution⟩
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

/-- An encoded program slot retains both the sampled public wiring and the ciphertext. -/
def programSlotView {k P : ℕ} (G : def_gen k) (program : def_bits P) :
    BitLaw (G.wiringWidth + P) :=
  expansionView G P (fun wiring =>
    (uniformBits k).map (fun root => xorWord program (expand G wiring P root)))

private def xorSlotCircuit {w P : ℕ} (program : def_bits P) : def_circuit (w + P) (w + P) :=
  keepWiring ((xorCircuit P).comp ((literal program).append (inputs w (by omega))))

private theorem eval_xorSlotCircuit {w P : ℕ} (program : def_bits P) (wiring : def_bits w)
    (pad : def_bits P) :
    evalCircuit (xorSlotCircuit program) (bitsAppend wiring pad) =
      bitsAppend wiring (xorWord program pad) := by
  unfold xorSlotCircuit
  rw [eval_keepWiring, eval_comp, eval_append, eval_literal]
  have h : evalCircuit (inputs w (by omega) : def_circuit (w + P) P)
      (bitsAppend wiring pad) = pad :=
    funext (Fin.append_right wiring pad)
  rw [h, eval_xorCircuit_append]
  rfl

private theorem xorSlotCircuit_size {w P : ℕ} (program : def_bits P) :
    circuitSize (xorSlotCircuit (w := w) program) ≤ 3 * w + 19 * P := by
  have hx : circuitGateCost (xorCircuit P) ≤ 15 * P := by
    rw [xorCircuit, circuitGateCost_pi]
    have perBit (j : Fin P) :
        circuitGateCost
          (((Formula.input (σ := Boolean.signature) (Fin.castAdd P j)).xor
            (Formula.input (Fin.natAdd P j))).toCircuit) ≤ 15 := by
      have sz := circuitSize_le_of_gateCount
        (((Formula.input (σ := Boolean.signature) (Fin.castAdd P j)).xor
          (Formula.input (Fin.natAdd P j))).toCircuit) (g := 5) (by simp)
      rwa [circuitSize_eq_ports_add_gateCost, Nat.add_le_add_iff_left] at sz
    simpa [Nat.mul_comm P 15] using Finset.sum_le_sum
      (fun j (_ : j ∈ Finset.univ) => perBit j)
  rw [circuitSize_eq_ports_add_gateCost]
  simp only [xorSlotCircuit, circuitGateCost_keepWiring, circuitGateCost_comp,
    circuitGateCost_append, gateCost_literal, gateCost_inputs, Nat.add_zero]
  omega

private theorem xorSlot_real {k P : ℕ} (G : def_gen k) (program : def_bits P) :
    (realExpansion G P).map (evalCircuit (xorSlotCircuit program)) = programSlotView G program := by
  simp only [realExpansion, expansionView, programSlotView, PMF.map_bind, PMF.map_comp,
    Function.comp_def, eval_xorSlotCircuit]

private theorem xorSlot_ideal {k P : ℕ} (G : def_gen k) (program : def_bits P) :
    (uniformExpansion G P).map (evalCircuit (xorSlotCircuit program)) = uniformExpansion G P := by
  simp only [uniformExpansion, expansionView, PMF.map_bind, PMF.map_comp, Function.comp_def,
    eval_xorSlotCircuit]
  congr 1
  funext r
  change (uniformBits P).map (bitsAppend (G.sampleWiring.run Fin.elim0 r) ∘ xorWord program) = _
  rw [← PMF.map_comp]
  rw [xorWord_uniform]

private theorem slot_to_uniform {k P t : ℕ} (G : def_gen k) (program : def_bits P)
    (eps : ℝ≥0)
    (hexp : def_indist (t + (3 * G.wiringWidth + 19 * P)) eps
      (realExpansion G P) (uniformExpansion G P)) :
    def_indist t eps (programSlotView G program) (uniformExpansion G P) := by
  have h := lem_post (xorSlotCircuit program) (xorSlotCircuit_size program) hexp
  rwa [xorSlot_real, xorSlot_ideal] at h

/-- The unexposed program changes through a common uniform ciphertext while preserving the
public wiring distribution. The test sees the ciphertext and the same wiring field in each law. -/
theorem programSlot_switch {k P t : ℕ} (G : def_gen k) (program₀ program₁ : def_bits P)
    (eps : ℝ≥0)
    (hexp : def_indist (t + (3 * G.wiringWidth + 19 * P)) eps
      (realExpansion G P) (uniformExpansion G P)) :
    def_indist t (2 * eps) (programSlotView G program₀) (programSlotView G program₁) := by
  intro D hD
  have h₀ := slot_to_uniform G program₀ eps hexp D hD
  have h₁ := slot_to_uniform G program₁ eps hexp D hD
  unfold def_adv at h₀ h₁ ⊢
  rw [two_mul]
  exact (Game.advantage_triangle _ (testGame D (uniformExpansion G P)) _).trans
    (add_le_add h₀ (by rwa [Game.advantage_comm]))

/-- Read the sample supplied by the generator reduction as a program slot. -/
def decodeProgramSlot {w P : ℕ} (word : def_bits (w + P)) : ProgramSlot w P :=
  ⟨bitsLeft word, bitsRight word⟩

theorem programSlotView_decode {k P : ℕ} (G : def_gen k) (program : def_bits P) :
    (programSlotView G program).map decodeProgramSlot =
      (uniformBits G.sampleWiring.coins).bind fun r =>
        (uniformBits k).map fun seed =>
          ProgramSlot.make G (G.sampleWiring.run Fin.elim0 r) seed program := by
  simp only [programSlotView, expansionView, PMF.map_bind, PMF.map_comp, Function.comp_def,
    decodeProgramSlot, left_append, right_append, ProgramSlot.make]
  rfl

/-- The observer of the punctured child can use the jointly issued keys, the punctured tape
and the ciphertext at the hole. -/
abbrev PointObserver {k i mu N tau o : ℕ} (G : def_gen k) (E : def_fe_1key mu N tau o) :=
  def_bits E.pkLen → def_bits E.keyLen → TapeKey k G.wiringWidth i → def_bits E.ctLen → Bool

/-- Interpret the punctured-key encoding and tape from the generator comparison. -/
def pointTapeObserve {k i mu N tau o R : ℕ} (G : def_gen k) (E : def_fe_1key mu N tau o)
    (f : BoundedCircuit tau N o) (message : def_bits N) (observe : PointObserver (i := i) G E)
    (j : def_bits E.joint.coins) (word : def_bits (punctureKeyWidth k G.wiringWidth i + R)) :
    Bool :=
  let tape : TapeKey k G.wiringWidth i := TapeKey.decode (bitsLeft word)
  let issued := FEJoint E f j
  let random : def_bits E.enc.coins := resize (bitsRight word)
  observe issued.1 issued.2 tape (FEEnc E issued.1 message random)

/-- Interpret the selective FE transcript at a fixed punctured key. -/
def pointFEObserve {k i mu N tau o : ℕ} (G : def_gen k) (E : def_fe_1key mu N tau o)
    (observe : PointObserver (i := i) G E) (key : TapeKey k G.wiringWidth i)
    (word : def_bits ((E.pkLen + E.keyLen) + E.ctLen)) : Bool :=
  observe (bitsLeft (bitsLeft word)) (bitsRight (bitsLeft word)) key (bitsRight word)

def realPointTape {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ) :
    BitLaw (punctureKeyWidth k G.wiringWidth i + R) :=
  puncturedTapeView G hole R (fun ordinary => PMF.pure (evalCircuit (ordinary.circuit G R) hole))

def uniformPointTape {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ) :
    BitLaw (punctureKeyWidth k G.wiringWidth i + R) :=
  puncturedTapeView G hole R (fun _ => uniformBits R)

/-- The real or uniform tape is delivered together with the punctured key. -/
def pointGame {k i mu N tau o R : ℕ} (G : def_gen k) (E : def_fe_1key mu N tau o)
    (f : BoundedCircuit tau N o) (message : def_bits N) (observe : PointObserver (i := i) G E)
    (tapes : BitLaw (punctureKeyWidth k G.wiringWidth i + R)) : Game :=
  (uniformBits E.joint.coins).bind fun j =>
    tapes.map (pointTapeObserve G E f message observe j)

/-- A test need only implement the tape observer on the encoding of a real punctured key.
Both tape laws retain exactly that key distribution. -/
def PointTapeTest {k i mu N tau o R : ℕ} (G : def_gen k) (E : def_fe_1key mu N tau o)
    (f : BoundedCircuit tau N o) (hole : def_bits i) (message : def_bits N)
    (observe : PointObserver (i := i) G E) (j : def_bits E.joint.coins)
    (D : def_circuit (punctureKeyWidth k G.wiringWidth i + R) 1) : Prop :=
  ∀ (coins : def_bits ((i + 1) * G.sampleWiring.coins)) (root : def_bits k) (tape : def_bits R),
    let wirings := fun depth : Fin (i + 1) =>
      G.sampleWiring.run Fin.elim0 (Cslib.BitString.block coins depth)
    let ordinary := TapeKey.regular root wirings
    let word := bitsAppend (ordinary.puncture G hole rfl).encode tape
    evalCircuit D word 0 = pointTapeObserve G E f message observe j word

theorem realPoint_uniform {k i mu N tau o R t : ℕ} (G : def_gen k)
    (E : def_fe_1key mu N tau o) (f : BoundedCircuit tau N o) (hole : def_bits i)
    (message : def_bits N) (observe : PointObserver (i := i) G E) (eps : ℝ≥0)
    (secure : def_indist t eps (realPointTape G hole R) (uniformPointTape G hole R))
    (tests : ∀ j : def_bits E.joint.coins,
      ∃ D : def_circuit (punctureKeyWidth k G.wiringWidth i + R) 1, circuitSize D ≤ t ∧
        PointTapeTest G E f hole message observe j D) :
    Game.advantage (pointGame G E f message observe (realPointTape G hole R))
      (pointGame G E f message observe (uniformPointTape G hole R)) ≤ eps := by
  unfold pointGame
  apply advantage_bind_le _ _ _ eps
  intro j
  obtain ⟨D, size, agreement⟩ := tests j
  have compare (law : TapeKey k G.wiringWidth i → BitLaw R) :
      (puncturedTapeView G hole R law).map (pointTapeObserve G E f message observe j) =
        testGame D (puncturedTapeView G hole R law) := by
    simp only [puncturedTapeView, testGame, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1
    funext coins
    congr 1
    funext root
    congr 1
    funext r
    exact (agreement coins root r).symm
  change Game.advantage ((puncturedTapeView G hole R _).map _)
    ((puncturedTapeView G hole R _).map _) ≤ _
  rw [compare, compare]
  exact secure D size

/-- The punctured key in both primitive comparisons comes from the same ordinary sampler. -/
def pointKeyLaw {k i : ℕ} (G : def_gen k) (hole : def_bits i) :
    PMF (TapeKey k G.wiringWidth i) :=
  (uniformBits ((i + 1) * G.sampleWiring.coins)).bind fun coins =>
    let wirings := fun j : Fin (i + 1) => G.sampleWiring.run Fin.elim0 (Cslib.BitString.block coins j)
    (uniformBits k).map fun root => (TapeKey.regular root wirings).puncture G hole rfl

theorem pointGame_real_eq {k i mu N tau o : ℕ} (G : def_gen k) (E : def_fe_1key mu N tau o)
    (f : BoundedCircuit tau N o) (hole : def_bits i) (R : ℕ)
    (message : def_bits N) (observe : PointObserver (i := i) G E) :
    pointGame G E f message observe (realPointTape G hole R) =
      (uniformBits ((i + 1) * G.sampleWiring.coins)).bind fun coins =>
        let wirings := fun j : Fin (i + 1) =>
          G.sampleWiring.run Fin.elim0 (Cslib.BitString.block coins j)
        (uniformBits k).bind fun root =>
          let ordinary := TapeKey.regular root wirings
          let punctured := ordinary.puncture G hole rfl
          let tape := resize (evalCircuit (ordinary.circuit G R) hole)
          (uniformBits E.joint.coins).map fun j =>
            let issued := FEJoint E f j
            observe issued.1 issued.2 punctured (FEEnc E issued.1 message tape) := by
  simp only [pointGame, realPointTape, puncturedTapeView, PMF.map_bind, pointTapeObserve,
    left_append, right_append, TapeKey.decode_encode, PMF.pure_map]
  simp only [PMF.map]
  pmf_swap

theorem pointGame_ideal_eq {k i mu N tau o : ℕ} (G : def_gen k) (E : def_fe_1key mu N tau o)
    (f : BoundedCircuit tau N o) (hole : def_bits i) (R : ℕ) (fit : E.enc.coins ≤ R)
    (message : def_bits N) (observe : PointObserver (i := i) G E) :
    pointGame G E f message observe (uniformPointTape G hole R) =
      (pointKeyLaw G hole).bind fun key =>
        (FEView E f message).map (pointFEObserve G E observe key) := by
  simp only [pointGame, uniformPointTape, puncturedTapeView, pointKeyLaw, FEView, PMF.map_bind,
    PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, pointTapeObserve, pointFEObserve,
    left_append, right_append, TapeKey.decode_encode]
  have tapeLaw (g : def_bits E.enc.coins → Bool) :
      (uniformBits R).map (fun word => g (resize word)) = (uniformBits E.enc.coins).map g := by
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map g) (uniformBits_resize fit)
  pmf_swap
  rename_i coins root j
  let tape := (TapeKey.regular root (fun depth =>
    G.sampleWiring.run Fin.elim0 (Cslib.BitString.block coins depth))).puncture G hole rfl
  let issued := FEJoint E f j
  exact tapeLaw (fun random => observe issued.1 issued.2 tape (FEEnc E issued.1 message random))

/-- Two generator comparisons expose a uniform challenge tape on each side. Conditioned
on the punctured key, exactly one selective FE comparison changes the message. -/
theorem puncturedPoint_switch {k i mu N tau o R tGen tFE : ℕ} (G : def_gen k)
    (E : def_fe_1key mu N tau o) (f : BoundedCircuit tau N o) (hole : def_bits i)
    (message₀ message₁ : def_bits N) (same : evalCircuit f.val message₀ = evalCircuit f.val message₁)
    (observe : PointObserver (i := i) G E) (fit : E.enc.coins ≤ R) (epsF epsG : ℝ≥0)
    (secureGen : def_indist tGen epsG (realPointTape G hole R) (uniformPointTape G hole R))
    (secureFE : FESelective E tFE epsF)
    (testGen : ∀ (message : def_bits N), (message = message₀ ∨ message = message₁) →
      ∀ j : def_bits E.joint.coins,
        ∃ D : def_circuit (punctureKeyWidth k G.wiringWidth i + R) 1, circuitSize D ≤ tGen ∧
          PointTapeTest G E f hole message observe j D)
    (testFE : ∀ key : TapeKey k G.wiringWidth i,
      ∃ D : def_circuit ((E.pkLen + E.keyLen) + E.ctLen) 1, circuitSize D ≤ tFE ∧
        ∀ j ct, let issued := FEJoint E f j
          let w := bitsAppend (bitsAppend issued.1 issued.2) ct
          evalCircuit D w 0 = pointFEObserve G E observe key w) :
    Game.advantage (pointGame G E f message₀ observe (realPointTape G hole R))
      (pointGame G E f message₁ observe (realPointTape G hole R)) ≤ epsG + epsF + epsG := by
  have h₀ := realPoint_uniform G E f hole message₀ observe epsG secureGen
    (testGen message₀ (Or.inl rfl))
  have h₁ := realPoint_uniform G E f hole message₁ observe epsG secureGen
    (testGen message₁ (Or.inr rfl))
  have hFE : Game.advantage (pointGame G E f message₀ observe (uniformPointTape G hole R))
      (pointGame G E f message₁ observe (uniformPointTape G hole R)) ≤ epsF := by
    rw [pointGame_ideal_eq G E f hole R fit, pointGame_ideal_eq G E f hole R fit]
    apply advantage_bind_le _ _ _ epsF
    intro key
    obtain ⟨D, size, agreement⟩ := testFE key
    have view_eq (message : def_bits N) :
        (FEView E f message).map (pointFEObserve G E observe key) =
          testGame D (FEView E f message) := by
      unfold FEView testGame
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1
      funext j
      congr 1
      funext r
      exact (agreement j (FEEnc E (FEJoint E f j).1 message r)).symm
    rw [view_eq, view_eq]
    exact secureFE f message₀ message₁ same D size
  have hreverse : Game.advantage (pointGame G E f message₁ observe (uniformPointTape G hole R))
      (pointGame G E f message₁ observe (realPointTape G hole R)) ≤ epsG := by
    rwa [Game.advantage_comm]
  have triangle := Game.advantage_triangle
    (pointGame G E f message₀ observe (realPointTape G hole R))
    (pointGame G E f message₁ observe (uniformPointTape G hole R))
    (pointGame G E f message₁ observe (realPointTape G hole R))
  exact triangle.trans (add_le_add ((Game.advantage_triangle _
    (pointGame G E f message₀ observe (uniformPointTape G hole R)) _).trans (add_le_add h₀ hFE)) hreverse)

end Obfuscation.Compiler

end
