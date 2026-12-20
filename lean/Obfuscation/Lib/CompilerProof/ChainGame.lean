module

public import Obfuscation.Lib.CompilerProof.BuildCorrectness
public import Obfuscation.Lib.CompilerProof.HybridCount
public import Obfuscation.Lib.CompilerExpansionCircuits

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

/-- The padded functional keys of levels above the current recursive call. -/
inductive ChainSuffix (d : CompilerDimensions) (n : ℕ) : ℕ → Type
  | top : ChainSuffix d n n
  | push {i : ℕ} (within : i + 2 ≤ n) (key : def_bits d.secretWidth)
      (above : ChainSuffix d n (i + 2)) : ChainSuffix d n (i + 1)

def ChainSuffix.finish {d : CompilerDimensions} {n o i : ℕ}
    (suffix : ChainSuffix d n i) (chain : Chain d n o i) : Chain d n o n :=
  match suffix with
  | .top => chain
  | .push within key above => above.finish (.next within chain key)

def Input.emit {d : CompilerDimensions} {n o : ℕ} (I : Input d n o)
    (chain : Chain d n o n) : def_circuit n o :=
  (I.evaluator chain).comapOutputs (Fin.cast (by simp [CompilerDimensions.levelOutput]))

/-- Tests at a recursive call apply the original test to the encoded circuit after adjoining
the fixed suffix. The default matters only on invalid processing inputs. -/
def Input.testChain {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n i) :
    Option (Chain d n o i) → Bool
  | none => false
  | some lower =>
    let full := suffix.finish lower
    evalCircuit D (def_code ⟨I.emit full, cap full⟩) 0

theorem Input.testChain_push {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n (i + 2))
    (within : i + 2 ≤ n) (key : def_bits d.secretWidth) (lower : Option (Chain d n o (i + 1))) :
    I.testChain cap D (suffix.push within key) lower =
      I.testChain cap D suffix (lower.map (fun chain => Chain.next within chain key)) := by
  cases lower <;> rfl

/-- The game with a fixed suffix and the uniform tape for the remaining calls. -/
def Input.chainGame {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n i)
    (C : BoundedCircuit d.S i (d.levelOutput n o i)) : Game :=
  (uniformBits (I.coinWidth i)).map fun r => I.testChain cap D suffix (I.build i C r)

theorem Input.chainGame_base_eq {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (suffix : ChainSuffix d n i)
    (C₀ C₁ : BoundedCircuit d.S i (d.levelOutput n o i)) (hi : i ≤ 1)
    (same : ∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) :
    I.chainGame cap D suffix C₀ = I.chainGame cap D suffix C₁ := by
  unfold Input.chainGame
  congr 1
  funext r
  rw [build_base_eq I hi C₀ C₁ same]

theorem Input.chainGame_top_eq {d : CompilerDimensions} {s n o : ℕ} (I : Input d n o)
    (cap : ∀ chain, circuitSize (I.emit chain) ≤ d.outputSize)
    (D : def_circuit (codeLength d.outputSize n o) 1) (C : BoundedCircuit s n o)
    (hSource : circuitSize (C.val.comapOutputs
      (Fin.cast (by simp [CompilerDimensions.levelOutput]) :
        Fin (d.levelOutput n o n) → Fin o)) ≤ d.S)
    (totalBuild : ∀ r, ∃ chain, I.build n ⟨C.val.comapOutputs (Fin.cast
      (by simp [CompilerDimensions.levelOutput])), hSource⟩ r = some chain)
    (fallback : BoundedCircuit d.outputSize n o) :
    I.chainGame cap D .top ⟨C.val.comapOutputs (Fin.cast
      (by simp [CompilerDimensions.levelOutput])), hSource⟩ =
      (uniformBits (I.coinWidth n)).map fun r =>
        evalCircuit D (def_code ((I.compile C r).getD fallback)) 0 := by
  unfold Input.chainGame
  congr 1
  funext r
  obtain ⟨chain, hBuild⟩ := totalBuild r
  rw [hBuild]
  unfold Input.compile
  rw [dite_eq_left hSource]
  erw [hBuild]
  change evalCircuit D (def_code (⟨I.emit chain, cap chain⟩ : BoundedCircuit d.outputSize n o)) 0 =
    evalCircuit D (def_code ((if hr : circuitSize (I.emit chain) ≤ d.outputSize then
      (some ⟨I.emit chain, hr⟩ : Option (BoundedCircuit d.outputSize n o)) else none).getD
      fallback)) 0
  rw [dite_eq_left (cap chain)]
  rfl

theorem advantage_cut_chain (X : ℕ → Game) (count : ℕ) (eps : ℝ≥0)
    (step : ∀ j < count, Game.advantage (X j) (X (j + 1)) ≤ eps) :
    Game.advantage (X 0) (X count) ≤ (count : ℝ≥0) * eps := by
  induction count with
  | zero => simp
  | succ j ih =>
    have first := ih (fun l hl => step l (Nat.lt_succ_of_lt hl))
    have last := step j (Nat.lt_succ_self _)
    simpa only [Nat.cast_succ, add_mul, one_mul] using
      (Game.advantage_triangle (X 0) (X j) (X (j + 1))).trans (add_le_add first last)

theorem advantage_cut_step {a x y b : Game} {eps₀ eps₁ eps₂ : ℝ≥0}
    (first : Game.advantage a x ≤ eps₀) (middle : Game.advantage x y ≤ eps₁)
    (last : Game.advantage y b ≤ eps₂) :
    Game.advantage a b ≤ eps₀ + eps₁ + eps₂ :=
  (Game.advantage_triangle a y b).trans
    (add_le_add ((Game.advantage_triangle a x y).trans (add_le_add first middle)) last)

/-- Each level uses two endpoint switches and one finite chain of cuts. -/
theorem advantage_level_cuts (d : CompilerDimensions) (i : ℕ) (epsF epsG : ℝ≥0)
    (left right : Game) (cut : ℕ → Game) (before after : Fin (2 ^ (i + 2)) → Game)
    (atLeft : Game.advantage left (cut 0) ≤ 2 * ((d.stepLoss : ℝ≥0) * epsG))
    (atRight : Game.advantage (cut (2 ^ (i + 2))) right ≤ 2 * ((d.stepLoss : ℝ≥0) * epsG))
    (stepLeft : ∀ j, Game.advantage (cut j.val) (before j) ≤ Statements.compilerGap d (i + 1) epsF epsG)
    (stepRight : ∀ j, Game.advantage (after j) (cut (j.val + 1)) ≤
      Statements.compilerGap d (i + 1) epsF epsG)
    (point : ∀ j, Game.advantage (before j) (after j) ≤
      (2 * ((i : ℝ≥0) + 2) + 2) * ((d.stepLoss : ℝ≥0) * epsG) + epsF) :
    Game.advantage left right ≤ Statements.compilerGap d (i + 2) epsF epsG := by
  let previous := Statements.compilerGap d (i + 1) epsF epsG
  let generatorLoss := (d.stepLoss : ℝ≥0) * epsG
  let pointLoss := (2 * ((i : ℝ≥0) + 2) + 2) * generatorLoss + epsF
  let cutLoss := 2 * previous + pointLoss
  have hcut (j : ℕ) (hj : j < 2 ^ (i + 2)) :
      Game.advantage (cut j) (cut (j + 1)) ≤ cutLoss := by
    have h := advantage_cut_step (stepLeft ⟨j, hj⟩) (point ⟨j, hj⟩) (stepRight ⟨j, hj⟩)
    exact h.trans (by change previous + pointLoss + previous ≤ 2 * previous + pointLoss; ring_nf; rfl)
  have h := advantage_cut_step atLeft (advantage_cut_chain cut _ cutLoss hcut) atRight
  rw [compiler_gap_succ]
  push_cast at h
  refine h.trans ?_
  change 2 * generatorLoss + (2 : ℝ≥0) ^ (i + 2) * cutLoss + 2 * generatorLoss ≤
    4 * generatorLoss + (2 : ℝ≥0) ^ (i + 2) *
      (2 * previous + (2 * ((i : ℝ≥0) + 2) + 2) * generatorLoss + epsF)
  unfold cutLoss pointLoss
  ring_nf
  rfl

end Obfuscation.Compiler

end
