module

public import Obfuscation.Defs.Compiler.Circuits
public import Obfuscation.Lib.CircuitSize

@[expose] public noncomputable section

namespace Obfuscation
namespace Compiler

open Cslib.Circuits

/-- Uniform sampling of a word can be split at any fixed position. -/
theorem uniformBits_append_expansion (a b : ℕ) :
    ((uniformBits a).bind fun x => (uniformBits b).map (bitsAppend x)) =
      uniformBits (a + b) := by
  let join : (def_bits a × def_bits b) ≃ def_bits (a + b) :=
    { toFun := fun p => bitsAppend p.1 p.2
      invFun := fun z => (bitsLeft z, bitsRight z)
      left_inv := fun p => by cases p; simp
      right_inv := fun z => by
        funext j
        induction j using Fin.addCases with
        | left j => simp [bitsLeft]
        | right j => simp [bitsRight] }
  have split := congrArg (PMF.map join) (Cslib.Probability.PMF.uniformOfFintype_prod
    (def_bits a) (def_bits b))
  simpa only [uniformBits, PMF.map_bind, PMF.map_comp, Function.comp_def, join, Equiv.coe_fn_mk,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv] using
    split.trans (Cslib.Probability.PMF.uniformOfFintype_map_equiv join)

abbrev fullTreeWidth (k : ℕ) : ℕ → ℕ
  | 0 => k
  | h + 1 => fullTreeWidth k h + fullTreeWidth k h

theorem fullTreeWidth_eq (k h : ℕ) : fullTreeWidth k h = 2 ^ h * k := by
  induction h with
  | zero => simp [fullTreeWidth]
  | succ h ih => rw [fullTreeWidth, ih, pow_succ, Nat.mul_comm (2 ^ h) 2, Nat.two_mul, Nat.add_mul]

/-- Reindex the payload inputs of a circuit while passing the wiring field through unchanged. -/
def mapPayload {w a b o : ℕ} (f : Fin a → Fin b) (C : def_circuit (w + a) o) :
    def_circuit (w + b) o :=
  C.mapInputs (Fin.addCases (Fin.castAdd b) (fun j => Fin.natAdd w (f j)))

theorem eval_mapPayload {w a b o : ℕ} (f : Fin a → Fin b) (C : def_circuit (w + a) o)
    (W : def_bits w) (x : def_bits b) :
    evalCircuit (mapPayload f C) (bitsAppend W x) = evalCircuit C (bitsAppend W (x ∘ f)) := by
  simp only [mapPayload, Circuit.eval_mapInputs]
  congr 1
  funext j
  induction j using Fin.addCases with
  | left j => simp
  | right j => simp

@[simp] theorem circuitGateCost_mapPayload {w a b o : ℕ} (f : Fin a → Fin b)
    (C : def_circuit (w + a) o) : circuitGateCost (mapPayload f C) = circuitGateCost C := by
  simp [mapPayload]

/-- Include the initial wiring in the result of a circuit on a wiring and a payload. -/
def keepWiring {w a o : ℕ} (C : def_circuit (w + a) o) : def_circuit (w + a) (w + o) :=
  (Circuit.wiring Boolean.signature (Fin.castAdd a)).append C

theorem eval_keepWiring {w a o : ℕ} (C : def_circuit (w + a) o) (W : def_bits w)
    (x : def_bits a) :
    evalCircuit (keepWiring C) (bitsAppend W x) = bitsAppend W (evalCircuit C (bitsAppend W x)) := by
  simp [keepWiring]

@[simp] theorem circuitGateCost_keepWiring {w a o : ℕ} (C : def_circuit (w + a) o) :
    circuitGateCost (keepWiring C) = circuitGateCost C := by
  simp [keepWiring]

def leftHalfIndex (k : ℕ) (j : Fin k) : Fin (2 * k) :=
  Fin.cast ((two_mul k).symm) (Fin.castAdd k j)

def rightHalfIndex (k : ℕ) (j : Fin k) : Fin (2 * k) :=
  Fin.cast ((two_mul k).symm) (Fin.natAdd k j)

/-- A circuit on the wiring and the root. Every internal node takes its wiring
from the same input field. -/
def sharedExpandFull {k : ℕ} (G : def_gen k) :
    (h : ℕ) → def_circuit (G.wiringWidth + k) (fullTreeWidth k h)
  | 0 => Circuit.wiring Boolean.signature (Fin.natAdd G.wiringWidth)
  | h + 1 =>
      let sub := sharedExpandFull G h
      ((mapPayload (leftHalfIndex k) sub).append (mapPayload (rightHalfIndex k) sub)).comp
        (keepWiring G.step)

/-- After replacing the root step's output, evaluate both child subtrees on that
word and the supplied wiring. -/
def afterRoot {k : ℕ} (G : def_gen k) (h : ℕ) :
    def_circuit (G.wiringWidth + 2 * k) (fullTreeWidth k (h + 1)) :=
  (mapPayload (leftHalfIndex k) (sharedExpandFull G h)).append
    (mapPayload (rightHalfIndex k) (sharedExpandFull G h))

theorem eval_afterRoot {k : ℕ} (G : def_gen k) (h : ℕ) (W : def_bits G.wiringWidth)
    (both : def_bits (2 * k)) :
    evalCircuit (afterRoot G h) (bitsAppend W both) =
      bitsAppend (evalCircuit (sharedExpandFull G h) (bitsAppend W (both ∘ leftHalfIndex k)))
        (evalCircuit (sharedExpandFull G h) (bitsAppend W (both ∘ rightHalfIndex k))) := by
  simp [afterRoot, Circuit.eval_append, eval_mapPayload]

theorem eval_sharedExpandFull_succ {k : ℕ} (G : def_gen k) (h : ℕ) (W : def_bits G.wiringWidth)
    (seed : def_bits k) :
    evalCircuit (sharedExpandFull G (h + 1)) (bitsAppend W seed) =
      evalCircuit (afterRoot G h) (bitsAppend W (evalCircuit G.step (bitsAppend W seed))) := by
  change evalCircuit ((afterRoot G h).comp (keepWiring G.step)) (bitsAppend W seed) = _
  simp [Circuit.eval_comp, eval_keepWiring]

theorem treeNodes_succ (h : ℕ) : 2 ^ (h + 1) - 1 = 2 * (2 ^ h - 1) + 1 := by
  have hp : 0 < (2 : ℕ) ^ h := by positivity
  rw [pow_succ]
  omega

theorem circuitGateCost_sharedExpandFull {k : ℕ} (G : def_gen k) (h : ℕ) :
    circuitGateCost (sharedExpandFull G h) = (2 ^ h - 1) * circuitGateCost G.step := by
  induction h with
  | zero => simp [sharedExpandFull]
  | succ h ih =>
    simp only [sharedExpandFull, circuitGateCost_comp, circuitGateCost_keepWiring,
      circuitGateCost_append, circuitGateCost_mapPayload, ih, treeNodes_succ, Nat.add_mul,
      Nat.mul_assoc, Nat.one_mul]
    omega

theorem circuitGateCost_afterRoot {k : ℕ} (G : def_gen k) (h : ℕ) :
    circuitGateCost (afterRoot G h) = 2 * (2 ^ h - 1) * circuitGateCost G.step := by
  simp [afterRoot, circuitGateCost_sharedExpandFull, Nat.two_mul, Nat.add_mul]

theorem eval_fixedStep {k : ℕ} (G : def_gen k) (W : def_bits G.wiringWidth)
    (seed : def_bits k) :
    evalCircuit (Generator.fixedStep G W) seed = evalCircuit G.step (bitsAppend W seed) := by
  simp [Generator.fixedStep, fixPrefix, literal]

theorem eval_sharedExpandFull_eq_expandFull {k : ℕ} (G : def_gen k) (h : ℕ)
    (W : def_bits G.wiringWidth) (seed : def_bits k) :
    evalCircuit (sharedExpandFull G h) (bitsAppend W seed) =
      evalCircuit (expandFull (Generator.fixedStep G W) h) seed ∘ Fin.cast (fullTreeWidth_eq k h) := by
  induction h generalizing seed with
  | zero =>
    simp [sharedExpandFull, expandFull]
    funext j
    exact congrArg seed (Fin.ext rfl)
  | succ h ih =>
    rw [eval_sharedExpandFull_succ, eval_afterRoot]
    simp only [expandFull, Circuit.eval_comapOutputs, Circuit.eval_comp, Circuit.eval_append,
      Circuit.eval_mapInputs, eval_fixedStep, ih]
    funext j
    induction j using Fin.addCases with
    | left j =>
      have idx :
          (Fin.cast (by rw [pow_succ, Nat.mul_comm (2 ^ h) 2, Nat.two_mul, Nat.add_mul])
              (Fin.cast (fullTreeWidth_eq k (h + 1)) (Fin.castAdd (fullTreeWidth k h) j))) =
            Fin.castAdd (2 ^ h * k) (Fin.cast (fullTreeWidth_eq k h) j) := by
        apply Fin.ext
        rfl
      simp only [bitsAppend, Function.comp_apply, idx, Fin.append_left]
      rfl
    | right j =>
      have idx :
          (Fin.cast (by rw [pow_succ, Nat.mul_comm (2 ^ h) 2, Nat.two_mul, Nat.add_mul])
              (Fin.cast (fullTreeWidth_eq k (h + 1)) (Fin.natAdd (fullTreeWidth k h) j))) =
            Fin.natAdd (2 ^ h * k) (Fin.cast (fullTreeWidth_eq k h) j) := by
        apply Fin.ext
        exact congrArg (· + j.val) (fullTreeWidth_eq k h)
      simp only [bitsAppend, Function.comp_apply, idx, Fin.append_right]
      rfl

end Compiler
end Obfuscation

end
