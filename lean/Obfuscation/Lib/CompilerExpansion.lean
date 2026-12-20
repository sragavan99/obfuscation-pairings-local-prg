module

public import Obfuscation.Lib.CompilerExpansionCircuits

@[expose] public noncomputable section

namespace Obfuscation
namespace Compiler

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

private noncomputable def observe {k o : ℕ} (G : def_gen k) (D : def_circuit (G.wiringWidth + o) 1)
    (X : def_bits G.wiringWidth → BitLaw o) : Game :=
  (uniformBits G.sampleWiring.coins).bind fun r =>
    let W := G.sampleWiring.run Fin.elim0 r
    (X W).map fun x => evalCircuit D (bitsAppend W x) 0

private theorem observe_eq_testGame {k o : ℕ} (G : def_gen k)
    (D : def_circuit (G.wiringWidth + o) 1) (X : def_bits G.wiringWidth → BitLaw o) :
    observe G D X = testGame D ((uniformBits G.sampleWiring.coins).bind fun r =>
      let W := G.sampleWiring.run Fin.elim0 r
      (X W).map (bitsAppend W)) := by
  simp only [observe, testGame, PMF.map_bind, PMF.map_comp, Function.comp_def]

private theorem observe_comp {k m o : ℕ} (G : def_gen k)
    (D : def_circuit (G.wiringWidth + o) 1) (C : def_circuit (G.wiringWidth + m) o)
    (X : def_bits G.wiringWidth → BitLaw m) :
    observe G (D.comp (keepWiring C)) X =
      observe G D (fun W => (X W).map fun x => evalCircuit C (bitsAppend W x)) := by
  simp only [observe, PMF.map_comp, Function.comp_def, Circuit.eval_comp, eval_keepWiring]

private def fullLaw {k : ℕ} (G : def_gen k) (h : ℕ) (W : def_bits G.wiringWidth) :
    BitLaw (fullTreeWidth k h) :=
  (uniformBits k).map fun seed => evalCircuit (sharedExpandFull G h) (bitsAppend W seed)

private def pairLaw {m : ℕ} (X Y : BitLaw m) : BitLaw (m + m) :=
  X.bind fun x => Y.map (bitsAppend x)

private def stepLaw {k : ℕ} (G : def_gen k) (W : def_bits G.wiringWidth) : BitLaw (2 * k) :=
  (uniformBits k).map fun seed => evalCircuit G.step (bitsAppend W seed)

private theorem genReal_observe {k : ℕ} (G : def_gen k)
    (D : def_circuit (G.wiringWidth + 2 * k) 1) :
    testGame D (GenReal G) = observe G D (stepLaw G) := by
  simp only [testGame, GenReal, observe, stepLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]

private theorem genIdeal_observe {k : ℕ} (G : def_gen k)
    (D : def_circuit (G.wiringWidth + 2 * k) 1) :
    testGame D (GenIdeal G) = observe G D (fun _ => uniformBits (2 * k)) := by
  simp only [testGame, GenIdeal, observe, PMF.map_bind, PMF.map_comp, Function.comp_def]

private def castBitsEquiv {a b : ℕ} (h : a = b) : def_bits a ≃ def_bits b where
  toFun x := x ∘ Fin.cast h.symm
  invFun x := x ∘ Fin.cast h
  left_inv x := by
    funext j
    exact congrArg x (Fin.ext rfl)
  right_inv x := by
    funext j
    exact congrArg x (Fin.ext rfl)

private theorem uniformBits_cast {a b : ℕ} (h : a = b) :
    (uniformBits a).map (castBitsEquiv h) = uniformBits b :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv _

private theorem uniformBits_double (k : ℕ) :
    uniformBits (2 * k) = (uniformBits k).bind fun a =>
      (uniformBits k).map fun b => castBitsEquiv (two_mul k).symm (bitsAppend a b) := by
  rw [← uniformBits_cast (two_mul k).symm, ← uniformBits_append_expansion k k,
    PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

private theorem fullLaw_root_real {k : ℕ} (G : def_gen k) (h : ℕ)
    (W : def_bits G.wiringWidth) :
    (stepLaw G W).map (fun both => evalCircuit (afterRoot G h) (bitsAppend W both)) =
      fullLaw G (h + 1) W := by
  simp only [stepLaw, fullLaw, PMF.map_comp, Function.comp_def, eval_sharedExpandFull_succ]

private theorem fullLaw_root_ideal {k : ℕ} (G : def_gen k) (h : ℕ)
    (W : def_bits G.wiringWidth) :
    (uniformBits (2 * k)).map (fun both => evalCircuit (afterRoot G h) (bitsAppend W both)) =
      pairLaw (fullLaw G h W) (fullLaw G h W) := by
  rw [uniformBits_double, PMF.map_bind]
  simp only [pairLaw, fullLaw, PMF.map_comp, PMF.bind_map, Function.comp_def, eval_afterRoot]
  congr 1
  funext a
  congr 1
  funext b
  have left :
      (fun j => castBitsEquiv (two_mul k).symm (bitsAppend a b) (leftHalfIndex k j)) = a := by
    funext j
    exact Fin.append_left a b j
  have right :
      (fun j => castBitsEquiv (two_mul k).symm (bitsAppend a b) (rightHalfIndex k j)) = b := by
    funext j
    exact Fin.append_right a b j
  simp only [left, right]

/-- With one independent right seed fixed, combine the supplied left subtree output with the
right subtree evaluated on the same public wiring. -/
private def joinRightTree {k : ℕ} (G : def_gen k) (h : ℕ) (seed : def_bits k) :
    def_circuit (G.wiringWidth + fullTreeWidth k h) (fullTreeWidth k (h + 1)) :=
  let W : def_circuit (G.wiringWidth + fullTreeWidth k h) G.wiringWidth :=
    Circuit.wiring Boolean.signature (Fin.castAdd _)
  let left := Circuit.wiring Boolean.signature (Fin.natAdd G.wiringWidth)
  left.append ((sharedExpandFull G h).comp (W.append (literal seed)))

private theorem eval_joinRightTree {k : ℕ} (G : def_gen k) (h : ℕ) (seed : def_bits k)
    (W : def_bits G.wiringWidth) (left : def_bits (fullTreeWidth k h)) :
    evalCircuit (joinRightTree G h seed) (bitsAppend W left) =
      bitsAppend left (evalCircuit (sharedExpandFull G h) (bitsAppend W seed)) := by
  simp [joinRightTree, literal]

private theorem cost_joinRightTree {k : ℕ} (G : def_gen k) (h : ℕ) (seed : def_bits k) :
    circuitGateCost (joinRightTree G h seed) = k + (2 ^ h - 1) * circuitGateCost G.step := by
  simp [joinRightTree, literal, circuitGateCost_sharedExpandFull]

/-- With an independent uniform left output fixed, combine it with the supplied right output. -/
private def joinLeftWord {w m : ℕ} (left : def_bits m) : def_circuit (w + m) (m + m) :=
  (literal left).append (Circuit.wiring Boolean.signature (Fin.natAdd w))

private theorem eval_joinLeftWord {w m : ℕ} (left : def_bits m) (W : def_bits w) (right : def_bits m) :
    evalCircuit (joinLeftWord left) (bitsAppend W right) = bitsAppend left right := by
  simp [joinLeftWord, literal]

private theorem cost_joinLeftWord {w m : ℕ} (left : def_bits m) :
    circuitGateCost (joinLeftWord (w := w) left) = m := by
  simp [joinLeftWord, literal]

private theorem observe_fix_right_seed {k : ℕ} (G : def_gen k) (h : ℕ)
    (D : def_circuit (G.wiringWidth + fullTreeWidth k (h + 1)) 1)
    (X : def_bits G.wiringWidth → BitLaw (fullTreeWidth k h)) :
    observe G D (fun W => pairLaw (X W) (fullLaw G h W)) =
      (uniformBits k).bind fun seed => observe G (D.comp (keepWiring (joinRightTree G h seed))) X := by
  simp_rw [observe_comp]
  unfold observe
  rw [PMF.bind_comm (uniformBits k) (uniformBits G.sampleWiring.coins)]
  congr 1
  funext r
  simp only [pairLaw, fullLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, eval_joinRightTree]
  simp only [PMF.map]
  exact PMF.bind_comm _ _ _

private theorem observe_fix_left_word {k m : ℕ} (G : def_gen k) (D : def_circuit (G.wiringWidth + (m + m)) 1)
    (X : def_bits G.wiringWidth → BitLaw m) :
    observe G D (fun W => pairLaw (uniformBits m) (X W)) =
      (uniformBits m).bind fun left => observe G (D.comp (keepWiring (joinLeftWord left))) X := by
  simp_rw [observe_comp]
  unfold observe
  rw [PMF.bind_comm (uniformBits m) (uniformBits G.sampleWiring.coins)]
  simp only [pairLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, eval_joinLeftWord]

/-- Replace the root's entire output by two independent uniform seeds, then replace its left
and right subtrees in order. Conditioning fixes only independent seed or word draws. The
recursive reductions take the public wiring from the generator challenge at every node. -/
private theorem full_expansion_adv {k : ℕ} (G : def_gen k) (h : ℕ) (eps : ℝ≥0)
    (D : def_circuit (G.wiringWidth + fullTreeWidth k h) 1)
    (secure : def_gen_secure G (G.wiringWidth + 2 * k + 2 + circuitGateCost D +
      (2 ^ h - 1) * (circuitGateCost G.step + k)) eps) :
    Game.advantage (observe G D (fullLaw G h))
      (observe G D (fun _ => uniformBits (fullTreeWidth k h))) ≤
      ((2 ^ h - 1 : ℕ) : ℝ≥0) * eps := by
  induction h with
  | zero =>
    simp [observe, fullLaw, sharedExpandFull, PMF.map_comp, Function.comp_def]
  | succ h ih =>
    let A := observe G D (fullLaw G (h + 1))
    let B := observe G D (fun W => pairLaw (fullLaw G h W) (fullLaw G h W))
    let C := observe G D (fun W => pairLaw (uniformBits (fullTreeWidth k h)) (fullLaw G h W))
    let E := observe G D (fun _ => pairLaw (uniformBits (fullTreeWidth k h)) (uniformBits (fullTreeWidth k h)))
    have rootHop : Game.advantage A B ≤ eps := by
      let reduction := D.comp (keepWiring (afterRoot G h))
      have bound : def_test (G.wiringWidth + 2 * k + 2 + circuitGateCost D +
          (2 ^ (h + 1) - 1) * (circuitGateCost G.step + k)) reduction := by
        unfold def_test
        simp only [reduction, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp,
          circuitGateCost_keepWiring, circuitGateCost_afterRoot, treeNodes_succ,
          Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.two_mul]
        omega
      have hop := secure reduction bound
      simp only [def_adv, genReal_observe, genIdeal_observe, reduction, observe_comp] at hop
      have realTransport := congrArg (observe G D) (funext (fullLaw_root_real G h))
      have idealTransport := congrArg (observe G D) (funext (fullLaw_root_ideal G h))
      rw [realTransport, idealTransport] at hop
      exact hop
    have leftHops : Game.advantage B C ≤ ((2 ^ h - 1 : ℕ) : ℝ≥0) * eps := by
      simp only [B, C, observe_fix_right_seed]
      apply Game.advantage_bind_le_of_support
      intro seed _
      let reduced := D.comp (keepWiring (joinRightTree G h seed))
      refine ih reduced (fun T hT => secure T (hT.trans ?_))
      simp only [reduced, circuitGateCost_comp, circuitGateCost_keepWiring, cost_joinRightTree,
        treeNodes_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.two_mul]
      omega
    have rightHops : Game.advantage C E ≤ ((2 ^ h - 1 : ℕ) : ℝ≥0) * eps := by
      simp only [C, E, observe_fix_left_word]
      apply Game.advantage_bind_le_of_support
      intro left _
      let reduced := D.comp (keepWiring (joinLeftWord left))
      refine ih reduced (fun T hT => secure T (hT.trans ?_))
      have width : fullTreeWidth k h = (2 ^ h - 1 + 1) * k := by
        rw [fullTreeWidth_eq, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
      simp only [reduced, circuitGateCost_comp, circuitGateCost_keepWiring, cost_joinLeftWord,
        width, treeNodes_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.two_mul]
      omega
    have hE : E = observe G D (fun _ => uniformBits (fullTreeWidth k (h + 1))) := by
      simp only [E, pairLaw, uniformBits_append_expansion]
    rw [← hE]
    calc
      Game.advantage A E ≤ Game.advantage A B + (Game.advantage B C + Game.advantage C E) :=
        (Game.advantage_triangle A B E).trans (add_le_add le_rfl (Game.advantage_triangle B C E))
      _ ≤ eps + (((2 ^ h - 1 : ℕ) : ℝ≥0) * eps + ((2 ^ h - 1 : ℕ) : ℝ≥0) * eps) :=
        add_le_add rootHop (add_le_add leftHops rightHops)
      _ = ((2 ^ (h + 1) - 1 : ℕ) : ℝ≥0) * eps := by
        rw [treeNodes_succ]
        push_cast
        ring

private theorem expandHeight_width_ge {k out : ℕ} (seedLength : 2 ≤ k) :
    out ≤ fullTreeWidth k (expandHeight k out) := by
  rw [fullTreeWidth_eq]
  have hceil : out ≤ (out + (k - 1)) / k * k := by
    have hm := Nat.mod_add_div (out + (k - 1)) k
    have ht := Nat.mod_lt (out + (k - 1)) (show 0 < k by omega)
    rw [Nat.mul_comm k] at hm
    omega
  exact hceil.trans (Nat.mul_le_mul_right k (Nat.le_pow_clog (by decide) _))

private theorem uniformBits_prefix {a b : ℕ} (h : a ≤ b) :
    (uniformBits b).map (fun x => x ∘ Fin.castLE h) = uniformBits a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← uniformBits_append_expansion a c, PMF.map_bind]
  have takeAppend (x : def_bits a) :
      (fun (y : def_bits c) (j : Fin a) => bitsAppend x y (Fin.castLE h j)) = fun _ => x := by
    funext y j
    exact Fin.append_left x y j
  simp only [PMF.map_comp, Function.comp_def, takeAppend]
  simp only [PMF.map, Function.comp_def, PMF.bind_const]
  exact PMF.bind_pure _

private def prefixOnPayload {w a b : ℕ} (h : a ≤ b) : def_circuit (w + b) a :=
  Circuit.wiring Boolean.signature fun j => Fin.natAdd w (Fin.castLE h j)

private theorem eval_prefixOnPayload {w a b : ℕ} (h : a ≤ b) (W : def_bits w) (word : def_bits b) :
    evalCircuit (prefixOnPayload h) (bitsAppend W word) = word ∘ Fin.castLE h := by
  simp [prefixOnPayload, Function.comp_def]

private theorem gateCost_prefixOnPayload {w a b : ℕ} (h : a ≤ b) :
    circuitGateCost (prefixOnPayload (w := w) h) = 0 := by
  simp [prefixOnPayload]

private theorem fullLaw_prefix_real {k : ℕ} (G : def_gen k) (out : ℕ)
    (W : def_bits G.wiringWidth) (fit : out ≤ fullTreeWidth k (expandHeight k out)) :
    (fullLaw G (expandHeight k out) W).map (fun word => evalCircuit (prefixOnPayload fit) (bitsAppend W word)) =
      (uniformBits k).map (expand G W out) := by
  have fit' := fit.trans_eq (fullTreeWidth_eq k (expandHeight k out))
  simp only [fullLaw, PMF.map_comp, Function.comp_def, eval_prefixOnPayload]
  congr 1
  funext seed
  rw [eval_sharedExpandFull_eq_expandFull]
  simp only [expand, expandCircuit, Circuit.eval_comp, resizeCircuit, dite_eq_left fit', inputs,
    Circuit.eval_wiring, Function.comp_def]
  funext j
  congr 1
  exact Fin.ext (by simp)

private theorem fullLaw_prefix_ideal {k : ℕ} (G : def_gen k) (out : ℕ)
    (W : def_bits G.wiringWidth) (fit : out ≤ fullTreeWidth k (expandHeight k out)) :
    (uniformBits (fullTreeWidth k (expandHeight k out))).map
      (fun word => evalCircuit (prefixOnPayload fit) (bitsAppend W word)) =
      uniformBits out := by
  simp only [eval_prefixOnPayload, uniformBits_prefix]

end Compiler

open Compiler
open scoped NNReal

/-- The public-wiring expansion bound for an individual test. It charges the test's
gates and their incidences together with the generator challenge's ports, allowing
a later reduction to compose a circuit with the test before using this bound. -/
theorem compiler_public_wiring_expansion_adv {k : ℕ} (G : def_gen k) (seedLength : 2 ≤ k)
    (out : ℕ) (eps : ℝ≥0) (D : def_circuit (G.wiringWidth + out) 1)
    (secure : def_gen_secure G (G.wiringWidth + 2 * k + 2 + circuitGateCost D +
      (2 ^ expandHeight k out - 1) * (circuitGateCost G.step + k)) eps) :
    let view := fun (law : def_bits G.wiringWidth → BitLaw out) =>
      (uniformBits G.sampleWiring.coins).bind fun r =>
        let wiring := G.sampleWiring.run Fin.elim0 r
        (law wiring).map (bitsAppend wiring)
    def_adv D (view fun W => (uniformBits k).map (expand G W out))
      (view fun _ => uniformBits out) ≤
      ((2 ^ expandHeight k out - 1 : ℕ) : ℝ≥0) * eps := by
  dsimp only
  let h := expandHeight k out
  have fit : out ≤ fullTreeWidth k h := expandHeight_width_ge seedLength
  let reduction := D.comp (keepWiring (prefixOnPayload fit))
  have hsec : def_gen_secure G (G.wiringWidth + 2 * k + 2 + circuitGateCost reduction +
      (2 ^ h - 1) * (circuitGateCost G.step + k)) eps := by
    simpa only [reduction, circuitGateCost_comp, circuitGateCost_keepWiring,
      gateCost_prefixOnPayload, Nat.zero_add, h] using secure
  have comparison := full_expansion_adv G h eps reduction hsec
  simp only [reduction, observe_comp] at comparison
  have realTransport := congrArg (observe G D) (funext (fun W => fullLaw_prefix_real G out W fit))
  have idealTransport := congrArg (observe G D) (funext (fun W => fullLaw_prefix_ideal G out W fit))
  rw [realTransport, idealTransport, observe_eq_testGame, observe_eq_testGame] at comparison
  exact comparison

end Obfuscation

end
