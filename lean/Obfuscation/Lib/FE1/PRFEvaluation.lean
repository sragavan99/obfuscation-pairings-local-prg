module

public import Obfuscation.Defs.FE1.MainPrimitives
public import Obfuscation.Lib.SPRG.GeneratorExpansion
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Obfuscation.Lib.CompilerProof.LevelEvaluation

/-!
Checks the one-circuit evaluation and size clauses of lem:prf-from-prg.
Outside Lean: Cslib.Circuits (circuit wiring, appending and composition),
CslibFrontier.Crypto.Computational.GGM.Circuit (GGM.evalBits_succ),
and CslibFrontier.Crypto.Primitives.PuncturablePRF (ggmEvalPunc).
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Crypto Compiler Theorem

private def pathSeed {k : ℕ} (step : def_prg k) :
    {i : ℕ} → def_bits k → Bool → def_bits i → def_bits i → (Fin i → def_bits k) → def_bits k
  | 0, root, _, _, _, _ => root
  | _ + 1, root, armed, hole, x, siblings =>
    let same := x 0 == hole 0
    let next := if armed && !same then siblings 0
      else BitString.block (evalCircuit step root) (finTwoEquiv.symm (x 0))
    pathSeed step next (armed && same) (Fin.tail hole) (Fin.tail x) (Fin.tail siblings)

private theorem pathSeed_eq {k i : ℕ} (step : def_prg k) (root : def_bits k) (armed : Bool)
    (hole x : def_bits i) (siblings : Fin i → def_bits k) :
    pathSeed step root armed hole x siblings =
      if armed then (treeEvalPunc step ⟨hole, siblings⟩ x).getD (def_tree step root x)
      else def_tree step root x := by
  induction i generalizing root armed with
  | zero => cases armed <;> rfl
  | succ i ih =>
    rw [pathSeed, ih]
    cases armed with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ite_false, GGM.evalBits_succ, prgGenerator]
      rfl
    | true =>
      by_cases same : x 0 = hole 0
      · simp only [same, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_eq_true, ite_false,
          ite_true, ggmEvalPunc, GGM.evalBits_succ, prgGenerator, eq_self]
        rfl
      · simp only [beq_eq_false_iff_ne.mpr same, Bool.true_and, Bool.not_false, ite_true,
          Bool.false_eq_true, ite_false, ggmEvalPunc, ite_eq_right same, Option.getD_some]

private structure PathWires (n k i : ℕ) where
  hole : Fin i → Fin n
  query : Fin i → Fin n
  siblings : Fin i → Fin k → Fin n

private def PathWires.tail {n k i : ℕ} (P : PathWires n k (i + 1)) : PathWires n k i :=
  ⟨Fin.tail P.hole, Fin.tail P.query, Fin.tail P.siblings⟩

private def pathState {n k : ℕ} (data : def_bits n) (seed : def_bits k) (armed : Bool) :
    def_bits (n + (k + 1)) :=
  bitsAppend data (bitsAppend seed (fun _ : Fin 1 => armed))

private def seedPart {n k : ℕ} : def_circuit (n + (k + 1)) k :=
  Circuit.wiring Boolean.signature (fun j => Fin.natAdd n (Fin.castAdd 1 j))

private def pathStep {n w k : ℕ} (G : def_circuit (w + k) (2 * k))
    (index : Fin w → Fin n) (query hole : Fin n) (siblings : Fin k → Fin n) :
    def_circuit (n + (k + 1)) (n + (k + 1)) :=
  let data := Circuit.wiring Boolean.signature (Fin.castAdd (k + 1))
  let publicIndex := Circuit.wiring Boolean.signature (Fin.castAdd (k + 1) ∘ index)
  let siblings := Circuit.wiring Boolean.signature (Fin.castAdd (k + 1) ∘ siblings)
  let queryBit : Formula Boolean.signature (n + (k + 1)) := .input (Fin.castAdd (k + 1) query)
  let holeBit : Formula Boolean.signature (n + (k + 1)) := .input (Fin.castAdd (k + 1) hole)
  let armed : Formula Boolean.signature (n + (k + 1)) := .input (Fin.natAdd n (Fin.last k))
  let differs := queryBit.xor holeBit
  let pair := G.comp (publicIndex.append seedPart)
  let left := pair.comapOutputs (fun j : Fin k => finProdFinEquiv (0, j))
  let right := pair.comapOutputs (fun j : Fin k => finProdFinEquiv (1, j))
  let next := select queryBit.toCircuit left right
  let newSeed := select (armed.and differs).toCircuit next siblings
  data.append (newSeed.append (armed.and differs.not).toCircuit)

private theorem eval_pathStep {n k : ℕ} (G : def_gen k)
    (index : Fin G.wiringWidth → Fin n) (query hole : Fin n) (siblings : Fin k → Fin n)
    (data : def_bits n) (seed : def_bits k) (armed : Bool) :
    let same := data query == data hole
    evalCircuit (pathStep G.step index query hole siblings) (pathState data seed armed) =
      pathState data
        (if armed && !same then data ∘ siblings else
          BitString.block (evalCircuit (Generator.fixedStep G (data ∘ index)) seed)
            (finTwoEquiv.symm (data query))) (armed && same) := by
  dsimp only
  have hPair : evalCircuit
      (G.step.comp ((Circuit.wiring Boolean.signature (Fin.castAdd (k + 1) ∘ index)).append seedPart))
      (pathState data seed armed) = evalCircuit (Generator.fixedStep G (data ∘ index)) seed := by
    rw [Compiler.eval_comp, Compiler.eval_append, eval_fixedStep]
    have hIndex : evalCircuit (Circuit.wiring Boolean.signature
        (Fin.castAdd (k + 1) ∘ index)) (pathState data seed armed) = data ∘ index :=
      funext fun j => Fin.append_left data _ (index j)
    have hSeed : evalCircuit seedPart (pathState data seed armed) = seed := by
      funext j
      simp only [seedPart, Circuit.eval_wiring, Function.comp_apply, pathState,
        bitsAppend, Fin.append_right, Fin.append_left]
    rw [hIndex, hSeed]
  have hChild (b : Fin 2) :
      evalCircuit ((G.step.comp
        ((Circuit.wiring Boolean.signature (Fin.castAdd (k + 1) ∘ index)).append seedPart)).comapOutputs
          (fun j : Fin k => finProdFinEquiv (b, j))) (pathState data seed armed) =
        BitString.block (evalCircuit (Generator.fixedStep G (data ∘ index)) seed) b := by
    rw [Compiler.eval_comapOutputs, hPair]
    rfl
  have hQuery : pathState data seed armed (Fin.castAdd (k + 1) query) = data query :=
    Fin.append_left data _ _
  have hHole : pathState data seed armed (Fin.castAdd (k + 1) hole) = data hole :=
    Fin.append_left data _ _
  have hArmed : pathState data seed armed (Fin.natAdd n (Fin.last k)) = armed := by
    exact (Fin.append_right data _ (Fin.last k)).trans (Fin.append_right seed _ 0)
  have hSiblings : evalCircuit (Circuit.wiring Boolean.signature
      (Fin.castAdd (k + 1) ∘ siblings)) (pathState data seed armed) = data ∘ siblings := by
    funext j
    exact Fin.append_left data _ (siblings j)
  have hData : evalCircuit (Circuit.wiring Boolean.signature (Fin.castAdd (k + 1)))
      (pathState data seed armed) = data :=
    funext (Fin.append_left data _)
  have hFormula (f : Formula Boolean.signature (n + (k + 1))) :
      evalCircuit f.toCircuit (pathState data seed armed) =
        fun _ => f.eval Boolean.interpretation (pathState data seed armed) :=
    funext fun j => Formula.eval_toCircuit Boolean.interpretation f _ j
  simp only [pathStep, Compiler.eval_append, eval_select_bits, hFormula, Formula.eval_not,
    Formula.eval_xor, Formula.eval_and, Formula.eval_input, hQuery, hHole, hArmed, hChild, hSiblings, hData]
  unfold pathState
  generalize data query = q
  generalize data hole = h
  cases armed <;> cases q <;> cases h <;> rfl

private def compilePath {n w k : ℕ} (G : def_circuit (w + k) (2 * k))
    (index : Fin w → Fin n) : {i : ℕ} → PathWires n k i → def_circuit (n + (k + 1)) k
  | 0, _ => seedPart
  | _ + 1, wires =>
    (compilePath G index wires.tail).comp (pathStep G index
      (wires.query 0) (wires.hole 0) (wires.siblings 0))

private theorem eval_compilePath {n k i : ℕ} (G : def_gen k) (index : Fin G.wiringWidth → Fin n)
    (wires : PathWires n k i) (data : def_bits n) (seed : def_bits k) (armed : Bool) :
    evalCircuit (compilePath G.step index wires) (pathState data seed armed) =
      pathSeed (Generator.fixedStep G (data ∘ index)) seed armed (data ∘ wires.hole)
        (data ∘ wires.query) (fun j => data ∘ wires.siblings j) := by
  induction i generalizing seed armed with
  | zero =>
    funext j
    simp only [compilePath, seedPart, Circuit.eval_wiring, Fin.append_right,
      Fin.append_left, pathState, bitsAppend, Function.comp_apply, pathSeed]
  | succ i ih =>
    rw [compilePath, Compiler.eval_comp, eval_pathStep, ih, pathSeed]
    rfl

private def prfIndexWire (w k i : ℕ) : Fin w → Fin (prfKeyWidth w k i + i) :=
  Fin.castAdd i ∘ Fin.castAdd (1 + (i + (k + i * k)))

private def prfKeyTailWire (w k i : ℕ) :
    Fin (1 + (i + (k + i * k))) → Fin (prfKeyWidth w k i + i) :=
  Fin.castAdd i ∘ Fin.natAdd w

private def prfWires (w k i : ℕ) : PathWires (prfKeyWidth w k i + i) k i where
  hole := prfKeyTailWire w k i ∘ Fin.natAdd 1 ∘ Fin.castAdd (k + i * k)
  query := Fin.natAdd (prfKeyWidth w k i)
  siblings := fun j s => prfKeyTailWire w k i
    (Fin.natAdd 1 (Fin.natAdd i (Fin.natAdd k (finProdFinEquiv (j, s)))))

private def prfInit (w k i : ℕ) :
    def_circuit (prfKeyWidth w k i + i) ((prfKeyWidth w k i + i) + (k + 1)) :=
  (Circuit.wiring Boolean.signature id).append
    ((Circuit.wiring Boolean.signature
        (prfKeyTailWire w k i ∘ Fin.natAdd 1 ∘ Fin.natAdd i ∘ Fin.castAdd (i * k))).append
      (Circuit.wiring Boolean.signature (prfKeyTailWire w k i ∘ Fin.castAdd (i + (k + i * k)))))

/-- Evaluate both key modes in one circuit, with the full key as input. -/
def prfEvaluationCircuit {k : ℕ} (G : def_gen k) (i R : ℕ) :
    def_circuit (prfKeyWidth G.wiringWidth k i + i) R :=
  (sharedExpansionCircuit G R).comp
    ((Circuit.wiring Boolean.signature (prfIndexWire G.wiringWidth k i)).append
      ((compilePath G.step (prfIndexWire G.wiringWidth k i) (prfWires G.wiringWidth k i)).comp
        (prfInit G.wiringWidth k i)))

theorem eval_prfEvaluationCircuit {k i R : ℕ} (G : def_gen k) (hk : 0 < k)
    (key : PRFKey G.wiringWidth k i) (x : def_bits i) :
    evalCircuit (prfEvaluationCircuit G i R) (bitsAppend (encodePRFKey key) x) =
      prfEval (Generator.fixedStep G) key x R := by
  let w := G.wiringWidth
  let data := bitsAppend (encodePRFKey key) x
  let keyTail : def_bits (1 + (i + (k + i * k))) :=
    bitsAppend (fun _ : Fin 1 => key.punctured)
      (bitsAppend key.hole (bitsAppend key.root (BitString.blocksEquiv.symm key.siblings)))
  have hKey (j : Fin (prfKeyWidth w k i)) : data (Fin.castAdd i j) = encodePRFKey key j :=
    Fin.append_left (encodePRFKey key) x j
  have hKeyTail (j : Fin (1 + (i + (k + i * k)))) :
      data (prfKeyTailWire w k i j) = keyTail j := by
    change data (Fin.castAdd i (Fin.natAdd w j)) = keyTail j
    exact (hKey (Fin.natAdd w j)).trans (Fin.append_right key.indices keyTail j)
  have hIndex : data ∘ prfIndexWire w k i = key.indices := by
    funext j
    change data (Fin.castAdd i (Fin.castAdd (1 + (i + (k + i * k))) j)) = _
    exact (hKey (Fin.castAdd (1 + (i + (k + i * k))) j)).trans
      (Fin.append_left key.indices keyTail j)
  have hSiblings : (fun j => data ∘ (prfWires w k i).siblings j) = key.siblings := by
    funext j b
    change data (prfKeyTailWire w k i (Fin.natAdd 1 (Fin.natAdd i (Fin.natAdd k
      (finProdFinEquiv (j, b)))))) = _
    rw [hKeyTail]
    simp only [keyTail, bitsAppend, Fin.append_right]
    exact congrFun (congrFun (BitString.block_blocksEquiv_symm key.siblings) j) b
  have hHole : data ∘ (prfWires w k i).hole = key.hole := by
    funext j
    change data (prfKeyTailWire w k i (Fin.natAdd 1 (Fin.castAdd (k + i * k) j))) = _
    rw [hKeyTail]
    simp only [keyTail, bitsAppend, Fin.append_right, Fin.append_left]
  have hQuery : data ∘ (prfWires w k i).query = x := funext (Fin.append_right (encodePRFKey key) x)
  have hInit : evalCircuit (prfInit w k i) data = pathState data key.root key.punctured := by
    simp only [prfInit, pathState, Compiler.eval_append, evalCircuit, Circuit.eval_wiring, Function.comp_id]
    congr 2
    · funext j
      change data (prfKeyTailWire w k i (Fin.natAdd 1 (Fin.natAdd i (Fin.castAdd (i * k) j)))) = _
      rw [hKeyTail]
      simp only [keyTail, bitsAppend, Fin.append_right, Fin.append_left]
    · funext j
      change data (prfKeyTailWire w k i (Fin.castAdd (i + (k + i * k)) j)) = _
      rw [hKeyTail]
      exact Fin.append_left (fun _ : Fin 1 => key.punctured) _ j
  change evalCircuit (prfEvaluationCircuit G i R) data = _
  rw [prfEvaluationCircuit, Compiler.eval_comp, Compiler.eval_append, Compiler.eval_comp,
    hInit, eval_compilePath, hIndex, hHole, hQuery, hSiblings, pathSeed_eq]
  have hRead : evalCircuit (Circuit.wiring Boolean.signature (prfIndexWire w k i)) data = key.indices :=
    hIndex
  rw [hRead, eval_sharedExpansionCircuit, expand_eq_treeExpand G hk]
  unfold prfEval
  dsimp only
  cases hMode : key.punctured <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  cases treeEvalPunc (Generator.fixedStep G key.indices) ⟨key.hole, key.siblings⟩ x <;>
    rfl

private theorem cost_pathStep {n k : ℕ} (G : def_gen k) (index : Fin G.wiringWidth → Fin n)
    (query hole : Fin n) (siblings : Fin k → Fin n) :
    circuitGateCost (pathStep G.step index query hole siblings) ≤ 2 * circuitSize G.step + 18 * k + 50 := by
  let queryBit : Formula Boolean.signature (n + (k + 1)) := .input (Fin.castAdd (k + 1) query)
  let holeBit : Formula Boolean.signature (n + (k + 1)) := .input (Fin.castAdd (k + 1) hole)
  let armed : Formula Boolean.signature (n + (k + 1)) := .input (Fin.natAdd n (Fin.last k))
  let differs := queryBit.xor holeBit
  have cost (f : Formula Boolean.signature (n + (k + 1))) :
      circuitGateCost f.toCircuit ≤ 3 * f.toCircuit.size := by
    have hSize := circuitSize_le_of_gateCount f.toCircuit (g := f.toCircuit.size) le_rfl
    rw [circuitSize_eq_ports_add_gateCost] at hSize
    omega
  have hOn : circuitGateCost (armed.and differs).toCircuit ≤ 18 :=
    (cost (armed.and differs)).trans (by simp [armed, differs, queryBit, holeBit, Formula.xor])
  have hStay : circuitGateCost (armed.and differs.not).toCircuit ≤ 21 :=
    (cost (armed.and differs.not)).trans (by simp [armed, differs, queryBit, holeBit, Formula.xor])
  have hQuery : circuitGateCost queryBit.toCircuit = 0 := rfl
  have hMux := gateCost_muxCircuit_le k
  have hGen := circuitGateCost_le_circuitSize G.step
  simp only [pathStep, select, seedPart, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_wiring, circuitGateCost_comapOutputs, Nat.add_zero, Nat.zero_add]
  change circuitGateCost (armed.and differs).toCircuit +
    (circuitGateCost queryBit.toCircuit + (circuitGateCost G.step + circuitGateCost G.step) +
      circuitGateCost (Boolean.muxCircuit k)) + circuitGateCost (Boolean.muxCircuit k) +
    circuitGateCost (armed.and differs.not).toCircuit ≤ _
  omega

private theorem cost_compilePath {n k i : ℕ} (G : def_gen k) (index : Fin G.wiringWidth → Fin n)
    (wires : PathWires n k i) :
    circuitGateCost (compilePath G.step index wires) ≤ i * (2 * circuitSize G.step + 18 * k + 50) := by
  induction i with
  | zero => rw [compilePath, seedPart, circuitGateCost_wiring, Nat.zero_mul]
  | succ i ih =>
    rw [compilePath, circuitGateCost_comp, Nat.succ_mul]
    exact (Nat.add_le_add (cost_pathStep G index ..) (ih wires.tail)).trans_eq (Nat.add_comm _ _)

private theorem expansionOutput_le {k : ℕ} (hk : 0 < k) (R : ℕ) :
    R ≤ (expansionNodes k R + 1) * k := by
  let cells := (R + k - 1) / k
  let n := 2 ^ Nat.clog 2 cells
  have hCells : cells ≤ n := Nat.le_pow_clog (by decide) _
  have ht : R ≤ cells * k := by
    change R ≤ (R + k - 1) / k * k
    have hDiv := Nat.mod_add_div (R + k - 1) k
    have hMod := Nat.mod_lt (R + k - 1) hk
    rw [Nat.mul_comm k] at hDiv
    omega
  change R ≤ (n - 1 + 1) * k
  rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]
  exact ht.trans (Nat.mul_le_mul_right _ hCells)

theorem size_prfEvaluationCircuit {k : ℕ} (G : def_gen k) (hk : 0 < k) (i R : ℕ) :
    circuitSize (prfEvaluationCircuit G i R) ≤
      (i + expansionNodes k R + 1) * (100 * (circuitSize G.step + 1)) := by
  let S := circuitSize G.step
  let J := expansionNodes k R
  have hPorts := ports_le_circuitSize G.step
  change G.wiringWidth + k + 2 * k ≤ S at hPorts
  have hStep := circuitGateCost_le_circuitSize G.step
  have hExpanded := (cost_sharedExpansionCircuit G hk R).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left J hStep) 1)
  change circuitGateCost (sharedExpansionCircuit G R) ≤ J * S + 1 at hExpanded
  have hPath := cost_compilePath G (prfIndexWire G.wiringWidth k i) (prfWires G.wiringWidth k i)
  change circuitGateCost (compilePath G.step (prfIndexWire G.wiringWidth k i)
    (prfWires G.wiringWidth k i)) ≤ i * (2 * S + 18 * k + 50) at hPath
  have hOutput : R ≤ (J + 1) * S :=
    (expansionOutput_le hk R).trans (Nat.mul_le_mul_left _ (by omega))
  have hSiblings : i * k ≤ i * S := Nat.mul_le_mul_left _ (by omega)
  have hPathLinear : i * (2 * S + 18 * k + 50) ≤ i * (50 * (S + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hCost : circuitGateCost (prfEvaluationCircuit G i R) =
      circuitGateCost (compilePath G.step (prfIndexWire G.wiringWidth k i) (prfWires G.wiringWidth k i)) +
        circuitGateCost (sharedExpansionCircuit G R) := by
    unfold prfEvaluationCircuit prfInit
    simp only [circuitGateCost_comp, circuitGateCost_append, circuitGateCost_wiring, Nat.add_zero, Nat.zero_add]
  have hGateCost : circuitGateCost (prfEvaluationCircuit G i R) ≤
      i * (2 * S + 18 * k + 50) + (J * S + 1) := by
    rw [hCost]
    exact Nat.add_le_add hPath hExpanded
  rw [circuitSize_eq_ports_add_gateCost]
  change (G.wiringWidth + (1 + (i + (k + i * k))) + i) + 2 * R +
      circuitGateCost (prfEvaluationCircuit G i R) ≤ (i + J + 1) * (100 * (S + 1))
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hJ : 2 * (J * S) ≤ J * (50 * (S + 1)) := by
    rw [show 2 * (J * S) = J * (2 * S) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hi : i * S + 2 * i ≤ i * (50 * (S + 1)) := by
    rw [show i * S + 2 * i = i * (S + 2) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hj : (J + 1) * S = J * S + S := by rw [Nat.add_mul, Nat.one_mul]
  have hStepScaleI : i * (100 * (S + 1)) = 2 * (i * (50 * (S + 1))) := by ring
  have hStepScaleJ : J * (100 * (S + 1)) = 2 * (J * (50 * (S + 1))) := by ring
  change i * _ + J * _ + _ ≥ _
  rw [hStepScaleI, hStepScaleJ]
  omega

end Obfuscation.FE1

end
