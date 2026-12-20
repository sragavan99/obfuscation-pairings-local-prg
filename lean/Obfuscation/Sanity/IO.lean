module

public import Obfuscation.Defs.IO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

private abbrev identityIO (lambda s n o : ℕ) : def_io lambda s n o :=
  ⟨s, 0, fun C _ => C⟩

private def deadGate (b : Bool) : BoundedCircuit 4 1 1 :=
  ⟨⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .input 0⟩, by change 4 ≤ 4; exact le_rfl⟩

private def equivalentPair : IOPair 4 1 1 :=
  ⟨deadGate false, deadGate true, rfl, fun _ => rfl⟩

private def gateCodeBit : Fin (codeLength 4 1 1) := ⟨47, by decide⟩

private def gateCodeTest : def_circuit (codeLength 4 1 1) 1 :=
  Circuit.wiring Boolean.signature (fun _ => gateCodeBit)

private theorem identityView (lambda s n o : ℕ) (C : BoundedCircuit s n o) :
    IOView (identityIO lambda s n o) C = PMF.pure (def_code C) := by
  change ((uniformBits 0).map (Function.const _ (def_code C))) = PMF.pure (def_code C)
  exact PMF.map_const _ _

-- def:io. The identity obfuscator has perfect correctness.
example : IOCorrect (identityIO 1 4 1 1) := fun _ _ _ => rfl

-- Its syntax exposes the otherwise unused gate, even to a projection test.
example : ¬IOSecure (identityIO 1 4 1 1) (codeLength 4 1 1 + 2) 0 := by
  intro h
  have hgap := h equivalentPair gateCodeTest (by change circuitSize gateCodeTest ≤ _; decide)
  change def_adv gateCodeTest (IOView (identityIO 1 4 1 1) (deadGate false))
    (IOView (identityIO 1 4 1 1) (deadGate true)) ≤ 0 at hgap
  rw [identityView, identityView] at hgap
  unfold def_adv testGame at hgap
  rw [PMF.pure_map, PMF.pure_map] at hgap
  change Game.advantage (PMF.pure false) (PMF.pure true) ≤ 0 at hgap
  rw [Game.advantage_comm] at hgap
  simp [Game.advantage_pure_false, Game.succProbability] at hgap

private def canonicalCircuit (atFalse atTrue : Bool) : BoundedCircuit 5 1 1 :=
  if atFalse = atTrue then ⟨constBitCircuit 1 atFalse, by cases atFalse <;> decide⟩
  else if atFalse then ⟨⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩, by decide⟩
  else ⟨Circuit.id Boolean.signature 1, by decide⟩

private theorem canonicalCircuit_eval (atFalse atTrue x : Bool) :
    evalCircuit (canonicalCircuit atFalse atTrue).val (fun _ => x) 0 =
      (if x then atTrue else atFalse) := by
  cases atFalse <;> cases atTrue <;> cases x <;> decide

private def canonicalIO : def_io 1 4 1 1 :=
  ⟨5, 0, fun C _ => canonicalCircuit
    (evalCircuit C.val (fun _ => false) 0) (evalCircuit C.val (fun _ => true) 0)⟩

example : IOSize canonicalIO (Polynomial.C (Polynomial.C 5)) := by
  simp [IOSize, canonicalIO]

example : ¬IOSize canonicalIO (Polynomial.C (Polynomial.C 4)) := by
  simp [IOSize, canonicalIO]

-- At this shape, the two truth-table entries determine a canonical equivalent circuit.
example (t : ℕ) : IOCorrect canonicalIO ∧ IOSecure canonicalIO t 0 := by
  constructor
  · intro C r x
    have hx : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
    rw [hx]
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    change evalCircuit (canonicalCircuit _ _).val (fun _ => x 0) 0 = _
    rw [canonicalCircuit_eval]
    cases x 0 <;> rfl
  · intro pair D _
    have hfalse := congrFun (pair.sameEval (fun _ => false)) 0
    have htrue := congrFun (pair.sameEval (fun _ => true)) 0
    have h : IOView canonicalIO pair.left = IOView canonicalIO pair.right := by
      unfold IOView canonicalIO
      change (uniformBits 0).map (fun _ => def_code (canonicalCircuit _ _)) =
        (uniformBits 0).map (fun _ => def_code (canonicalCircuit _ _))
      rw [hfalse, htrue]
    rw [h, def_adv, Game.advantage_self]

private def deadNot : BoundedCircuit 6 1 1 :=
  ⟨⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .input 0⟩, by decide⟩

private def deadAnd : BoundedCircuit 6 1 1 :=
  ⟨⟨.gate .empty ⟨.and, fun _ => .input 0⟩, fun _ => .input 0⟩, by decide⟩

-- The two circuits have the same gate count and function, with different circuit sizes.
example : deadNot.val.size = deadAnd.val.size ∧
    (∀ x, evalCircuit deadNot.val x = evalCircuit deadAnd.val x) ∧
    ¬ ∃ pair : IOPair 6 1 1, pair.left = deadNot ∧ pair.right = deadAnd := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  rintro ⟨pair, hleft, hright⟩
  have hsize := pair.sameSize
  rw [hleft, hright] at hsize
  exact (by decide : circuitSize deadNot.val ≠ circuitSize deadAnd.val) hsize

private noncomputable def canonicalIOFamily : IOFamily :=
  fun _ s _ _ => ⟨s, 0, fun C _ =>
    @Classical.epsilon _ ⟨C⟩ (fun C' => evalCircuit C'.val = evalCircuit C.val)⟩

example (lambda s n o : ℕ) : IOCorrect (canonicalIOFamily lambda s n o) := by
  intro C _ x
  exact congrFun (Classical.epsilon_spec
    (p := fun C' : BoundedCircuit s n o => evalCircuit C'.val = evalCircuit C.val) ⟨C, rfl⟩) x

-- Canonicalizing the function makes the two-stage views agree for every first-stage tape.
example (A : (lambda : ℕ) → IOAdversary canonicalIOFamily lambda) :
    NegligibleGap (fun lambda =>
      def_adv (A lambda).second ((A lambda).view false) ((A lambda).view true)) := by
  intro d
  refine ⟨0, fun lambda _ => ?_⟩
  have sameView : (A lambda).view false = (A lambda).view true := by
    unfold IOAdversary.view
    congr 1
    funext r
    dsimp only [IOView]
    have sameEval := funext ((A lambda).select r).pair.sameEval
    simp only [IOPair.select, Bool.false_eq_true, ↓reduceIte, canonicalIOFamily]
    rw [sameEval]
  change def_adv (A lambda).second ((A lambda).view false) ((A lambda).view true) ≤ _
  rw [sameView, def_adv, Game.advantage_self]
  exact zero_le

private abbrev stageOutput (pair : IOPair 4 1 1) : IOStageOutput 6 1 :=
  ⟨4, 1, 1, by decide, by decide, pair, fun _ => true⟩

private def constantWord (n : ℕ) {o : ℕ} (word : def_bits o) : def_circuit n o :=
  let low : Program Boolean.signature n 1 := .gate .empty ⟨.const false, Fin.elim0⟩
  ⟨low.gate ⟨.const true, Fin.elim0⟩, fun i => .gate (if word i then 1 else 0)⟩

private theorem constantWord_eval (n : ℕ) {o : ℕ} (word : def_bits o) (x : def_bits n) :
    evalCircuit (constantWord n word) x = word := by
  funext i
  cases h : word i <;> simp [constantWord, evalCircuit, Circuit.eval, h] <;> rfl

private abbrev stageTest (lambda : ℕ) (pair : IOPair 4 1 1) :
    IOAdversary identityIO lambda where
  shapeCap := 6
  stateLen := 1
  challengeCap := codeLength 4 1 1
  first := ⟨0, constantWord 0 (stageOutput pair).encode⟩
  select := fun _ => stageOutput pair
  firstSpec := fun _ => constantWord_eval _ _ _
  challengeFits := fun _ => Nat.le_refl _
  second := Circuit.wiring Boolean.signature (fun _ =>
    ⟨1 + 3 * (6 + 1) + gateCodeBit.val, by decide⟩)

-- def:io-target. The tape length is computable before the sampler draws any coins.
private theorem ioUniform_coinLength {O : IOFamily} (h : IOUniform O) :
    ComputableInPolyTime (fun (lambda, s, n, o) => (O lambda s n o).coins)
      (encProd encUnary (encProd encUnary (encProd encUnary encUnary))) encNat := by
  refine (h.2.listGetDWithInput (ComputableInPolyTime.const 1) 0).of_enc_eq ?_
  rintro ⟨lambda, s, n, o⟩
  rfl

-- Repeating the same program in both slots gives negligible gap for this family.
example : NegligibleGap (fun lambda =>
    let A := stageTest lambda ⟨deadGate true, deadGate true, rfl, fun _ => rfl⟩
    def_adv A.second (A.view false) (A.view true)) := by
  intro d
  refine ⟨0, fun lambda _ => ?_⟩
  change def_adv _ _ _ ≤ _
  have h : (stageTest lambda ⟨deadGate true, deadGate true, rfl, fun _ => rfl⟩).view false =
      (stageTest lambda ⟨deadGate true, deadGate true, rfl, fun _ => rfl⟩).view true := rfl
  rw [h, def_adv, Game.advantage_self]
  exact zero_le

private theorem stagedGap (lambda : ℕ) :
    let A := stageTest lambda equivalentPair
    def_adv A.second (A.view false) (A.view true) = 1 := by
  change def_adv _ (IOAdversary.view _ _) (IOAdversary.view _ _) = _
  rw [IOAdversary.view, IOAdversary.view]
  simp only [stageTest]
  change def_adv _
    ((uniformBits 0).bind fun _ => (IOView (identityIO lambda 4 1 1) (deadGate false)).map _)
    ((uniformBits 0).bind fun _ => (IOView (identityIO lambda 4 1 1) (deadGate true)).map _) = 1
  simp only [identityView, PMF.bind_const]
  unfold def_adv testGame
  simp only [PMF.pure_map]
  have hbit (b : Bool) :
      evalCircuit (stageTest lambda equivalentPair).second
        (bitsAppend (fun _ => true) (bitsAppend (stageOutput equivalentPair).header
          (Cslib.BitString.ofList (codeLength 4 1 1) (List.ofFn (def_code (deadGate b)))))) 0 = b := by
    rw [Cslib.BitString.ofList_ofFn]
    cases b <;> rfl
  rw [hbit false, hbit true]
  change Game.advantage (PMF.pure false) (PMF.pure true) = 1
  rw [Game.advantage_comm]
  simp [Game.advantage_pure_false, Game.succProbability]

-- Constant-size stages distinguish identity outputs at every security parameter.
example : ¬def_io_target identityIO := by
  intro target
  have negligible := target.2.2.2 (fun lambda => stageTest lambda equivalentPair) (by
    refine ⟨Polynomial.C 65536, fun lambda => ?_⟩
    rw [Polynomial.eval_C]
    change (stageTest 0 equivalentPair).size ≤ 65536
    decide)
  obtain ⟨onset, honset⟩ := negligible 1
  have impossible := honset (max onset 1) (Nat.le_max_left _ _)
  dsimp only at impossible
  rw [stagedGap] at impossible
  have hpos : (0 : ℝ≥0) < ((max onset 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast (Nat.lt_of_succ_le (Nat.le_max_right onset 1))
  have hlarge : (1 : ℝ≥0) < ((max onset 1 : ℕ) : ℝ≥0) + 1 := lt_add_of_pos_left 1 hpos
  have hsmall : ((((max onset 1 : ℕ) : ℝ≥0) + 1) ^ (1 : ℕ))⁻¹ < 1 := by
    rw [pow_one]
    exact inv_lt_one_of_one_lt₀ hlarge
  exact (not_le_of_gt hsmall) impossible

end Obfuscation.Sanity
