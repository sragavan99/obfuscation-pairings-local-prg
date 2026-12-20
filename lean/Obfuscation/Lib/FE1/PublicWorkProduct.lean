module

public import Obfuscation.Lib.FE1.PublicWorkStep
public import Obfuscation.Lib.FE1.PublicWorkPowerB
import Obfuscation.Lib.FE1.PublicWorkLevelGroup
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.RowMajor
import Obfuscation.Lib.FE1.PRFSecurity

/-!
Outside Lean: cslib-frontier's `CircuitValue.exists_uniformCircuitFamily_exact`,
polynomial-time indexing, Boolean operations and list mapping. Uses
Mathlib's `finProdFinEquiv_apply_val` and finite list indexing.
Checks the public Boolean product with signed pointer inputs, its optional
input-share factor, and its conversion to a canonical scalar word.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM ComputableInPolyTime

private theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · simp

abbrev productInput (m : ℕ) := m * 2 + 1

def productArg {m : ℕ} (i : Fin m) (j : Fin 2) : Fin (productInput m) :=
  (finProdFinEquiv (i, j)).succ

theorem productArg_val {m : ℕ} (i : Fin m) (j : Fin 2) :
    (productArg i j).val = 1 + 2 * i.val + j.val := by
  simp only [productArg, Fin.val_succ, finProdFinEquiv_apply_val]
  omega

private def productWord (p : ℕ × List Bool) : List Bool :=
  [p.2.getD 0 false && (List.range p.1).all (fun i =>
    p.2.getD (1 + 2 * i) false == p.2.getD (2 + 2 * i) false)]

private theorem computable_productWord :
    ComputableInPolyTime productWord (encProd encUnary encBits) encBits := by
  let enc := encProd encUnary encBits
  let P := fst enc encUnary
  let i := unary_mul' (const 2) (snd enc encUnary)
  let left := bitsGetDWithInput P.snd' (unary_add' (const 1) i) false
  let right := bitsGetDWithInput P.snd' (unary_add' (const 2) i) false
  have cmp := (of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 == p.2)).comp (left.prod right)
  have tests := allWithInput (test := fun p i => p.2.getD (1 + 2 * i) false == p.2.getD (2 + 2 * i) false)
    (range.comp (fst encUnary encBits)) cmp
  exact (of_finite (fun b : Bool => [b])).comp
    (bool_and' (bitsGetDWithInput (snd encUnary encBits) (const 0) false) tests)

/-- One product circuit for each pointer count, with a single active bit. -/
structure ProductCircuits where
  circuit (m : ℕ) : def_circuit (productInput m) 1
  gatePolynomial : Polynomial ℕ
  uniform : ComputableInPolyTime (fun m => (circuit m).code) encUnary Boolean.encCode
  size (m : ℕ) : (circuit m).size ≤ gatePolynomial.eval m
  eval (m : ℕ) (x : def_bits (productInput m)) :
    evalCircuit (circuit m) x 0 =
      (x 0 && (List.finRange m).all (fun i => x (productArg i 0) == x (productArg i 1)))

theorem exists_productCircuits : Nonempty ProductCircuits := by
  have hN : ComputableInPolyTime productInput encUnary encUnary :=
    unary_add' (unary_mul' id' (const 2)) (const 1)
  obtain ⟨Q, P, hQ, hSize, hEval⟩ :=
    Complexity.CircuitValue.exists_uniformCircuitFamily_exact hN (const 1) computable_productWord (fun _ _ _ => rfl)
  refine ⟨⟨Q, P, hQ, fun m => ?_, fun m x => ?_⟩⟩
  · simpa only [encUnary_apply, List.length_replicate] using hSize m
  have w := (Complexity.evalCircuitOutputs_code (Q m) x).symm.trans
    (hEval m (List.ofFn x) List.length_ofFn)
  have zero : (List.ofFn x).getD 0 false = x 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [productInput]), List.getElem_ofFn]
    rfl
  have atArg (i : Fin m) (j : Fin 2) :
      (List.ofFn x).getD (1 + 2 * i.val + j.val) false = x (productArg i j) := by
    rw [← productArg_val i j, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (productArg i j).isLt), List.getElem_ofFn]
  have hEval' : evalCircuit (Q m) x 0 =
      ((List.ofFn x).getD 0 false && (List.range m).all (fun i =>
        (List.ofFn x).getD (1 + 2 * i) false == (List.ofFn x).getD (2 + 2 * i) false)) := by
    rw [show List.ofFn ((Q m).eval Boolean.interpretation x) = [evalCircuit (Q m) x 0] by
      simp only [evalCircuit, List.ofFn_succ, List.ofFn_zero]] at w
    exact (List.cons.inj w).1
  rw [hEval', zero, range_eq_finRange, List.all_map]
  apply congrArg (x 0 && ·)
  apply List.all_congr rfl
  intro i
  have first : (List.ofFn x).getD (1 + 2 * i.val) false = x (productArg i 0) :=
    atArg i 0
  have second : (List.ofFn x).getD (2 + 2 * i.val) false = x (productArg i 1) := by
    rw [show 2 + 2 * i.val = 1 + 2 * i.val + (1 : Fin 2).val by omega]
    exact atArg i 1
  rw [Function.comp_apply, first, second]

theorem ProductCircuits.gateCost_le (Q : ProductCircuits) (m : ℕ) :
    circuitGateCost (Q.circuit m) ≤ 3 * Q.gatePolynomial.eval m := by
  have h := circuitSize_le_of_gateCount (Q.circuit m) (Q.size m)
  rw [circuitSize_eq_ports_add_gateCost] at h
  omega

/-- A bit value and its required polarity. Invalid pointers can use a false register. -/
abbrev PointerWire (n : ℕ) := Fin n × Bool

abbrev productJob (Q : ProductCircuits) {n : ℕ} (zero one active : Fin n)
    (pointer : BitPointer → PointerWire n) (P : BitProduct) : Step n 1 :=
  { inputs := productInput P.pointers.length
    wires := Fin.cases (if P.active then active else zero) fun x =>
      let (i, j) := finProdFinEquiv.symm x
      let term := pointer (P.pointers.get i)
      if j = 0 then term.1 else if term.2 then one else zero
    circuit := Q.circuit P.pointers.length }

theorem eval_productJob (Q : ProductCircuits) {n : ℕ} (zero one active : Fin n)
    (pointer : BitPointer → PointerWire n) (P : BitProduct) (r : def_bits n)
    (hZero : r zero = false) (hOne : r one = true)
    (read : BitPointer → Bool) (hRead : ∀ p ∈ P.pointers,
      (r (pointer p).1 == (pointer p).2) = read p) :
    (productJob Q zero one active pointer P).evaluate r 0 = (r active && P.value read) := by
  change evalCircuit (Q.circuit P.pointers.length) (r ∘ (productJob Q zero one active pointer P).wires) 0 = _
  rw [Q.eval]
  let check (p : BitPointer) :=
    let term := pointer p
    r term.1 == r (if term.2 then one else zero)
  have hChecks : P.pointers.all check = P.pointers.all read := by
    have eq (p : BitPointer) (hp : p ∈ P.pointers) : check p = read p := by
      let term := pointer p
      have sign : r (if term.2 then one else zero) = term.2 := by
        cases term.2 <;> simp [hZero, hOne]
      exact (congrArg (fun b => r term.1 == b) sign).trans (hRead _ hp)
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor <;> intro h p hp
    · rw [← eq p hp]
      exact h p hp
    · rw [eq p hp]
      exact h p hp
  have hOfFn : (List.finRange P.pointers.length).map P.pointers.get = P.pointers := by
    rw [List.finRange, List.map_ofFn]
    exact List.ofFn_getElem
  have hAll :
      ((List.finRange P.pointers.length).all fun i => check (P.pointers.get i)) = P.pointers.all read := by
    change ((List.finRange P.pointers.length).all (check ∘ P.pointers.get)) = _
    rw [← List.all_map, hOfFn, hChecks]
  have bits (i : Fin P.pointers.length) :
      ((r ∘ (productJob Q zero one active pointer P).wires) (productArg i 0) ==
        (r ∘ (productJob Q zero one active pointer P).wires) (productArg i 1)) =
        check (P.pointers.get i) := by
    have h : (1 : Fin 2) ≠ 0 := by decide
    simp only [Function.comp_apply, productJob, productArg, Fin.cases_succ, Equiv.symm_apply_apply,
      ite_true, h, ite_false, check]
  rw [show (fun i => (r ∘ (productJob Q zero one active pointer P).wires) (productArg i 0) ==
       (r ∘ (productJob Q zero one active pointer P).wires) (productArg i 1)) =
       (fun i => check (P.pointers.get i)) from funext bits, hAll]
  change (r (if P.active then active else zero) && P.pointers.all read) = _
  rw [BitProduct.value]
  cases P.active <;> simp [hZero]

def scalarBitCircuit (R : ScalarFamily) {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ) :
    def_circuit 1 (F.scalarLength κ) := R (powerBParameters G 1)

theorem eval_scalarBitCircuit (R : ScalarFamily) {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)
    (hR : ∀ x : def_bits 1, evalCircuit (R (powerBParameters G 1)) x =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin 1 x).val % G.order)) (b : Bool) :
    evalCircuit (scalarBitCircuit R G) (fun _ => b) = scalarWord (if b then (1 : G.Scalar) else 0) := by
  refine (hR (fun _ => b)).trans ?_
  have hbit : (BitString.equivFin 1 (fun _ => b)).val = b.toNat := by
    let bit : Fin (2 ^ 1) := ⟨b.toNat, by cases b <;> decide⟩
    have eq : BitString.equivFin 1 (fun _ => b) = bit := by
      apply (BitString.equivFin 1).symm.injective
      rw [Equiv.symm_apply_apply]
      funext i
      rw [BitString.equivFin_symm_apply]
      rw [show i = 0 from Subsingleton.elim _ _]
      cases b <;> decide
    exact congrArg Fin.val eq
  rw [hbit]
  have scalar : (if b then (1 : G.Scalar) else 0) = (b.toNat : ZMod G.order) := by cases b <;> simp
  rw [scalar]
  exact congrArg (pairingNatWord (F.scalarLength κ)) (ZMod.val_natCast G.order b.toNat).symm

def scalarProductJob (Q : ProductCircuits) (R : ScalarFamily) {F : def_pairing} {κ n : ℕ}
    (G : EncodedGroup F κ) (zero one active : Fin n)
    (pointer : BitPointer → PointerWire n) (P : BitProduct) : Step n (F.scalarLength κ) :=
  (productJob Q zero one active pointer P).serial (scalarBitCircuit R G)

theorem eval_scalarProductJob (Q : ProductCircuits) (R : ScalarFamily) {F : def_pairing}
    {κ n : ℕ} (G : EncodedGroup F κ) (zero one active : Fin n)
    (pointer : BitPointer → PointerWire n) (P : BitProduct) (r : def_bits n)
    (hZero : r zero = false) (hOne : r one = true) (read : BitPointer → Bool)
    (hRead : ∀ p ∈ P.pointers, (r (pointer p).1 == (pointer p).2) = read p)
    (hR : ∀ x : def_bits 1, evalCircuit (R (powerBParameters G 1)) x =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin 1 x).val % G.order)) :
    (scalarProductJob Q R G zero one active pointer P).evaluate r =
      scalarWord (if r active && P.value read then (1 : G.Scalar) else 0) := by
  rw [scalarProductJob, Step.evaluate_serial]
  have v : (productJob Q zero one active pointer P).evaluate r = fun _ => r active && P.value read := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact eval_productJob Q zero one active pointer P r hZero hOne read hRead
  rw [v, eval_scalarBitCircuit R G hR]

theorem gateCost_scalarProductJob_le (Q : ProductCircuits) (R : ScalarFamily) {F : def_pairing}
    {κ n bound : ℕ} (G : EncodedGroup F κ) (zero one active : Fin n)
    (pointer : BitPointer → PointerWire n) (P : BitProduct) (hP : P.pointers.length ≤ bound) :
    circuitGateCost (scalarProductJob Q R G zero one active pointer P).circuit ≤
      3 * Q.gatePolynomial.eval bound + circuitGateCost (scalarBitCircuit R G) := by
  rw [scalarProductJob, Step.gateCost_serial]
  exact Nat.add_le_add_right ((Q.gateCost_le _).trans
    (Nat.mul_le_mul_left 3 (evalNatPolynomial_monotone Q.gatePolynomial hP))) _

abbrev RawPointerWire := ℕ × Bool
abbrev rawPointerWireEncoding : RawPointerWire ↪ List Bool := encProd encNat encBool

def productRawWires (off on active : ℕ) (factors : List RawPointerWire) : List ℕ :=
  active :: factors.flatMap (fun p => [p.1, if p.2 then on else off])

def scalarProductRawJob (Q : ProductCircuits) (scalarCode : RawCode) (off on active : ℕ)
    (factors : List RawPointerWire) : RawStep :=
  (productRawWires off on active factors,
    Circuit.compCode (productInput factors.length) scalarCode (Q.circuit factors.length).code)

theorem raw_scalarProductJob (Q : ProductCircuits) (R : ScalarFamily) {F : def_pairing} {κ n : ℕ}
    (G : EncodedGroup F κ) (zero one active : Fin n)
    (pointer : BitPointer → PointerWire n) (P : BitProduct) :
    (scalarProductJob Q R G zero one active pointer P).raw =
      scalarProductRawJob Q (scalarBitCircuit R G).code zero.val one.val
        (if P.active then active.val else zero.val)
        (P.pointers.map (fun p => ((pointer p).1.val, (pointer p).2))) := by
  apply Prod.ext
  · change List.ofFn (fun j : Fin (productInput P.pointers.length) =>
      ((productJob Q zero one active pointer P).wires j).val) = _
    rw [List.ofFn_succ]
    change (if P.active then active else zero).val :: _ = _
    simp only [scalarProductRawJob, productRawWires, List.cons.injEq]
    refine ⟨by split <;> rfl, ?_⟩
    let term (p : BitPointer) (j : Fin 2) := if j = 0 then (pointer p).1.val else
      (if (pointer p).2 then one.val else zero.val)
    have wiresEq :
        (fun i : Fin (P.pointers.length * 2) => ((productJob Q zero one active pointer P).wires i.succ).val) =
        (fun i => term (P.pointers.get (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2) := by
      funext i
      simp only [Fin.cases_succ, term]
      split
      · rfl
      · split <;> rfl
    rw [wiresEq, ← List.flatMap_ofFn_prod (fun (i : Fin P.pointers.length) (j : Fin 2) => term (P.pointers.get i) j)]
    have wire (p : BitPointer) : List.ofFn (term p) = [(pointer p).1.val,
        if (pointer p).2 then one.val else zero.val] := by
      simp only [List.ofFn_succ, List.ofFn_zero, term]
      rfl
    simp only [wire, List.flatMap_map]
    have h : (List.finRange P.pointers.length).map P.pointers.get = P.pointers := by
      rw [List.finRange, List.map_ofFn]
      exact List.ofFn_getElem
    calc
      _ = ((List.finRange P.pointers.length).map P.pointers.get).flatMap (fun p =>
        [(pointer p).1.val, if (pointer p).2 then one.val else zero.val]) := by
          rw [List.flatMap_map]
      _ = _ := by rw [h]
  · simp only [scalarProductJob, scalarProductRawJob, Step.raw, Step.serial, Circuit.code_comp]
    rw [List.length_map]

abbrev ProductPrinterInput := (ℕ × ℕ × ℕ) × RawCode × List RawPointerWire
abbrev productPrinterEncoding : ProductPrinterInput ↪ List Bool :=
  encProd (encProd encNat (encProd encNat encNat))
    (encProd Boolean.encCode (encList rawPointerWireEncoding))

theorem computable_scalarProductRawJob (Q : ProductCircuits) :
    ComputableInPolyTime (fun p : ProductPrinterInput =>
      scalarProductRawJob Q p.2.1 p.1.1 p.1.2.1 p.1.2.2 p.2.2)
      productPrinterEncoding rawStepEncoding := by
  let input := productPrinterEncoding
  let outer := fst input rawPointerWireEncoding
  let sign := (snd input rawPointerWireEncoding).snd'
  let literal := (snd input rawPointerWireEncoding).fst'
  let zero := outer.fst'.fst'
  let one := outer.fst'.snd'.fst'
  have bit := sign.ite one zero
  have row := cons' literal (cons' bit (const []))
  have tail := flatMapWithInput (f := fun p x => [x.1, if x.2 then p.1.2.1 else p.1.1])
    (snd (encProd encNat (encProd encNat encNat)) (encProd Boolean.encCode (encList rawPointerWireEncoding))).snd'
    row
  have inputData : ComputableInPolyTime (fun p : ProductPrinterInput => p) input input := id'
  have wires := cons' inputData.fst'.snd'.snd' tail
  have m := (length_list rawPointerWireEncoding).comp inputData.snd'.snd'
  have total := unary_add' (unary_mul' m (const 2)) (const 1)
  exact wires.prod (Circuit.computableInPolyTime_compCode (unary_to_binary.comp total)
    inputData.snd'.fst' (Q.uniform.comp m))

end Obfuscation.FE1.PublicWorkNetwork

end
