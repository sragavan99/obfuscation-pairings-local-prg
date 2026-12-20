module

public import Obfuscation.Lib.TrackC.QuadCircuitCalculus
public import Obfuscation.Lib.TrackC.BilateralScalarCircuit
import Obfuscation.Lib.CircuitSize
import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Common per-operation charge inside the frozen quadratic reduction allowance. -/
def quadProcessorUnit (P : def_pairing) (κ : ℕ) : ℕ :=
  P.gateBound κ + 1024 * (P.scalarLength κ + 1) ^ 4

/-- The processor input carries the public description as projections of its incoming bits. -/
structure QuadProcessor {α : Type} {n : ℕ} (P : def_pairing) (κ : ℕ) (src : α → def_bits n) where
  desc : α → P.Desc κ
  readDesc : QuadComputes src (fun x => P.encodeDesc κ (desc x)) 0

namespace QuadProcessor

variable {α : Type} {n : ℕ} {P : def_pairing} {κ : ℕ} {src : α → def_bits n}

abbrev Scalar (K : QuadProcessor P κ src) := fun x => P.Scalar κ (K.desc x)

abbrev Group (K : QuadProcessor P κ src) (s : PairingSide) :=
  fun x => P.Carrier s κ (K.desc x)

/-- A calculation whose output is canonically encoded in the public scalar field. -/
abbrev ScalarComputes (K : QuadProcessor P κ src) (f : (x : α) → K.Scalar x) (cost : ℕ) :=
  QuadComputes src (fun x => P.encodeScalar κ (K.desc x) (f x)) cost

/-- A calculation whose output is encoded in the designated group. -/
abbrev GroupComputes (K : QuadProcessor P κ src) (s : PairingSide)
    (f : (x : α) → K.Group s x) (cost : ℕ) :=
  QuadComputes src (fun x => P.encode s κ (K.desc x) (f x)) cost

variable (K : QuadProcessor P κ src)

private theorem scalarPow_le (b i : ℕ) (hi : i ≤ 4) : (b + 1) ^ i ≤ (b + 1) ^ 4 :=
  Nat.pow_le_pow_right (by omega) hi

private theorem scalarWord_le (b : ℕ) : b + 1 ≤ (b + 1) ^ 4 := by
  simpa only [pow_one] using scalarPow_le b 1 (by decide)

theorem orderComputes :
    QuadComputes src (fun x => pairingNatWord (P.scalarLength κ) (P.order κ (K.desc x)))
      (P.gateBound κ) := by
  simpa only [GroupComputes, Nat.zero_add, quadProcessorUnit] using K.readDesc.via_bounded (P.orderCircuit κ)
    ((gateCount_le_circuitSize _).trans (P.orderSize κ)) (fun x => P.orderCorrect κ (K.desc x))

theorem scalarCoin (coin : Fin (2 ^ (2 * P.scalarLength κ))) :
    K.ScalarComputes (fun x => quadScalarFromCoin (P.order κ (K.desc x)) coin)
      (quadProcessorUnit P κ) := by
  have h := K.orderComputes.via_bounded (scalarCoinCircuit (P.scalarLength κ) coin)
    ((gateCount_le_circuitSize _).trans (circuitSize_scalarCoinCircuit_le _ _))
    (fun x => eval_scalarCoinCircuit coin
      (by exact NeZero.pos (P.order κ (K.desc x))) ((P.format κ).orderFits _))
  apply h.budget
  unfold quadProcessorUnit
  obtain ⟨d, _⟩ := (P.setup κ).support_nonempty
  have hb : 1 ≤ P.scalarLength κ := by
    by_contra! hn
    have hb : P.scalarLength κ = 0 := by omega
    have hd : P.order κ d < 2 ^ (P.scalarLength κ) := (P.format κ).orderFits d
    have hp := P.orderFloor_le κ d
    rw [hb, pow_zero] at hd
    have := P.orderFloor_ge_two κ
    omega
  have hq : 2 ≤ (P.scalarLength κ + 1) ^ 2 := by nlinarith
  rw [show (P.scalarLength κ + 1)^4 = (P.scalarLength κ + 1)^2 *
    (P.scalarLength κ + 1)^2 by ring, ← Nat.mul_assoc]
  gcongr
  omega

theorem scalarZero : K.ScalarComputes (fun _ => 0) 0 :=
  QuadComputes.zero.eq_output (fun x => by
    funext i
    change false = (ZMod.val (0 : K.Scalar x)).testBit i
    simp)

theorem scalarOne : K.ScalarComputes (fun _ => 1) (quadProcessorUnit P κ) := by
  have h := (QuadComputes.const (src := src) (pairingNatWord (P.scalarLength κ) 1)).eq_output
    (f' := fun x => P.encodeScalar κ (K.desc x) 1) fun x => by
      have hp : (P.order κ (K.desc x)) ≠ 1 := by
        have hp := P.orderFloor_le κ (K.desc x)
        have hq := P.orderFloor_ge_two κ
        omega
      change pairingNatWord _ 1 = pairingNatWord _ (ZMod.val (1 : K.Scalar x))
      rw [ZMod.val_one'' hp]
  exact h.budget (by unfold quadProcessorUnit; have := scalarWord_le (P.scalarLength κ); omega)

private theorem scalarBinary {ca cc k : ℕ} (a c : (x : α) → K.Scalar x)
    (ha : K.ScalarComputes a ca) (hc : K.ScalarComputes c cc)
    (op : BitVec (P.scalarLength κ) → BitVec (P.scalarLength κ) →
      BitVec (P.scalarLength κ) → BitVec (P.scalarLength κ))
    (hop : ∀ (s : Set (BooleanFunction n)) (p a c : def_bits n → BitVec (P.scalarLength κ)),
      wordWires p ⊆ s → wordWires a ⊆ s → wordWires c ⊆ s → (fun _ => false) ∈ s →
        Synthesis interpretation s (wordWires fun x => op (p x) (a x) (c x)) k)
    (nk : k ≤ 1024 * (P.scalarLength κ + 1) ^ 4)
    (out : (x : α) → K.Scalar x)
    (hout : ∀ x, op (BitVec.ofNat (P.scalarLength κ) (P.order κ (K.desc x)))
      (quadScalarWord _ (a x)) (quadScalarWord _ (c x)) = quadScalarWord _ (out x)) :
    K.ScalarComputes out (ca + cc + quadProcessorUnit P κ) := by
  have h := quadCompute_scalarBinary _ _ _ K.orderComputes ha hc op hop
  apply (h.eq_output ?_).budget
  · unfold quadProcessorUnit
    omega
  · intro x
    funext i
    change (op (BitString.equivBitVec (pairingNatWord _ _))
      (BitString.equivBitVec (pairingNatWord _ (a x).val))
      (BitString.equivBitVec (pairingNatWord _ (c x).val))).getLsbD i = _
    simp only [quadEquivBitVec_natWord]
    change (op _ (quadScalarWord _ (a x)) (quadScalarWord _ (c x))).getLsbD i = _
    rw [hout x, quadScalarWord_bit]
    rfl

theorem scalarAdd {ca cc : ℕ} {a c : (x : α) → K.Scalar x}
    (ha : K.ScalarComputes a ca) (hc : K.ScalarComputes c cc) :
    K.ScalarComputes (fun x => a x + c x) (ca + cc + quadProcessorUnit P κ) :=
  K.scalarBinary a c ha hc quadWordAdd (fun _ => quadWordAdd_synthesis)
    (by have := scalarWord_le (P.scalarLength κ); omega) _ (fun x => quadWordAdd_correct ((P.format κ).orderFits _) (a x) (c x))

theorem scalarSub {ca cc : ℕ} {a c : (x : α) → K.Scalar x}
    (ha : K.ScalarComputes a ca) (hc : K.ScalarComputes c cc) :
    K.ScalarComputes (fun x => a x - c x) (ca + cc + quadProcessorUnit P κ) :=
  K.scalarBinary a c ha hc quadWordSub (fun _ => quadWordSub_synthesis)
    (by have := scalarWord_le (P.scalarLength κ); omega) _ (fun x => quadWordSub_correct ((P.format κ).orderFits _) (a x) (c x))

theorem scalarMul {ca cc : ℕ} {a c : (x : α) → K.Scalar x}
    (ha : K.ScalarComputes a ca) (hc : K.ScalarComputes c cc) :
    K.ScalarComputes (fun x => a x * c x) (ca + cc + quadProcessorUnit P κ) :=
  K.scalarBinary a c ha hc quadWordMul (fun _ => quadWordMul_synthesis)
    (by have := scalarPow_le (P.scalarLength κ) 2 (by decide); omega) _ (fun x => quadWordMul_correct ((P.format κ).orderFits _) (a x) (c x))

theorem scalarSum {ι : Type} [Fintype ι] {cost : ℕ} {f : ι → (x : α) → K.Scalar x}
    (h : ∀ i, K.ScalarComputes (f i) cost) :
    K.ScalarComputes (fun x => ∑ i, f i x) (Fintype.card ι * (cost + quadProcessorUnit P κ)) := by
  simpa only [Nat.add_zero] using QuadComputes.sum _ f K.scalarZero h
    (fun _ _ _ _ a b => K.scalarAdd a b)

/-- Testing a residue for zero reads only its canonical bits. -/
theorem isZero {ca : ℕ} {a : (x : α) → K.Scalar x} (ha : K.ScalarComputes a ca) :
    QuadComputes src (fun x (_ : Fin 1) => decide (a x = 0)) (ca + quadProcessorUnit P κ) := by
  obtain ⟨f, hf, he⟩ := ha
  let A := fun x => BitString.equivBitVec (f x)
  let s := (inputs n ∪ {fun _ => false}) ∪ quadWordBits f
  have hA (i : Fin (P.scalarLength κ)) : (fun x => (A x).getLsbD i) ∈ s := by
    simp only [A, BitString.getLsbD_equivBitVec]
    exact Or.inr ⟨i, rfl⟩
  have h := Synthesis.word_eq_const A hA (0 : BitVec (P.scalarLength κ))
  refine QuadComputes.budget (cost := ca + (2 * P.scalarLength κ + 1))
    (QuadComputes.of_bits (F := fun x (_ : Fin 1) => decide (A x = 0)) ?_ ?_) ?_
  · intro x
    funext _
    have hok : A (src x) = quadScalarWord _ (a x) := by
      simp only [A, he, def_pairing.encodeScalar, PairingFormat.encodeScalar,
        quadEquivBitVec_natWord, quadScalarWord]
    rw [hok]
    have hc := quadScalarWord_toNat (b := P.scalarLength κ)
      ((P.format κ).orderFits (K.desc x)).le (a x)
    have hzero : quadScalarWord (P.scalarLength κ) (a x) = 0 ↔ a x = 0 := by
      constructor
      · intro hz
        apply ZMod.val_injective (P.order κ (K.desc x))
        simpa [hz] using hc.symm
      · intro hz
        simp [hz, quadScalarWord]
    simp only [hzero]
  · refine hf.trans (h.mono Set.Subset.rfl ?_ le_rfl)
    rintro _ ⟨i, rfl⟩
    rfl
  · unfold quadProcessorUnit
    have hs := scalarWord_le (P.scalarLength κ)
    omega

/-- Fermat inversion before restoring the zero branch. -/
private theorem scalarInvOffZero {ca : ℕ} {a : (x : α) → K.Scalar x}
    (ha : K.ScalarComputes a ca) :
    QuadComputes src (fun x (i : Fin (P.scalarLength κ)) =>
      (quadWordInv (BitVec.ofNat (P.scalarLength κ) (P.order κ (K.desc x)))
        (quadScalarWord (P.scalarLength κ) (a x))).getLsbD i)
      (ca + quadProcessorUnit P κ) := by
  have h := quadCompute_scalarUnary _ _ K.orderComputes ha quadWordInv (fun _ => quadWordInv_synthesis)
  apply (h.eq_output ?_).budget
  · unfold quadProcessorUnit
    have := scalarPow_le (P.scalarLength κ) 3 (by decide)
    omega
  · intro x
    funext i
    simp only [def_pairing.encodeScalar, PairingFormat.encodeScalar, quadEquivBitVec_natWord,
      quadScalarWord]

/-- Field inversion including its value at zero. -/
theorem scalarInv {ca : ℕ} {a : (x : α) → K.Scalar x} (ha : K.ScalarComputes a ca) :
    K.ScalarComputes (fun x => (a x)⁻¹) (2 * ca + 3 * quadProcessorUnit P κ) := by
  have h := (K.isZero ha).mux QuadComputes.zero (K.scalarInvOffZero ha)
  apply (h.eq_output ?_).budget
  · unfold quadProcessorUnit
    have := scalarWord_le (P.scalarLength κ)
    omega
  · intro x
    by_cases hz : a x = 0
    · rw [show decide (a x = 0) = true from decide_eq_true hz, ite_eq_left rfl]
      dsimp only
      rw [hz, inv_zero]
      funext i
      change false = (ZMod.val (0 : K.Scalar x)).testBit i
      simp
    · rw [show decide (a x = 0) = false from decide_eq_false hz, ite_eq_right (by decide)]
      funext i
      rw [quadWordInv_correct ((P.format κ).orderFits _) hz, quadScalarWord_bit]
      rfl

theorem groupZero (s : PairingSide) :
    K.GroupComputes s (fun _ => 0) (quadProcessorUnit P κ) :=
  by
  simpa only [GroupComputes, Nat.zero_add, quadProcessorUnit] using
    K.readDesc.via_bounded (P.operations κ s).zero
      ((gateCount_le_circuitSize _).trans ((P.operations κ s).zeroSize.trans (Nat.le_add_right _ _)))
      (fun x => (P.operations κ s).zeroCorrect (K.desc x))

theorem groupAdd {s : PairingSide} {ca cb : ℕ} {a b : (x : α) → K.Group s x}
    (ha : K.GroupComputes s a ca) (hb : K.GroupComputes s b cb) :
    K.GroupComputes s (fun x => a x + b x) (ca + cb + quadProcessorUnit P κ) := by
  simpa only [GroupComputes, Nat.zero_add, quadProcessorUnit] using (K.readDesc.append (ha.append hb)).via_bounded (P.operations κ s).add
    ((gateCount_le_circuitSize _).trans ((P.operations κ s).addSize.trans (Nat.le_add_right _ _)))
    (fun x => (P.operations κ s).addCorrect (K.desc x) (a x) (b x))

theorem groupNeg {s : PairingSide} {c : ℕ} {a : (x : α) → K.Group s x}
    (ha : K.GroupComputes s a c) :
    K.GroupComputes s (fun x => -a x) (c + quadProcessorUnit P κ) := by
  simpa only [GroupComputes, Nat.zero_add, quadProcessorUnit] using (K.readDesc.append ha).via_bounded (P.operations κ s).neg
    ((gateCount_le_circuitSize _).trans ((P.operations κ s).negSize.trans (Nat.le_add_right _ _)))
    (fun x => (P.operations κ s).negCorrect (K.desc x) (a x))

theorem groupSmul {s : PairingSide} {ca cb : ℕ} {a : (x : α) → K.Scalar x}
    {b : (x : α) → K.Group s x} (ha : K.ScalarComputes a ca) (hb : K.GroupComputes s b cb) :
    K.GroupComputes s (fun x => a x • b x) (ca + cb + quadProcessorUnit P κ) := by
  simpa only [GroupComputes, Nat.zero_add, quadProcessorUnit] using (K.readDesc.append (ha.append hb)).via_bounded (P.operations κ s).smul
    ((gateCount_le_circuitSize _).trans ((P.operations κ s).smulSize.trans (Nat.le_add_right _ _)))
    (fun x => (P.operations κ s).smulCorrect (K.desc x) (a x) (b x))

theorem groupGenerator (s : PairingSide) :
    K.GroupComputes s (fun x => P.generator s κ (K.desc x)) (quadProcessorUnit P κ) := by
  simpa only [GroupComputes, Nat.zero_add, quadProcessorUnit] using K.readDesc.via_bounded (P.operations κ s).generator
    ((gateCount_le_circuitSize _).trans ((P.operations κ s).generatorSize.trans (Nat.le_add_right _ _)))
    (fun x => (P.operations κ s).generatorCorrect (K.desc x))

theorem bracket {ca : ℕ} (s : PairingSide) {a : (x : α) → K.Scalar x}
    (ha : K.ScalarComputes a ca) :
    K.GroupComputes s (fun x => bracketElement P s κ (K.desc x) (a x))
      (ca + 2 * quadProcessorUnit P κ) := by
  simpa only [bracketElement, two_mul, Nat.add_assoc] using K.groupSmul ha (K.groupGenerator s)

theorem groupSum {s : PairingSide} {ι : Type} [Fintype ι] {cost : ℕ}
    {f : ι → (x : α) → K.Group s x} (h : ∀ i, K.GroupComputes s (f i) cost) :
    K.GroupComputes s (fun x => ∑ i, f i x)
      (Fintype.card ι * (cost + quadProcessorUnit P κ) + quadProcessorUnit P κ) :=
  QuadComputes.sum _ f (K.groupZero s) h (fun _ _ _ _ a b => K.groupAdd a b)

end QuadProcessor

end Obfuscation

end
