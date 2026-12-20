module

public import Obfuscation.Lib.FE1.SelectorEntryPrinter

/-!
Checks that the local selector circuits can be chosen once, with verified
word evaluation, exact scalar evaluation and code generation, with size bounds uniform in the
public word widths.
Outside Lean: Lean's `Fin.append_left` and `Fin.append_right`, cslib's
`length_encProd`, and cslib-frontier's `length_encNat_le_of_lt_two_pow`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

structure Primitives where
  scalar : (op : ScalarArithmetic.Operation) → (a : ScalarArithmetic.Parameters) →
    def_circuit (ScalarArithmetic.inputWidth a) (ScalarArithmetic.outputWidth a)
  digit : (high : Bool) → (a : SelectorDigitCircuit.Parameters) →
    def_circuit (SelectorDigitCircuit.digitWidth a) (SelectorDigitCircuit.scalarWidth a)
  matrix : (a : SelectorRepairCircuit.Parameters) →
    def_circuit (SelectorRepairCircuit.matrixWidth a) (SelectorRepairCircuit.matrixWidth a)
  column : (a : SelectorRepairCircuit.Parameters) →
    def_circuit (SelectorRepairCircuit.columnWidth a) (SelectorRepairCircuit.columnWidth a)
  write : (width : ℕ) → def_circuit width (width + 1)
  bit : (a : SelectorRepairCircuit.Parameters) → def_circuit 1 a.1

namespace Primitives

variable (P : Primitives) {F : def_pairing} {κ : ℕ}

def draw (G : EncodedGroup F κ) (ell : ℕ) : def_circuit ell (F.scalarLength κ) :=
  P.scalar .reduce (ell, 0, F.scalarLength κ, G.order)

def scalarOp (op : ScalarArithmetic.Operation) (G : EncodedGroup F κ) :
    def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ) :=
  P.scalar op (F.scalarLength κ, F.scalarLength κ, F.scalarLength κ, G.order)

def weights (old next : EncodedGroup F κ) (ell : ℕ) : WeightCircuits (F.scalarLength κ) ell :=
  ⟨P.draw old ell, P.draw next ell, P.matrix (F.scalarLength κ, next.order), P.column (F.scalarLength κ, next.order)⟩

def shares (old : EncodedGroup F κ) (S : SelectionInstructions) : ShareCircuits F κ S :=
  ⟨P.scalarOp .mul old, P.scalarOp .add old, P.scalarOp .sub old,
    fun high d => P.digit high (F.scalarLength κ, S.digitWidth, old.order, d.val),
    fun side => P.write (F.elementLength side κ)⟩

def entries (next : EncodedGroup F κ) (S : SelectionInstructions) : EntryCircuits F κ S :=
  ⟨P.scalarOp .mul next, fun d => P.digit false (F.scalarLength κ, S.digitWidth, next.order, d.val),
    P.bit (F.scalarLength κ, next.order)⟩

structure Printers (P : Primitives) : Prop where
  scalar : ∀ op, ComputableInPolyTime (fun a => (P.scalar op a).code)
    ScalarArithmetic.parameterEncoding Boolean.encCode
  digit : ∀ high, ComputableInPolyTime (fun a => (P.digit high a).code)
    SelectorDigitCircuit.parameterEncoding Boolean.encCode
  matrix : ComputableInPolyTime (fun a => (P.matrix a).code) SelectorRepairCircuit.parameterEncoding Boolean.encCode
  column : ComputableInPolyTime (fun a => (P.column a).code) SelectorRepairCircuit.parameterEncoding Boolean.encCode
  write : ComputableInPolyTime (fun a => (P.write a).code) encUnary Boolean.encCode
  bit : ComputableInPolyTime (fun a => (P.bit a).code) SelectorRepairCircuit.parameterEncoding Boolean.encCode

structure Evaluation (P : Primitives) : Prop where
  draw : ∀ {F : def_pairing} {κ ell : ℕ} (G : EncodedGroup F κ) (x : def_bits ell),
    evalCircuit (P.draw G ell) x = scalarWord (G.draw x)
  scalar : ∀ {F : def_pairing} {κ : ℕ} (op : ScalarArithmetic.Operation)
    (G : EncodedGroup F κ), 0 < G.order → ∀ x y : G.Scalar,
      evalCircuit (P.scalarOp op G) (bitsAppend (scalarWord x) (scalarWord y)) = scalarWord (op.apply x y)
  digit : ∀ (high : Bool) {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)
    (S : SelectionInstructions) (d : SelectorDigit S.matchingCap) (x : def_bits S.digitWidth),
      evalCircuit (P.digit high (F.scalarLength κ, S.digitWidth, G.order, d.val)) x =
        scalarWord (SelectorDigitCircuit.digitValue high S.digitWidth
          (xorSelectorDigit d (BitString.equivFin _ x)).val : G.Scalar)
  matrix : ∀ {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ), 0 < G.order →
    ∀ A : Matrix (Fin 2) (Fin 2) G.Scalar,
      evalCircuit (P.matrix (F.scalarLength κ, G.order)) (SelectorRepairCircuit.matrixWord G A) =
        SelectorRepairCircuit.matrixWord G (repairSelectorMatrix A)
  column : ∀ {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ), 0 < G.order →
    ∀ x : Fin 2 → G.Scalar,
      evalCircuit (P.column (F.scalarLength κ, G.order)) (scalarRowWord x) =
        scalarRowWord (repairSelectorColumn x)
  write : ∀ {F : def_pairing} {κ : ℕ} (side : PairingSide) (word : def_bits (F.elementLength side κ)),
    evalCircuit (P.write (F.elementLength side κ)) word = selectorWriteEncodedElement F κ side word
  bit : ∀ {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ) (b : Bool),
    evalCircuit (P.bit (F.scalarLength κ, G.order)) (fun _ => b) = scalarWord (selectorBitValue b : G.Scalar)

theorem Evaluation.weights {P : Primitives} (h : P.Evaluation) (old next : EncodedGroup F κ)
    (hp : 0 < next.order) (ell : ℕ) : (P.weights old next ell).Valid old next :=
  ⟨h.draw old, h.draw next, h.matrix next hp, h.column next hp⟩

theorem Evaluation.shares {P : Primitives} (h : P.Evaluation) (old : EncodedGroup F κ)
    (hp : 0 < old.order) (S : SelectionInstructions) : (P.shares old S).Valid old :=
  ⟨h.scalar .mul old hp, h.scalar .add old hp, h.scalar .sub old hp,
    fun high d x => h.digit high old S d x, h.write⟩

theorem Evaluation.entries {P : Primitives} (h : P.Evaluation) (next : EncodedGroup F κ)
    (hp : 0 < next.order) (S : SelectionInstructions) : (P.entries next S).Valid next :=
  ⟨h.scalar .mul next hp, fun d x => h.digit false next S d x, h.bit next⟩

structure SizeBounds (P : Primitives) (K E : ℕ) : Prop where
  scalar : ∀ op (a : ScalarArithmetic.Parameters) w, ScalarArithmetic.modulus a < 2 ^ w →
    circuitSize (P.scalar op a) ≤ K * (2 * (ScalarArithmetic.inputWidth a + ScalarArithmetic.outputWidth a) + w + 4) ^ E
  digit : ∀ high (a : SelectorDigitCircuit.Parameters),
    circuitSize (P.digit high a) ≤ K *
      (SelectorDigitCircuit.digitWidth a + 2 * SelectorDigitCircuit.scalarWidth a +
        (SelectorDigitCircuit.parameterEncoding a).length + 1) ^ E
  matrix : ∀ (a : SelectorRepairCircuit.Parameters),
    circuitSize (P.matrix a) ≤ K * (3 * SelectorRepairCircuit.matrixWidth a +
      (SelectorRepairCircuit.parameterEncoding a).length + 1) ^ E
  column : ∀ (a : SelectorRepairCircuit.Parameters),
    circuitSize (P.column a) ≤ K * (3 * SelectorRepairCircuit.columnWidth a +
      (SelectorRepairCircuit.parameterEncoding a).length + 1) ^ E
  write : ∀ w, circuitSize (P.write w) ≤ K * (4 * w + 3) ^ E
  bit : ∀ (a : SelectorRepairCircuit.Parameters),
    circuitSize (P.bit a) ≤ K * (2 * a.1 + (SelectorRepairCircuit.parameterEncoding a).length + 2) ^ E

private theorem enlargeMonomial {k e K E x : ℕ} (hx : 1 ≤ x) (hk : k ≤ K) (he : e ≤ E) :
    k * x ^ e ≤ K * x ^ E :=
  Nat.mul_le_mul hk (Nat.pow_le_pow_right hx he)

theorem exists_certified_primitives :
    ∃ (P : Primitives) (K E : ℕ), P.Printers ∧ P.Evaluation ∧ P.SizeBounds K E ∧
      ∀ (op : ScalarArithmetic.Operation) (a : ScalarArithmetic.Parameters)
        (x : def_bits a.1) (y : def_bits a.2.1),
        evalCircuit (P.scalar op a) (bitsAppend x y) = pairingNatWord (ScalarArithmetic.outputWidth a)
          (op.residue (ScalarArithmetic.modulus a) (BitString.equivFin a.1 x).val (BitString.equivFin a.2.1 y).val) := by
  choose scalar KS ES hScalar sScalar eScalar using ScalarArithmetic.exists_bounded_circuit
  choose digit KD ED hDigit sDigit eDigit using SelectorDigitCircuit.exists_digitCircuit
  obtain ⟨mat, KM, EM, hMat, sMat, eMat⟩ := SelectorRepairCircuit.exists_matrixCircuit
  obtain ⟨col, KC, EC, hCol, sCol, eCol⟩ := SelectorRepairCircuit.exists_columnCircuit
  obtain ⟨write, KW, EW, hWrite, sWrite, eWrite⟩ := exists_selectorWriteElementCircuit
  obtain ⟨bit, KB, EB, hBit, sBit, eBit⟩ := exists_selectorBitScalarCircuit
  let P : Primitives := ⟨scalar, digit, mat, col, write, bit⟩
  let K := KS .reduce + KS .add + KS .sub + KS .mul + KD false + KD true + KM + KC + KW + KB
  let E := ES .reduce + ES .add + ES .sub + ES .mul + ED false + ED true + EM + EC + EW + EB
  refine ⟨P, K, E, ⟨hScalar, hDigit, hMat, hCol, hWrite, hBit⟩, ?_, ?_, eScalar⟩
  · refine ⟨?_, ?_, ?_, eMat, eCol, ?_, eBit⟩
    · intro F κ ell G x
      have hEq : bitsAppend x Fin.elim0 = x := by
        funext i
        exact Fin.append_left x Fin.elim0 (i : Fin ell)
      have h := eval_groupScalarDraw G (P.draw G ell) (fun u => eScalar .reduce
        (ell, 0, F.scalarLength κ, G.order) u Fin.elim0) x
      rwa [hEq] at h
    · intro F κ op G hp x y
      exact eval_groupScalarOp op G hp (P.scalarOp op G)
        (eScalar op (F.scalarLength κ, F.scalarLength κ, F.scalarLength κ, G.order)) x y
    · intro high F κ G S d x
      simpa only [SelectorDigitCircuit.digitWidth, pairingNatWord_decode] using eDigit high G d (BitString.equivFin _ x)
    · intro F κ side word
      exact eWrite F κ side word
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro op a w hw
      apply (sScalar op a w hw).trans (enlargeMonomial (by omega) ?_ ?_)
      all_goals cases op <;> dsimp [K, E] <;> omega
    · intro high a
      apply (sDigit high a).trans (enlargeMonomial (by omega) ?_ ?_)
      all_goals cases high <;> dsimp [K, E] <;> omega
    · intro a
      exact (sMat a).trans (enlargeMonomial (by omega) (by dsimp [K]; omega) (by dsimp [E]; omega))
    · intro a
      exact (sCol a).trans (enlargeMonomial (by omega) (by dsimp [K]; omega) (by dsimp [E]; omega))
    · intro w
      exact (sWrite w).trans (enlargeMonomial (by omega) (by dsimp [K]; omega) (by dsimp [E]; omega))
    · intro a
      exact (sBit a).trans (enlargeMonomial (by omega) (by dsimp [K]; omega) (by dsimp [E]; omega))

theorem exists_primitives : ∃ (P : Primitives) (K E : ℕ), P.Printers ∧ P.Evaluation ∧ P.SizeBounds K E := by
  obtain ⟨P, K, E, print, eval, size, _⟩ := exists_certified_primitives
  exact ⟨P, K, E, print, eval, size⟩

end Primitives

end Obfuscation.FE1.SelectorNetwork

end
