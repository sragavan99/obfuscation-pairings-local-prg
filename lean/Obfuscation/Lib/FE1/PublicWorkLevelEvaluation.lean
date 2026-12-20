module

public import Obfuscation.Lib.FE1.PublicWorkLevel
public import Obfuscation.Lib.FE1.PublicWorkQuadEvaluation

/-!
Checks the row and list scalars of a typed level and the ciphertext word
written after its quadratic and selector stages.
Outside Lean: Lean's list map and defaulted lookup equations and the
finite-index cast and composition rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits SelectorNetwork ScalarArithmetic Network

variable {C : Configuration} {I : Instance}

/-- The evaluation certificates of the circuit families used by a level. -/
structure LevelPrograms.Evaluates (P : LevelPrograms) : Prop where
  reduce : ∀ (a : Parameters) (x : def_bits a.1) (y : def_bits a.2.1),
    evalCircuit (P.reduce a) (bitsAppend x y) = pairingNatWord (outputWidth a)
      (Operation.reduce.residue (modulus a) (BitString.equivFin a.1 x).val (BitString.equivFin a.2.1 y).val)
  multiply : ∀ (a : Parameters) (x : def_bits a.1) (y : def_bits a.2.1),
    evalCircuit (P.multiply a) (bitsAppend x y) = pairingNatWord (outputWidth a)
      (Operation.mul.residue (modulus a) (BitString.equivFin a.1 x).val (BitString.equivFin a.2.1 y).val)
  selectors : P.selectors.Evaluation

namespace LevelInput

variable {n input : ℕ} (A : LevelInput C I n) (P : LevelPrograms) (N : Network input n)
  (E : EncryptionState C I) (t : Fin C.levels) (x : def_bits input)

/-- The original registers supply the tape, base products, and preceding entries. -/
structure Reads (A : LevelInput C I n) (regs : def_bits n) (E : EncryptionState C I) (t : Fin C.levels) : Prop where
  tapes : ∀ i, regs (A.tape i) = E.tape[i]?.getD false
  products : A.product.Reads regs E
  first : ∀ i b, regs ((A.first.getD i (fun _ => A.product.off)) b) = scalarWord ((E.incoming t).1[i]?.getD 0) b
  second : ∀ i b, regs ((A.second.getD i (fun _ => A.product.off)) b) = scalarWord ((E.incoming t).2[i]?.getD 0) b

theorem reads_root (ht : t.val = 0) (hFirst : A.first = []) (hSecond : A.second = [])
    (hTape : ∀ i, N.registers x (A.tape i) = E.tape[i]?.getD false)
    (hProduct : A.product.Reads (N.registers x) E) : A.Reads (N.registers x) E t := by
  have incoming : E.incoming t = ([], []) := by
    simp [EncryptionState.incoming, InstructionList.previousLevel, ht]
  refine ⟨hTape, hProduct, ?_, ?_⟩
  · simp [incoming, hFirst, hProduct.off, scalarWord, pairingNatWord]
  · simp [incoming, hSecond, hProduct.off, scalarWord, pairingNatWord]

theorem afterRowExtras_getD (extras : List (ScalarRefs C I n)) (off : Fin n) (i : ℕ)
    (b : Fin (C.pairing.scalarLength (C.groupIndex I))) :
    ((afterRowExtras extras).getD i (fun _ => batchInputWire off)) b =
      batchInputWire ((extras.getD i (fun _ => off)) b) := by
  simp only [afterRowExtras, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases extras[i]? <;> rfl

theorem quadInput_reads (hP : P.Evaluates) (h : A.Reads (N.registers x) E t) :
    (A.quadInput P E.pk t).Reads ((A.productNetwork P E.pk t N).registers x) (E.rows t)
      (E.firstList t (E.incoming t).1.toArray) (fun j => (E.secondList t (E.incoming t).2.toArray j).getD 0) := by
  have hProd := h.products.widen (le_batchWidth n (C.pairing.scalarLength (C.groupIndex I)) 6)
    ((A.rowNetwork_preserves P E.pk t N).registers x)
  constructor
  · intro a i
    funext b
    change (A.productNetwork P E.pk t N).registers x (batchInputWire (rowWire a i b)) = _
    rw [productNetwork, levelProducts, registers_batchInput]
    exact registers_rowBatch P.reduce (E.pk.quad t).group (C.scalarTapeWidth I)
      (E.pk.instructions.levels t).rowStart A.tape N x E.tape h.tapes
      (eval_powerBReduction P.reduce hP.reduce (E.pk.quad t).group) a i b
  · intro j
    funext b
    apply registers_firstScalarRefs P.products P.reduce E t A.afterRowProducts (A.rowNetwork P E.pk t N)
      x hProd (eval_powerBReduction P.reduce hP.reduce (E.pk.quad t).group)
    intro i bit
    rw [show A.afterRowProducts.off = batchInputWire A.product.off from rfl, afterRowExtras_getD]
    exact ((A.rowNetwork_preserves P E.pk t N).registers x _).trans (h.first i bit)
  · intro j
    funext b
    apply registers_secondScalarRefs P.products P.reduce E t A.afterRowProducts (A.rowNetwork P E.pk t N)
      x hProd (eval_powerBReduction P.reduce hP.reduce (E.pk.quad t).group)
    intro i bit
    rw [show A.afterRowProducts.off = batchInputWire A.product.off from rfl, afterRowExtras_getD]
    exact ((A.rowNetwork_preserves P E.pk t N).registers x _).trans (h.second i bit)

theorem registers_quadOriginalWire (pk : PublicKey C I) (i : Fin n) :
    (A.quadNetwork P pk t N).registers x (A.quadOriginalWire P pk t i) = N.registers x i := by
  unfold quadOriginalWire quadNetwork
  rw [Quadratic.Input.registers_fromInput, productNetwork, levelProducts, registers_batchInput,
    rowNetwork, rowBatch, registers_batchInput]

theorem ciphertextWires_eval (hP : P.Evaluates) (h : A.Reads (N.registers x) E t)
    (hOrder : 0 < (E.pk.quad t).group.order) :
    (A.ciphertextWires P E.pk t).map ((A.network P E.pk t N).registers x) = (E.levelCiphertext t).word := by
  have hRead := quadInput_reads A P N E t x hP h
  let Q := A.quadInput P E.pk t
  have hMul := Q.eval_quadMultiply (C := C) (I := I) P.multiply hP.multiply hOrder rfl
  have rel : (A.network P E.pk t N).registers x ∘
      (fun i => i.castLE (le_selectorFoldWidth (F := C.pairing) (κ := C.groupIndex I)
        (A.quadWidth P E.pk t) (outgoing E.pk t))) = (A.quadNetwork P E.pk t N).registers x := by
    funext i
    exact (A.network_preserves_quad P E.pk t N).registers x i
  calc
    _ = Q.wordWires.map ((A.quadNetwork P E.pk t N).registers x) := by
      unfold ciphertextWires
      rw [List.map_map, rel]
    _ = _ := Q.eval_wordWires (A.productNetwork P E.pk t N) x hRead hMul

theorem ciphertextWires_length (pk : PublicKey C I) :
    (A.ciphertextWires P pk t).length = PartialQuadWords.wordWidth C.pairing (C.groupIndex I)
      (pk.instructions.firstWidth (C := C) (I := I) t)
      (pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t) := by
  rw [ciphertextWires, List.length_map]
  exact (A.quadInput P pk t).length_wordWires

end LevelInput

end Obfuscation.FE1.PublicWorkNetwork

end
