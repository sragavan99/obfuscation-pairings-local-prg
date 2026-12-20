module

public import Obfuscation.Lib.FE1.PaddedJointQuadDraws
public import Obfuscation.Lib.FE1.QuadraticCircuit
import Obfuscation.Lib.FE1.OrderQuadCodec
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
Checks uniform generator multiplication and row-major serialization for the
quadratic setup matrices.
Outside Lean: cslib-frontier's `bitsLow`,
`flatMapToBitsWithInput`, `computableInPolyTime_evalCircuitOutputs`,
`evalCircuitOutputs_code`, `BitString.lowBits_eq_ofFn`, and
`BitString.ofFn_blocksEquiv_symm`, Mathlib's `ZMod.val_natCast` and
`List.ofFn_eq_map`, and Lean's `List.flatten_flatten`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def jointQuadBracket (F : def_pairing) (s : PairingSide) (κ : ℕ) (description : List Bool) (a : ℕ) : List Bool :=
  let G : EncodedGroup F κ := ⟨BitString.ofList _ description⟩
  List.ofFn (evalCircuit (G.bracketCircuit s) (pairingNatWord _ (a % G.order)))

theorem jointQuadBracket_polyTime {α : Type} {enc : α ↪ List Bool} {F : def_pairing}
    {P : Theorem.PairingImplementation F} (valid : P.Valid) (s : PairingSide)
    {κ : α → ℕ} {D : α → List Bool} {a : α → ℕ}
    (hκ : ComputableInPolyTime κ enc encUnary) (hD : ComputableInPolyTime D enc encBits)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun p => jointQuadBracket F s (κ p) (D p) (a p)) enc encBits := by
  let G (p : α) : EncodedGroup F (κ p) := ⟨BitString.ofList _ (D p)⟩
  have hWidth := (computable_pairingWidths valid).2.1.comp hκ
  have hDescription : ComputableInPolyTime (fun p => List.ofFn (G p).description) enc encBits :=
    bitWordOfLength_polyTime ((computable_pairingWidths valid).1.comp hκ) hD
  have hOrder := EncodedGroup.computable_order valid hκ hDescription
  have hCode := (EncodedGroup.computable_specializedCodes valid s hκ hDescription).2.2
  have hScalar := bitsLow hWidth (binary_mod' ha hOrder)
  apply (computableInPolyTime_evalCircuitOutputs hCode hScalar).of_enc_eq
  intro p
  apply congrArg encBits
  simp only [jointQuadBracket, BitString.lowBits_eq_ofFn, evalCircuitOutputs_code]
  rfl

theorem jointQuadBracket_eq (F : def_pairing) (s : PairingSide) (κ : ℕ) (d : F.Desc κ) (a : ℕ) :
    jointQuadBracket F s κ (List.ofFn (F.encodeDesc κ d)) a =
      List.ofFn (F.encode s κ d (bracketElement F s κ d (a : F.Scalar κ d))) := by
  let G := EncodedGroup.ofDescription F κ d
  have hValue : (a : G.Scalar).val = a % G.order := ZMod.val_natCast _ _
  unfold jointQuadBracket
  simp only [BitString.ofList_ofFn]
  change List.ofFn (evalCircuit (G.bracketCircuit s) (pairingNatWord _ (a % G.order))) = _
  rw [← hValue, G.eval_bracketCircuit, EncodedGroup.ofDescription_bracket, map_natCast]

def jointQuadMatrixWord (rows cols : ℕ) (entry : ℕ → ℕ → List Bool) : List Bool :=
  (List.range rows).flatMap fun i => (List.range cols).flatMap (entry i)

theorem jointQuadMatrixWord_polyTime {α : Type} {enc : α ↪ List Bool}
    {rows cols : α → ℕ} {entry : (α × ℕ) × ℕ → List Bool}
    (hRows : ComputableInPolyTime rows enc encUnary) (hCols : ComputableInPolyTime cols enc encUnary)
    (hEntry : ComputableInPolyTime entry (encProd (encProd enc encUnary) encUnary) encBits) :
    ComputableInPolyTime (fun a => jointQuadMatrixWord (rows a) (cols a) (fun i j => entry ((a, i), j))) enc encBits :=
  flatMapToBitsWithInput (range.comp hRows)
    (flatMapToBitsWithInput (range.comp (hCols.comp (fst enc encUnary))) hEntry)

theorem jointQuadMatrixWord_eq (F : def_pairing) (s : PairingSide) (κ : ℕ) (d : F.Desc κ)
    {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) (F.Carrier s κ d)) (entry : ℕ → ℕ → List Bool)
    (hEntry : ∀ i j, entry i.val j.val = List.ofFn (F.encode s κ d (M i j))) :
    jointQuadMatrixWord rows cols entry = List.ofFn (encodeGroupMatrix F κ s d M) := by
  unfold jointQuadMatrixWord
  rw [show List.range rows = (List.finRange rows).map Fin.val by simp]
  simp only [List.flatMap_map]
  have hMatrix : encodeGroupMatrix F κ s d M = BitString.blocksEquiv.symm (fun k =>
      F.encode s κ d (M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)) := by
    rfl
  rw [hMatrix, BitString.ofFn_blocksEquiv_symm]
  have hWords : (fun k => List.ofFn (F.encode s κ d (M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))) =
      BitString.blocksEquiv.symm (fun i j => List.ofFn (F.encode s κ d (M i j))) := rfl
  rw [hWords, BitString.ofFn_blocksEquiv_symm, List.flatten_flatten, List.flatMap_def,
    ← List.ofFn_eq_map, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [show List.range cols = (List.finRange cols).map Fin.val by simp]
  simp only [List.flatMap_def, ← List.ofFn_eq_map, List.map_ofFn, Function.comp_apply]
  exact congrArg List.flatten (congrArg List.ofFn (funext (hEntry i)))

end Obfuscation.FE1

end
