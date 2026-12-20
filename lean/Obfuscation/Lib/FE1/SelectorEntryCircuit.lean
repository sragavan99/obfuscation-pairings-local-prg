module

public import Obfuscation.Lib.FE1.SelectorShareCircuit
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
Outside Lean: cslib-frontier's circuit composition and code composition
(`Circuit.eval_parallel`, `Circuit.computableInPolyTime_code_comp`,
`Circuit.computableInPolyTime_code_id`), its polynomial-time bit and natural operations
(`bitsGetDWithInput`, `bitsLow`, `binary_mod'`), and Mathlib's `ZMod.val_natCast`.
This file checks circuits for the two masked selector shares and for the scalar entries
in the two lists at the next level. It also checks the public indexing of written shares.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

variable {F : def_pairing} {κ r : ℕ}

/-- A low-share coordinate brackets the corresponding scalar exponent. -/
def selectorLowOutputCircuit (G : EncodedGroup F κ) (s : PairingSide) {n : ℕ}
    (A : def_circuit n (F.scalarLength κ)) : def_circuit n (F.elementLength s κ) :=
  (G.bracketCircuit s).comp A

/-- A high-share coordinate adds its bracketed exponent to the shared public row product. -/
def selectorHighOutputCircuit (G : EncodedGroup F κ) (s : PairingSide) {n : ℕ}
    (A : def_circuit n (F.scalarLength κ)) : def_circuit (F.elementLength s κ + n) (F.elementLength s κ) :=
  G.addCircuitOutputs s (Circuit.id Boolean.signature (F.elementLength s κ)) (selectorLowOutputCircuit G s A)

@[simp] theorem eval_selectorLowOutputCircuit (G : EncodedGroup F κ) (s : PairingSide) {n : ℕ}
    (A : def_circuit n (F.scalarLength κ)) (x : def_bits n) (a : G.Scalar)
    (hA : evalCircuit A x = scalarWord a) :
    evalCircuit (selectorLowOutputCircuit G s A) x = G.bracket s a := by
  simp only [selectorLowOutputCircuit, Circuit.eval_comp, hA, EncodedGroup.eval_bracketCircuit]

@[simp] theorem eval_selectorHighOutputCircuit (G : EncodedGroup F κ) (s : PairingSide) {n : ℕ}
    (A : def_circuit n (F.scalarLength κ)) (base : G.Word s) (x : def_bits n) (a : G.Scalar)
    (hA : evalCircuit A x = scalarWord a) :
    evalCircuit (selectorHighOutputCircuit G s A) (bitsAppend base x) = G.add s base (G.bracket s a) := by
  simp only [selectorHighOutputCircuit, EncodedGroup.eval_addCircuitOutputs,
    eval_selectorLowOutputCircuit G s A x a hA]
  rfl

theorem gateCost_selectorLowOutputCircuit_le (G : EncodedGroup F κ) (s : PairingSide) {n : ℕ}
    (A : def_circuit n (F.scalarLength κ)) :
    circuitGateCost (selectorLowOutputCircuit G s A) ≤ circuitGateCost A + F.gateBound κ + 4 := by
  rw [selectorLowOutputCircuit, circuitGateCost_comp]
  have h := (circuitGateCost_le_circuitSize (G.bracketCircuit s)).trans (G.circuitSize_bracketCircuit_le s)
  omega

theorem gateCost_selectorHighOutputCircuit_le (G : EncodedGroup F κ) (s : PairingSide) {n : ℕ}
    (A : def_circuit n (F.scalarLength κ)) :
    circuitGateCost (selectorHighOutputCircuit G s A) ≤ circuitGateCost A + 2 * F.gateBound κ + 6 := by
  simp only [selectorHighOutputCircuit, G.gateCost_addCircuitOutputs, Circuit.id, circuitGateCost_wiring, Nat.zero_add]
  have hLow := gateCost_selectorLowOutputCircuit_le G s A
  have hAdd := (circuitGateCost_le_circuitSize (G.addCircuit s)).trans (G.circuitSize_addCircuit_le s)
  omega

section UniformShares

variable {α : Type} {enc : α ↪ List Bool} {P : Theorem.PairingImplementation F}
    {index n : α → ℕ} {group : ∀ a, EncodedGroup F (index a)} {A : ∀ a, def_circuit (n a) (F.scalarLength (index a))}
    (valid : P.Valid) (hIndex : ComputableInPolyTime index enc encUnary)
    (hDescription : ComputableInPolyTime (fun a => List.ofFn (group a).description) enc encBits)
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime (fun a => (A a).code) enc Boolean.encCode)

include valid hIndex hDescription hn hA

theorem computable_selectorLowOutputCircuit (s : PairingSide) :
    ComputableInPolyTime (fun a => (selectorLowOutputCircuit (group a) s (A a)).code) enc Boolean.encCode := by
  obtain ⟨_, _, hBracket⟩ := EncodedGroup.computable_specializedCodes valid s hIndex hDescription
  exact Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hn) hBracket hA

theorem computable_selectorHighOutputCircuit (s : PairingSide) :
    ComputableInPolyTime (fun a => (selectorHighOutputCircuit (group a) s (A a)).code) enc Boolean.encCode := by
  obtain ⟨hAdd, _, _⟩ := EncodedGroup.computable_specializedCodes valid s hIndex hDescription
  have hW := ((computable_pairingWidths valid).2.2 s).comp hIndex
  exact EncodedGroup.computable_addCircuitOutputs s hW hn hAdd (Circuit.computableInPolyTime_code_id hW)
    (computable_selectorLowOutputCircuit valid hIndex hDescription hn hA s)

end UniformShares

/-- The exponent registers needed by the share circuits, written with the shifted digit
value used in the same slot as the frozen selector. -/
theorem selectorExponentArithmetic (G : EncodedGroup F κ) (row : Fin 2 → G.Scalar)
    (mask : G.Scalar × (Fin 2 → G.Scalar)) (guess shift : SelectorDigit r) :
    let digit := xorSelectorDigit guess shift
    let hi : G.Scalar := SelectorDigitCircuit.digitValue true (Bilinear.digitExponent r) digit.val
    let lo : G.Scalar := SelectorDigitCircuit.digitValue false (Bilinear.digitExponent r) digit.val
    selectorHighExponents row mask digit = (hi + mask.1, fun i => row i * hi + mask.2 i) ∧
    selectorLowExponents row mask digit = (lo - mask.1, fun i => row i * lo - mask.2 i) :=
  ⟨rfl, rfl⟩

theorem selectorEncodedHighShare_components (G : EncodedGroup F κ) (base : SelectorEncodedTriple F κ)
    (row : Fin 2 → G.Scalar) (mask : G.Scalar × (Fin 2 → G.Scalar)) (digit : SelectorDigit r) :
    let e := selectorHighExponents row mask digit
    selectorEncodedHighShare G base row mask digit =
      (G.add .two base.1 (G.bracket .two e.1), fun i => G.add .one (base.2 i) (G.bracket .one (e.2 i))) := rfl

theorem selectorEncodedLowShare_components (G : EncodedGroup F κ) (row : Fin 2 → G.Scalar)
    (mask : G.Scalar × (Fin 2 → G.Scalar)) (digit : SelectorDigit r) :
    let e := selectorLowExponents row mask digit
    selectorEncodedLowShare G row mask digit =
      (G.bracket .two e.1, fun i => G.bracket .one (e.2 i)) := rfl

/-- Multiply a generated digit scalar with a repaired matrix or column entry. -/
def selectorShiftedWeightCircuit {d w : ℕ} (D : def_circuit d w) (M : def_circuit (w + w) w) :
    def_circuit (d + w) w :=
  M.comp (D.parallel (Circuit.id Boolean.signature w))

theorem eval_selectorShiftedWeightCircuit (G : EncodedGroup F κ) {d : ℕ}
    (D : def_circuit d (F.scalarLength κ)) (M : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ))
    (hM : ∀ x y : G.Scalar, evalCircuit M (bitsAppend (scalarWord x) (scalarWord y)) = scalarWord (x * y))
    (x : def_bits d) (digit weight : G.Scalar) (hD : evalCircuit D x = scalarWord digit) :
    evalCircuit (selectorShiftedWeightCircuit D M) (bitsAppend x (scalarWord weight)) = scalarWord (digit * weight) := by
  simp only [selectorShiftedWeightCircuit, Circuit.eval_comp, Circuit.eval_parallel,
    Function.comp_def, Fin.append_left, Fin.append_right, Circuit.id, Circuit.eval_wiring]
  change evalCircuit M (bitsAppend (evalCircuit D x) (scalarWord weight)) = _
  rw [hD, hM]

theorem gateCost_selectorShiftedWeightCircuit {d w : ℕ} (D : def_circuit d w) (M : def_circuit (w + w) w) :
    circuitGateCost (selectorShiftedWeightCircuit D M) = circuitGateCost D + circuitGateCost M := by
  simp [selectorShiftedWeightCircuit, Circuit.parallel, Circuit.id]

theorem computable_selectorShiftedWeightCircuit {α : Type} {enc : α ↪ List Bool} {d w : α → ℕ}
    {D : ∀ a, def_circuit (d a) (w a)} {M : ∀ a, def_circuit (w a + w a) (w a)}
    (hd : ComputableInPolyTime d enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hD : ComputableInPolyTime (fun a => (D a).code) enc Boolean.encCode)
    (hM : ComputableInPolyTime (fun a => (M a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (selectorShiftedWeightCircuit (D a) (M a)).code) enc Boolean.encCode :=
  Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_add' hd hw)) hM
    (computable_circuitParallel hd hw hD (Circuit.computableInPolyTime_code_id hw))

private def selectorBitScalarList (q : SelectorRepairCircuit.Parameters × List Bool) : List Bool :=
  BitString.lowBits q.1.1 ((q.2.getD 0 false).toNat % q.1.2)

private theorem computable_selectorBitScalarList :
    ComputableInPolyTime selectorBitScalarList (encProd SelectorRepairCircuit.parameterEncoding encBits) encBits := by
  have h := fst SelectorRepairCircuit.parameterEncoding encBits
  have hb := bitsGetDWithInput (snd SelectorRepairCircuit.parameterEncoding encBits) (const 0) false
  exact bitsLow (fst' h) (binary_mod' ((of_finite Bool.toNat).comp hb) (snd' h))

/-- Each payload bit is encoded as the canonical zero or one in the next scalar field. -/
theorem exists_selectorBitScalarCircuit :
    ∃ (C : ∀ q : SelectorRepairCircuit.Parameters, def_circuit 1 q.1) (K E : ℕ),
      ComputableInPolyTime (fun q => (C q).code) SelectorRepairCircuit.parameterEncoding Boolean.encCode ∧
      (∀ q, circuitSize (C q) ≤ K * (2 * q.1 + (SelectorRepairCircuit.parameterEncoding q).length + 2) ^ E) ∧
      ∀ {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ) (b : Bool),
        evalCircuit (C (F.scalarLength κ, G.order)) (fun _ => b) = scalarWord (selectorBitValue b : G.Scalar) := by
  obtain ⟨C, K, E, hPrint, hSize, hEval⟩ := exists_widthCircuit (const 1)
    (ComputableInPolyTime.fst encUnary encNat) computable_selectorBitScalarList
    (fun _ _ _ => BitString.length_lowBits _ _)
  refine ⟨C, K, E, hPrint, fun q => ?_, ?_⟩
  · have h := hSize q
    have heq : 1 + 2 * q.1 + (SelectorRepairCircuit.parameterEncoding q).length + 1 =
        2 * q.1 + (SelectorRepairCircuit.parameterEncoding q).length + 2 := by omega
    rw [← heq]
    exact h
  · intro F' κ' G b
    apply List.ofFn_injective
    have h := hEval (F'.scalarLength κ', G.order) (fun _ => b)
    have eq : List.ofFn (fun _ : Fin 1 => b) = [b] := rfl
    rw [eq] at h
    cases b
    · simp only [selectorBitScalarList, List.getD_cons_zero, Bool.toNat_false, Nat.zero_mod,
        BitString.lowBits_eq_ofFn] at h
      simp only [selectorBitValue, Bool.false_eq_true, ite_false, scalarWord, ZMod.val_zero]
      exact h
    · rw [selectorBitScalarList, List.getD_cons_zero, Bool.toNat_true, BitString.lowBits_eq_ofFn] at h
      simp only [selectorBitValue, ite_true, scalarWord, ZMod.val_one_eq_one_mod]
      exact h

private theorem flatMap_block_get {α β : Type} (xs : List α) (f : α → List β) {n : ℕ}
    (length : ∀ a, (f a).length = n) (i j : ℕ) (hj : j < n) :
    (xs.flatMap f)[i * n + j]? = (xs[i]?).bind (fun a => (f a)[j]?) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero =>
      simpa only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_cons_zero, Option.bind_some] using
        (List.getElem?_append_left (l₁ := f a) (l₂ := xs.flatMap f) (by rwa [length]))
    | succ i =>
      have eq : (i + 1) * n + j = (f a).length + (i * n + j) := by
        rw [length, Nat.succ_mul]
        omega
      rw [List.flatMap_cons, eq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_cons_succ]
      exact ih i

private theorem finRange_getElem?_val {n : ℕ} (x : Fin n) : (List.finRange n)[x.val]? = some x := by
  rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
  rfl

private theorem selectorTripleOrder_get {g m : ℕ} (pair : Fin g × Fin m) :
    (selectorTripleOrder (List.finRange g) (List.finRange m))[pair.1.val * m + pair.2.val]? = some pair := by
  unfold selectorTripleOrder
  rw [flatMap_block_get _ _ (fun _ => by simp) _ _ pair.2.isLt, finRange_getElem?_val,
    Option.bind_some, List.getElem?_map, finRange_getElem?_val]
  rfl

private theorem selectorShareArray_get {α : Type} {g m r : ℕ}
    (make : Fin g × Fin m → SelectorDigit r → α) (pair : Fin g × Fin m) (guess : SelectorDigit r) :
    ((selectorTripleOrder (List.finRange g) (List.finRange m)).flatMap (fun x =>
      (List.finRange (Bilinear.digitBase r)).map (make x))).toArray[
        (pair.1.val * m + pair.2.val) * Bilinear.digitBase r + guess.val]? = some (make pair guess) := by
  rw [List.getElem?_toArray, flatMap_block_get _ _ (fun _ => by simp) _ _ guess.isLt,
    selectorTripleOrder_get, Option.bind_some, List.getElem?_map, finRange_getElem?_val]
  rfl

/-- The public row-major slot index selects the same group triple and guess as the
layout producing the cached shares. Consequently each emitted entry reads the
intended share, repaired weight, or fixed one. -/
theorem selectorEncodedEntries_eq_maps {ell : ℕ} (old next : EncodedGroup F κ) (S : SelectionInstructions)
    (words : SelectorDrawWords F κ S.matchingCap ell (Fin S.grids) (Fin S.matchings))
    (base : Fin S.grids × Fin S.matchings → SelectorEncodedTriple F κ) (row : Fin 2 → old.Scalar) :
    selectorEncodedEntries old next S words base row =
      ((S.leftOrder F κ).map (selectorLeftSlotValue words.decodedShifts (words.encodedMatrix next)
        (fun pair guess => selectorWriteEncodedShare F κ (selectorEncodedHighShare old (base pair) row
          (words.encodedMasks old pair) (xorSelectorDigit guess (words.decodedShifts pair).1)))),
        (S.rightOrder F κ).map (selectorRightSlotValue words.decodedShifts (words.encodedColumn next)
          (fun pair guess => selectorWriteEncodedShare F κ (selectorEncodedLowShare old row
            (words.encodedMasks old pair) (xorSelectorDigit guess (words.decodedShifts pair).2))))) := by
  unfold selectorEncodedEntries
  have lookup (pair : Fin S.grids × Fin S.matchings) (guess : SelectorDigit S.matchingCap) :=
    selectorShareArray_get (r := S.matchingCap) (fun pair guess =>
      (selectorWriteEncodedShare F κ (selectorEncodedHighShare old (base pair) row
        (words.encodedMasks old pair) (xorSelectorDigit guess (words.decodedShifts pair).1)),
        selectorWriteEncodedShare F κ (selectorEncodedLowShare old row (words.encodedMasks old pair)
          (xorSelectorDigit guess (words.decodedShifts pair).2)))) pair guess
  simp only [SelectionInstructions.digitBase, lookup, Option.getD_some]

end Obfuscation.FE1

end
