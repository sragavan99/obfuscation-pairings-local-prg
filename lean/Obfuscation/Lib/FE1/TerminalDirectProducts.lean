module

public import Obfuscation.Lib.FE1.TerminalProductCanonical
public import Obfuscation.Lib.FE1.TerminalProductObservations
import Obfuscation.Lib.Bilinear.TileSymbolic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `mapWithInput`, `flatMapWithInput`, and unary
`range`, and Mathlib's `Fintype.prod_equiv`, `List.ofFn_mul`, and finite index
arithmetic. Checks the direct-regime products in the frozen root/row/column order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalDirectInput (A : Type) := (A × TerminalAddressTable) × (ℕ × ℕ) × List RawPointer
abbrev TerminalDirectInputEncoding {A : Type} (enc : A ↪ List Bool) :=
  encProd (encProd enc TerminalAddressTableEncoding)
    (encProd (encProd encUnary encUnary) (encList rawPointerEncoding))

def terminalDirectProducts {A : Type} (levels t : ℕ) (literal : TerminalLiteralQuery A → RawPointer)
    (p : TerminalDirectInput A) : List RawProduct × List (Option RawProduct) :=
  if t = 0 then
    ([(true, [])], (List.range p.2.1.1).flatMap fun root =>
      (List.range p.2.1.2).flatMap fun row => (List.range p.2.1.2).map fun col =>
        some (terminalCanonicalProduct p.2.2 (some (terminalRowFactors levels literal (p.1, root, 0, row, col)))))
  else ([], [])

theorem terminalDirectProducts_polyTime {A : Type} {enc : A ↪ List Bool} (levels t : ℕ)
    {literal : TerminalLiteralQuery A → RawPointer}
    (hLiteral : ComputableInPolyTime literal (TerminalLiteralQueryEncoding enc) rawPointerEncoding) :
    ComputableInPolyTime (terminalDirectProducts levels t literal) (TerminalDirectInputEncoding enc)
      TerminalProductListsEncoding := by
  by_cases ht : t = 0
  · unfold terminalDirectProducts
    simp only [ite_eq_left ht]
    let input := TerminalDirectInputEncoding enc
    let rootInput := encProd input encUnary
    let rowInput := encProd rootInput encUnary
    let colInput := encProd rowInput encUnary
    let h := id' (encIn := colInput)
    let base := h.fst'.fst'.fst'
    let root := h.fst'.fst'.snd'
    let row := h.fst'.snd'
    let col := h.snd'
    have query := base.fst'.prod (root.prod ((const (encOut := encUnary) 0).prod (row.prod col)))
    have factors := (terminalRowFactors_polyTime levels hLiteral).comp query
    have term := (optionSome (encList rawPointerEncoding)).comp factors
    have product := terminalCanonicalProduct_polyTime.comp (base.snd'.snd'.prod term)
    have termOption := (optionSome rawProductEncoding).comp product
    let f := fun (x : (TerminalDirectInput A × ℕ) × ℕ) (col : ℕ) =>
      some (terminalCanonicalProduct x.1.1.2.2
        (some (terminalRowFactors levels literal (x.1.1.1, x.1.2, 0, x.2, col))))
    have cols := mapWithInput (f := f) (encB := encSilentOption rawProductEncoding)
      (range.comp (id' (encIn := rowInput)).fst'.fst'.snd'.fst'.snd') termOption
    let g := fun (x : TerminalDirectInput A × ℕ) (row : ℕ) =>
      (List.range x.1.2.1.2).map (f (x, row))
    have rows := flatMapWithInput (f := g)
      (range.comp (id' (encIn := rootInput)).fst'.snd'.fst'.snd') cols
    have roots := flatMapWithInput
      (f := fun (x : TerminalDirectInput A) root => (List.range x.2.1.2).flatMap (g (x, root)))
      (range.comp (id' (encIn := input)).snd'.fst'.fst') rows
    exact (const [(true, [])]).prod roots
  · unfold terminalDirectProducts
    simpa only [ite_eq_right ht] using
      (const (encIn := TerminalDirectInputEncoding enc) (encOut := TerminalProductListsEncoding) ([], []))

private theorem ofFn_prod {U : Type} {a b : ℕ} (f : Fin (a * b) → U) :
    List.ofFn f = (List.finRange a).flatMap (fun i => (List.finRange b).map (fun j => f (finProdFinEquiv (i, j)))) := by
  rw [List.ofFn_mul, List.ofFn_eq_map]
  change (List.finRange a).flatMap _ = _
  apply List.flatMap_congr
  intro i _
  rw [List.ofFn_eq_map]
  congr 1
  funext j
  congr 1
  simp [Fin.ext_iff, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

namespace DescentPlan

variable {k M m roots n : ℕ} (D : DescentPlan k M m roots n)

theorem terminalDirectProducts_eq (hd : D.direct = true) (t : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) :
    terminalDirectProducts k t terminalReadLiteral ((terminalLiteralTable literals, terminalAddressTable D.addresses),
      (roots, M), candidates.map BitPointer.raw) =
        ((D.firstProducts literals candidates t).toList.map BitProduct.raw,
          (D.secondProducts literals candidates t).toList.map (Option.map BitProduct.raw)) := by
  let first := fun read => D.numericalFirst (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t
  let second := fun read => D.numericalSecond (probeArrays literals read)
    (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t false
  have hFirst : first = fun _ _ => 1 := by
    funext read i
    simp [first, numericalFirst, hd]
  have hKeys : ∀ i : Fin (D.rawSecondCount t), omissionKey (D.secondKey t i) = false := by
    simp [secondKey, hd, omissionKey]
  have hSecond : (D.secondProducts literals candidates t).toList.map (Option.map BitProduct.raw) =
      List.ofFn (fun i : Fin (D.rawSecondCount t) =>
        some (((listProducts candidates second)[i.val]?).getD ⟨false, []⟩).raw) := by
    unfold secondProducts
    rw [List.toList_toArray, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [hKeys, Bool.false_eq_true, ite_false, Function.comp_apply]
    have hi : i.val < (listProducts candidates second).size := by rw [size_listProducts]; exact i.isLt
    rw [Array.getElem?_eq_getElem hi]
    rfl
  have hFirstList : (D.firstProducts literals candidates t).toList.map BitProduct.raw =
      List.ofFn (fun _ : Fin (D.rawFirstCount t) => ((true, []) : RawProduct)) := by
    unfold firstProducts
    change (listProducts candidates first).toList.map BitProduct.raw = _
    rw [hFirst]
    unfold listProducts
    simp [BitProduct.raw]
  rw [hFirstList, hSecond]
  by_cases ht : t = 0
  · have hFirstCount : D.rawFirstCount 0 = 1 := by simp [rawFirstCount, hd]
    have hSecondCount : D.rawSecondCount t = roots * (M * M) := by simp [rawSecondCount, hd, ht, pow_two]
    have hCast : List.ofFn (fun i : Fin (D.rawSecondCount t) =>
        some (((listProducts candidates second)[i.val]?).getD ⟨false, []⟩).raw) =
        List.ofFn (fun i : Fin (roots * (M * M)) =>
          some (((listProducts candidates second)[i.val]?).getD ⟨false, []⟩).raw) := by
      rw [List.ofFn_congr hSecondCount]
      rfl
    rw [hCast, ofFn_prod]
    have hRows : ∀ root : Fin roots, (List.finRange (M * M)).map (fun cell =>
          some (((listProducts candidates second)[(finProdFinEquiv (root, cell)).val]?).getD ⟨false, []⟩).raw) =
          (List.finRange M).flatMap (fun row => (List.finRange M).map (fun col =>
            some (((listProducts candidates second)[(finProdFinEquiv (root, finProdFinEquiv (row, col))).val]?).getD
              ⟨false, []⟩).raw)) := fun root => by
      rw [← List.ofFn_eq_map, ofFn_prod]
    simp only [terminalDirectProducts, ht, ite_true]
    congr 1
    · change [(true, [])] = List.ofFn (fun _ : Fin (D.rawFirstCount 0) => ((true, []) : RawProduct))
      rw [List.ofFn_congr hFirstCount]
      rfl
    · simp_rw [hRows]
      have hr (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by simp
      simp only [hr, List.flatMap_map, List.map_map]
      apply List.flatMap_congr
      intro root _
      apply List.flatMap_congr
      intro row _
      apply List.map_congr_left
      intro col _
      let index := finProdFinEquiv (root, finProdFinEquiv (row, col))
      let j := Fin.cast hSecondCount.symm index
      let term : TerminalMonomial := some (terminalTypedRowFactors (literals root) (D.addresses root)
        (firstRound D.roundsPos) row col)
      have hValue (read : BitPointer → Bool) : second read j = term.value read := by
        unfold second numericalSecond
        simp only [dite_eq_left hd, dite_eq_left ht, j, Fin.cast_cast, Fin.cast_refl, id_eq,
          index, Equiv.symm_apply_apply]
        rw [show term.value read = ∏ q : Remaining (firstRound D.roundsPos),
            if read (literals root q.val (D.addresses root q.val row) col) then 1 else 0 from
          terminalRowFactors_value _ _ _ _ _ _]
        let e : Fin k ≃ Remaining (firstRound D.roundsPos) :=
          { toFun := fun i => ⟨i, Nat.zero_le i.val⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Fintype.prod_equiv e _ _ fun _ => rfl
      have hc := terminalTypedProduct_eq_listProducts candidates second j term hValue
      change some (terminalCanonicalProduct (candidates.map BitPointer.raw)
        (some (terminalRowFactors k terminalReadLiteral ((terminalLiteralTable literals, terminalAddressTable D.addresses),
          root.val, (firstRound D.roundsPos).val, row.val, col.val)))) =
        some (((listProducts candidates second)[j.val]?).getD ⟨false, []⟩).raw
      rw [terminalRowFactors_eq]
      change some (terminalCanonicalProduct (candidates.map BitPointer.raw) (terminalRawMonomial term)) = _
      rw [terminalCanonicalProduct_eq, hc]
  · have hFirstCount : D.rawFirstCount t = 0 := by simp [rawFirstCount, hd, ht]
    have hSecondCount : D.rawSecondCount t = 0 := by simp [rawSecondCount, hd, ht]
    simp [terminalDirectProducts, ht, hFirstCount, hSecondCount]

end DescentPlan

end Obfuscation.FE1

end
