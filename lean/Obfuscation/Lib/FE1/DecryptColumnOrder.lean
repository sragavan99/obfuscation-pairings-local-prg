module

public import Obfuscation.Defs.FE1.Decrypt
public import Obfuscation.Lib.FE1.OrderSelectorSlots

/-!
Outside Lean: Mathlib's `finProdFinEquiv` and `ring`, and Lean's
`List.getElem_finRange`, `List.length_flatMap`, `List.sum_replicate`, and list indexing laws.
Checks the positional address used by native selector decryption against the
ordered list of quadratic columns and the public offsets in the layout.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

private theorem readConstantBlock {A B : Type} (xs : List A) (f : A → List B) {b : ℕ}
    (len : ∀ a, (f a).length = b) (i : Fin xs.length) {j : ℕ} (hj : j < b) :
    (xs.flatMap f)[i.val * b + j]? = (f (xs.get i))[j]? := by
  have count : ((xs.take i.val).map fun a => (f a).length).sum = i.val * b := by
    simp only [len, List.map_const', List.sum_replicate, List.length_take, Nat.nsmul_eq_mul,
      min_eq_left i.isLt.le]
  have inBlock : j < (f (xs.get i)).length := by simpa only [len] using hj
  rw [← count]
  exact selectorBlock_get xs f i j inBlock

private theorem readFinBlock {B : Type} {n b : ℕ} (f : Fin n → List B)
    (len : ∀ i, (f i).length = b) (i : Fin n) {j : ℕ} (hj : j < b) :
    ((List.finRange n).flatMap f)[i.val * b + j]? = (f i)[j]? := by
  let k := i.cast (List.length_finRange (n := n)).symm
  have hk : (List.finRange n).get k = i := by simp [k, List.get_eq_getElem]
  have hv : k.val = i.val := rfl
  simpa only [hk, hv] using readConstantBlock (List.finRange n) f len k hj

private theorem pairIndex_val {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).val = p.1.val * n + p.2.val := by
  simp only [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]

private theorem finRange_at {n : ℕ} (j : Fin n) : (List.finRange n)[j.val]? = some j := by
  rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
  rfl

private theorem tripleOrder_at {g m : ℕ} (pair : Fin g × Fin m) :
    (selectorTripleOrder (List.finRange g) (List.finRange m))[pair.1.val * m + pair.2.val]? = some pair := by
  unfold selectorTripleOrder
  rw [readFinBlock _ (fun _ => by simp) pair.1 pair.2.isLt, List.getElem?_map, finRange_at]
  rfl

private theorem guessOrder_at {r : ℕ} (guess : SelectorGuess r) :
    (selectorGuessOrder r)[guess.1.val * digitBase r + guess.2.val]? = some guess := by
  unfold selectorGuessOrder
  rw [readFinBlock _ (fun _ => by simp) guess.1 guess.2.isLt, List.getElem?_map, finRange_at]
  rfl

namespace SelectionInstructions

variable {F : def_pairing} {κ : ℕ} (S : SelectionInstructions)

theorem outputOrder_at (pair : S.Omission) (guess : SelectorGuess S.matchingCap)
    (bit : SelectorPayloadBit F κ) (out : Fin 2) :
    (S.outputOrder F κ)[S.outputColumn pair guess bit out - S.columnStart]? =
      some (pair, guess, bit, out) := by
  let L := SelectorPayloadLength F κ
  let B := S.digitBase
  let a := pair.1.val * S.matchings + pair.2.val
  let b := guess.1.val * B + guess.2.val
  let c := bit.val * 2 + out.val
  let triples := selectorTripleOrder (List.finRange S.grids) (List.finRange S.matchings)
  let guesses := selectorGuessOrder S.matchingCap
  have atA : triples[a]? = some pair := tripleOrder_at pair
  have atB : guesses[b]? = some guess := guessOrder_at guess
  have hb : b < B ^ 2 := by
    simpa only [b, pow_two, pairIndex_val] using (finProdFinEquiv guess).isLt
  have hc : c < L * 2 := by
    simpa only [c, pairIndex_val] using (finProdFinEquiv (bit, out)).isLt
  have hbc : b * (L * 2) + c < B ^ 2 * (L * 2) := by
    simpa only [pairIndex_val] using
      (finProdFinEquiv (⟨b, hb⟩, ⟨c, hc⟩)).isLt
  have index : S.outputColumn pair guess bit out - S.columnStart =
      a * (B ^ 2 * (L * 2)) + (b * (L * 2) + c) := by
    have eq : S.outputColumn pair guess bit out =
        S.columnStart + (a * (B ^ 2 * (L * 2)) + (b * (L * 2) + c)) := by
      simp only [outputColumn, a, b, c, B, L, pow_two]
      ring
    rw [eq, Nat.add_sub_cancel_left]
  let makeGuess (p : S.Omission) (g : SelectorGuess S.matchingCap) :=
    (List.finRange L).flatMap fun i => (List.finRange 2).map fun x => (p, g, i, x)
  let makePair (p : S.Omission) := guesses.flatMap (makeGuess p)
  have lenG (p : S.Omission) (g : SelectorGuess S.matchingCap) :
      (makeGuess p g).length = L * 2 := by
    simp only [makeGuess, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, Nat.nsmul_eq_mul]
  have lenP (p : S.Omission) : (makePair p).length = B ^ 2 * (L * 2) := by
    simp only [makePair, List.length_flatMap, lenG, List.map_const', List.sum_replicate, Nat.nsmul_eq_mul,
      guesses, selectorGuessOrder_length, B]
  obtain ⟨fitA, getA⟩ := List.getElem?_eq_some_iff.mp atA
  obtain ⟨fitB, getB⟩ := List.getElem?_eq_some_iff.mp atB
  change (triples.flatMap makePair)[_]? = _
  rw [index, readConstantBlock triples makePair lenP ⟨a, fitA⟩ hbc]
  rw [show triples.get ⟨a, fitA⟩ = pair from getA]
  change (guesses.flatMap (makeGuess pair))[b * (L * 2) + c]? = _
  rw [readConstantBlock guesses (makeGuess pair) (lenG pair) ⟨b, fitB⟩ hc]
  rw [show guesses.get ⟨b, fitB⟩ = guess from getB]
  change ((List.finRange L).flatMap fun i => (List.finRange 2).map fun x => (pair, guess, i, x))[
    bit.val * 2 + out.val]? = _
  rw [readFinBlock _ (fun _ => by simp) bit out.isLt, List.getElem?_map, finRange_at]
  rfl

end SelectionInstructions

end Obfuscation.FE1

end
