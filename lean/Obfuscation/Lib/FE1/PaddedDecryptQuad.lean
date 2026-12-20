module

public import Obfuscation.Lib.FE1.PaddedDecryptArithmetic
public import Obfuscation.Defs.FE1.EncodedQuad
import Obfuscation.Lib.FE1.PublicWorkQuadFields
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's `mapWithInput`, `flatMapWithInput`,
`listGetDWithInput`, `unary_div'`, `unary_mod'`, and the composition and
encoding laws. Mathlib supplies the finite-index and list lookup equations.
Checks the exact uniform word evaluation of a completed quadratic
ciphertext on a supplied signed coefficient matrix.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Routing (ofFn_val_eq_range)
open PublicWorkNetwork (quadStackIndexEquiv_left_val quadStackIndexEquiv_right_val)

abbrev PaddedDecryptQuadInput := PaddedDecryptGroup × (ℕ × ℕ) × List (List (List Bool)) × List (List ℤ)
abbrev PaddedDecryptQuadInputEncoding := encProd PaddedDecryptGroupEncoding (encProd (encProd encUnary encUnary)
  (encProd (encList (encList encBits)) (encList (encList encIntBin))))

private abbrev QuadNatural := PaddedDecryptQuadInput × ℕ
private abbrev QuadNaturalEncoding := encProd PaddedDecryptQuadInputEncoding encUnary

private abbrev QuadPair := PaddedDecryptQuadInput × ℕ × ℕ
private abbrev QuadPairEncoding := encProd PaddedDecryptQuadInputEncoding (encProd encUnary encUnary)

private def quadLeft (p : PaddedDecryptQuadInput) : ℕ := p.2.1.1
private def quadRight (p : PaddedDecryptQuadInput) : ℕ := p.2.1.2

private def quadWord (p : PaddedDecryptQuadInput) (field i : ℕ) : List Bool :=
  (p.2.2.1.getD field []).getD i []

private def quadCoeff (p : PaddedDecryptQuadInput) (i j : ℕ) : ℤ :=
  (p.2.2.2.getD i []).getD j 0

private theorem quadWord_polyTime {α : Type} {input : α ↪ List Bool}
    {p : α → PaddedDecryptQuadInput} {i : α → ℕ} (field : ℕ)
    (hp : ComputableInPolyTime p input PaddedDecryptQuadInputEncoding)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x => quadWord (p x) field (i x)) input encBits :=
  listGetDWithInput (listGetDWithInput hp.snd'.snd'.fst' (const field) []) hi []

private theorem quadCoeff_polyTime {α : Type} {input : α ↪ List Bool}
    {p : α → PaddedDecryptQuadInput} {i j : α → ℕ}
    (hp : ComputableInPolyTime p input PaddedDecryptQuadInputEncoding)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => quadCoeff (p x) (i x) (j x)) input encIntBin :=
  listGetDWithInput (listGetDWithInput hp.snd'.snd'.snd' hi []) hj 0

private def quadTensorTerm (F : def_pairing) (p : PaddedDecryptQuadInput) (i j : ℕ) : List Bool :=
  paddedDecryptSmul F .target (p.1, quadCoeff p i j,
    paddedDecryptPair F (p.1, quadWord p 0 i, quadWord p 1 j))

private def quadKeyTerm (F : def_pairing) (p : PaddedDecryptQuadInput) (i : ℕ) : List Bool :=
  paddedDecryptPair F (p.1, quadWord p 2 i, quadWord p 3 i)

private def quadLeftAdjustmentTerm (F : def_pairing) (p : PaddedDecryptQuadInput) (stack a : ℕ) : List Bool :=
  paddedDecryptSmul F .two
    (p.1, quadCoeff p a (stack % quadRight p), quadWord p 5 (stack / quadRight p * quadLeft p + a))

private def quadRightAdjustmentTerm (F : def_pairing) (p : PaddedDecryptQuadInput) (stack b : ℕ) : List Bool :=
  let localRow := stack - 2 * quadRight p
  paddedDecryptSmul F .two (p.1, quadCoeff p (localRow / 2) b, quadWord p 6 (localRow % 2 * quadRight p + b))

private def quadAdjustment (F : def_pairing) (p : PaddedDecryptQuadInput) (stack : ℕ) : List Bool :=
  if stack < 2 * quadRight p then
    paddedDecryptSum F .two (p.1, (List.range (quadLeft p)).map (quadLeftAdjustmentTerm F p stack))
  else paddedDecryptSum F .two (p.1, (List.range (quadRight p)).map (quadRightAdjustmentTerm F p stack))

private def quadPairTerm (F : def_pairing) (p : PaddedDecryptQuadInput) (stack : ℕ) : List Bool :=
  paddedDecryptPair F (p.1, quadWord p 4 stack, quadAdjustment F p stack)

private def quadTensor (F : def_pairing) (p : PaddedDecryptQuadInput) : List Bool :=
  paddedDecryptSum F .target (p.1, (List.range (quadLeft p)).flatMap fun i =>
    (List.range (quadRight p)).map (quadTensorTerm F p i))

private def quadKeyed (F : def_pairing) (p : PaddedDecryptQuadInput) : List Bool :=
  paddedDecryptSum F .target (p.1, (List.range 3).map (quadKeyTerm F p))

private def quadPaired (F : def_pairing) (p : PaddedDecryptQuadInput) : List Bool :=
  paddedDecryptSum F .target (p.1, (List.range (2 * quadRight p + 2 * quadLeft p)).map (quadPairTerm F p))

/-- Evaluate a completed quadratic column with serialized operands and signed coefficients. -/
def paddedDecryptQuad (F : def_pairing) (p : PaddedDecryptQuadInput) : List Bool :=
  paddedDecryptAdd F .target (p.1,
    paddedDecryptAdd F .target (p.1, quadTensor F p, quadKeyed F p),
    paddedDecryptNeg F .target (p.1, quadPaired F p))

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

private theorem quadTensorTerm_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : QuadPair => quadTensorTerm F p.1 p.2.1 p.2.2) QuadPairEncoding encBits := by
  let h := id' (encIn := QuadPairEncoding)
  have coeff := quadCoeff_polyTime h.fst' h.snd'.fst' h.snd'.snd'
  have one := quadWord_polyTime 0 h.fst' h.snd'.fst'
  have two := quadWord_polyTime 1 h.fst' h.snd'.snd'
  have pair := (paddedDecryptPair_polyTime valid).comp (h.fst'.fst'.prod (one.prod two))
  exact (paddedDecryptSmul_polyTime valid .target).comp (h.fst'.fst'.prod (coeff.prod pair))

private theorem quadKeyTerm_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : QuadNatural => quadKeyTerm F p.1 p.2) QuadNaturalEncoding encBits := by
  let h := id' (encIn := QuadNaturalEncoding)
  have one := quadWord_polyTime 2 h.fst' h.snd'
  have two := quadWord_polyTime 3 h.fst' h.snd'
  exact (paddedDecryptPair_polyTime valid).comp (h.fst'.fst'.prod (one.prod two))

private theorem quadLeftAdjustmentTerm_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : QuadPair => quadLeftAdjustmentTerm F p.1 p.2.1 p.2.2) QuadPairEncoding encBits := by
  let h := id' (encIn := QuadPairEncoding)
  let left := h.fst'.snd'.fst'.fst'
  let right := h.fst'.snd'.fst'.snd'
  let row := h.snd'.fst'
  let k := h.snd'.snd'
  have coeff := quadCoeff_polyTime h.fst' k (unary_mod' row right)
  have old := quadWord_polyTime 5 h.fst' (unary_add' (unary_mul' (unary_div' row right) left) k)
  exact (paddedDecryptSmul_polyTime valid .two).comp (h.fst'.fst'.prod (coeff.prod old))

private theorem quadRightAdjustmentTerm_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : QuadPair => quadRightAdjustmentTerm F p.1 p.2.1 p.2.2) QuadPairEncoding encBits := by
  let h := id' (encIn := QuadPairEncoding)
  let right := h.fst'.snd'.fst'.snd'
  let row := unary_sub' h.snd'.fst' (unary_mul' (const 2) right)
  let k := h.snd'.snd'
  have coeff := quadCoeff_polyTime h.fst' (unary_div' row (const 2)) k
  have old := quadWord_polyTime 6 h.fst' (unary_add' (unary_mul' (unary_mod' row (const 2)) right) k)
  exact (paddedDecryptSmul_polyTime valid .two).comp (h.fst'.fst'.prod (coeff.prod old))

private theorem quadAdjustment_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : QuadNatural => quadAdjustment F p.1 p.2) QuadNaturalEncoding encBits := by
  let h := id' (encIn := QuadNaturalEncoding)
  let left := h.fst'.snd'.fst'.fst'
  let right := h.fst'.snd'.fst'.snd'
  let p := fst QuadNaturalEncoding encUnary
  let k := snd QuadNaturalEncoding encUnary
  let lift := p.fst'.prod (p.snd'.prod k)
  have one := mapWithInput (f := fun (p : QuadNatural) => quadLeftAdjustmentTerm F p.1 p.2) (range.comp left)
    ((quadLeftAdjustmentTerm_polyTime valid).comp lift)
  have two := mapWithInput (f := fun (p : QuadNatural) => quadRightAdjustmentTerm F p.1 p.2) (range.comp right)
    ((quadRightAdjustmentTerm_polyTime valid).comp lift)
  let sum := paddedDecryptSum_polyTime valid .two
  exact ite_decide (unary_lt' h.snd' (unary_mul' (const 2) right)) (sum.comp (h.fst'.fst'.prod one))
    (sum.comp (h.fst'.fst'.prod two))

private theorem quadPairTerm_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : QuadNatural => quadPairTerm F p.1 p.2) QuadNaturalEncoding encBits := by
  let h := id' (encIn := QuadNaturalEncoding)
  have one := quadWord_polyTime 4 h.fst' h.snd'
  exact (paddedDecryptPair_polyTime valid).comp
    (h.fst'.fst'.prod (one.prod (quadAdjustment_polyTime valid)))

private theorem quadTensor_polyTime (valid : P.Valid) :
    ComputableInPolyTime (quadTensor F) PaddedDecryptQuadInputEncoding encBits := by
  let h := id' (encIn := PaddedDecryptQuadInputEncoding)
  let p := fst QuadNaturalEncoding encUnary
  let j := snd QuadNaturalEncoding encUnary
  have row := mapWithInput (f := fun (p : QuadNatural) j => quadTensorTerm F p.1 p.2 j)
    (range.comp (fst PaddedDecryptQuadInputEncoding encUnary).snd'.fst'.snd')
    ((quadTensorTerm_polyTime valid).comp (p.fst'.prod (p.snd'.prod j)))
  have terms := flatMapWithInput (f := fun p i => (List.range (quadRight p)).map (quadTensorTerm F p i))
    (range.comp h.snd'.fst'.fst') row
  exact (paddedDecryptSum_polyTime valid .target).comp (h.fst'.prod terms)

private theorem quadKeyed_polyTime (valid : P.Valid) :
    ComputableInPolyTime (quadKeyed F) PaddedDecryptQuadInputEncoding encBits := by
  let h := id' (encIn := PaddedDecryptQuadInputEncoding)
  have terms := mapWithInput (f := quadKeyTerm F) (const (List.range 3)) (quadKeyTerm_polyTime valid)
  exact (paddedDecryptSum_polyTime valid .target).comp (h.fst'.prod terms)

private theorem quadPaired_polyTime (valid : P.Valid) :
    ComputableInPolyTime (quadPaired F) PaddedDecryptQuadInputEncoding encBits := by
  let h := id' (encIn := PaddedDecryptQuadInputEncoding)
  let count := unary_add' (unary_mul' (const 2) h.snd'.fst'.snd') (unary_mul' (const 2) h.snd'.fst'.fst')
  have terms := mapWithInput (f := quadPairTerm F) (range.comp count) (quadPairTerm_polyTime valid)
  exact (paddedDecryptSum_polyTime valid .target).comp (h.fst'.prod terms)

theorem paddedDecryptQuad_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptQuad F) PaddedDecryptQuadInputEncoding encBits := by
  let h := id' (encIn := PaddedDecryptQuadInputEncoding)
  let add := paddedDecryptAdd_polyTime valid .target
  let neg := paddedDecryptNeg_polyTime valid .target
  have l := add.comp (h.fst'.prod ((quadTensor_polyTime valid).prod (quadKeyed_polyTime valid)))
  have r := neg.comp (h.fst'.prod (quadPaired_polyTime valid))
  exact add.comp (h.fst'.prod (l.prod r))

variable {κ u v : ℕ}

/-- Encode just the operands used by a quadratic decryption column. -/
@[expose] def paddedDecryptQuadInput (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) : PaddedDecryptQuadInput :=
  (K.group.paddedDecryptGroup, (u, v),
    [List.ofFn (fun i => List.ofFn (ct.y₁ i)),
      List.ofFn (fun j => List.ofFn (ct.y₂ j)),
      List.ofFn (fun i => List.ofFn (ct.c₀ i)),
      List.ofFn (fun i => List.ofFn (key i)),
      List.ofFn (fun j => List.ofFn (ct.y₀ ((quadStackIndexEquiv u v).symm j))),
      List.ofFn (fun j => List.ofFn (K.a₁Two (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)),
      List.ofFn (fun j => List.ofFn (K.a₂ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))],
    List.ofFn (fun i => List.ofFn fun j => f (i, j)))

private theorem paddedDecryptQuadInput_shape (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) :
    let p := paddedDecryptQuadInput K f key ct
    p.1 = K.group.paddedDecryptGroup ∧ quadLeft p = u ∧ quadRight p = v := ⟨rfl, rfl, rfl⟩

private theorem ofFn_lookup {α : Type} {n : ℕ} (f : Fin n → α) (j : Fin n) (fallback : α) :
    (List.ofFn f).getD j.val fallback = f j := by
  rw [List.getD_eq_getElem]
  · simp
  · simpa only [List.length_ofFn] using j.isLt

private theorem paddedDecryptQuadInput_coeff (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (i : Fin u) (j : Fin v) :
    quadCoeff (paddedDecryptQuadInput K f key ct) i.val j.val = f (i, j) := by
  simp only [quadCoeff, paddedDecryptQuadInput, ofFn_lookup]

private theorem paddedDecryptQuadInput_y1 (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (i : Fin u) :
    quadWord (paddedDecryptQuadInput K f key ct) 0 i.val = List.ofFn (ct.y₁ i) := by
  simp only [quadWord, paddedDecryptQuadInput, List.getD_cons_zero, ofFn_lookup]

private theorem paddedDecryptQuadInput_y2 (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (j : Fin v) :
    quadWord (paddedDecryptQuadInput K f key ct) 1 j.val = List.ofFn (ct.y₂ j) := by
  simp only [quadWord, paddedDecryptQuadInput, List.getD_cons_succ, List.getD_cons_zero, ofFn_lookup]

private theorem paddedDecryptQuadInput_c0 (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (i : Fin 3) :
    quadWord (paddedDecryptQuadInput K f key ct) 2 i.val = List.ofFn (ct.c₀ i) := by
  simp only [quadWord, paddedDecryptQuadInput, List.getD_cons_succ, List.getD_cons_zero, ofFn_lookup]

private theorem paddedDecryptQuadInput_key (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (i : Fin 3) :
    quadWord (paddedDecryptQuadInput K f key ct) 3 i.val = List.ofFn (key i) := by
  simp only [quadWord, paddedDecryptQuadInput, List.getD_cons_succ, List.getD_cons_zero, ofFn_lookup]

private theorem paddedDecryptQuadInput_y0 (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (i : Fin (2 * v + 2 * u)) :
    quadWord (paddedDecryptQuadInput K f key ct) 4 i.val = List.ofFn (ct.y₀ ((quadStackIndexEquiv u v).symm i)) := by
  simp only [quadWord, paddedDecryptQuadInput, List.getD_cons_succ, List.getD_cons_zero, ofFn_lookup]

private theorem paddedDecryptQuadInput_a1 (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (i : Fin 2) (a : Fin u) :
    quadWord (paddedDecryptQuadInput K f key ct) 5 (i.val * u + a.val) = List.ofFn (K.a₁Two i a) := by
  have addr : i.val * u + a.val = (finProdFinEquiv (i, a)).val := by simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  rw [addr]
  simp only [quadWord, paddedDecryptQuadInput, List.getD_cons_succ, List.getD_cons_zero, ofFn_lookup,
    Equiv.symm_apply_apply]

private theorem paddedDecryptQuadInput_a2 (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (i : Fin 2) (b : Fin v) :
    quadWord (paddedDecryptQuadInput K f key ct) 6 (i.val * v + b.val) = List.ofFn (K.a₂ i b) := by
  have addr : i.val * v + b.val = (finProdFinEquiv (i, b)).val := by simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  rw [addr]
  simp only [quadWord, paddedDecryptQuadInput, List.getD_cons_succ, List.getD_cons_zero, ofFn_lookup,
    Equiv.symm_apply_apply]

private theorem paddedDecrypt_range_map {α : Type} {n : ℕ} {raw : ℕ → α} {typed : Fin n → α}
    (same : ∀ i : Fin n, raw i.val = typed i) : (List.range n).map raw = (List.finRange n).map typed := by
  rw [← ofFn_val_eq_range, List.ofFn_eq_map, List.map_map]
  exact List.map_congr_left fun i _ => same i

private theorem paddedDecrypt_range_flatMap {α : Type} {n : ℕ} {raw : ℕ → List α} {typed : Fin n → List α}
    (same : ∀ i : Fin n, raw i.val = typed i) :
    (List.range n).flatMap raw = (List.finRange n).flatMap typed := by
  rw [← ofFn_val_eq_range, List.ofFn_eq_map, List.flatMap_map]
  exact List.flatMap_congr fun i _ => same i

private theorem quadTensor_eq (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) :
    quadTensor F (paddedDecryptQuadInput K f key ct) = List.ofFn (K.group.sum .target
      ((List.finRange u).flatMap fun i => (List.finRange v).map fun j =>
        K.group.smul .target (f (i, j)) (K.group.pair (ct.y₁ i) (ct.y₂ j)))) := by
  let p := paddedDecryptQuadInput K f key ct
  obtain ⟨hg, hl, hr⟩ := paddedDecryptQuadInput_shape K f key ct
  unfold quadTensor
  change paddedDecryptSum F .target (p.1, _) = _
  rw [hl, hr, hg]
  unfold EncodedGroup.Word at key
  rw [← paddedDecryptSum_eq, List.map_flatMap]
  apply congrArg (fun x => paddedDecryptSum F .target (K.group.paddedDecryptGroup, x))
  apply paddedDecrypt_range_flatMap
  intro i
  rw [List.map_map]
  apply paddedDecrypt_range_map
  intro j
  unfold quadTensorTerm
  rw [paddedDecryptQuadInput_coeff, paddedDecryptQuadInput_y1, paddedDecryptQuadInput_y2, hg,
    paddedDecryptPair_eq, paddedDecryptSmul_eq]
  rfl

private theorem quadKeyed_eq (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) :
    quadKeyed F (paddedDecryptQuadInput K f key ct) = List.ofFn (K.group.sum .target
      ((List.finRange 3).map fun i => K.group.pair (ct.c₀ i) (key i))) := by
  obtain ⟨hg, _, _⟩ := paddedDecryptQuadInput_shape K f key ct
  unfold quadKeyed
  rw [hg, ← paddedDecryptSum_eq, List.map_map]
  apply congrArg (fun x => paddedDecryptSum F .target (K.group.paddedDecryptGroup, x))
  apply paddedDecrypt_range_map
  intro i
  unfold quadKeyTerm
  rw [paddedDecryptQuadInput_c0, paddedDecryptQuadInput_key, hg, paddedDecryptPair_eq]
  rfl

private def quadNativeAdjustment (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v) :
    QuadStackIndex u v → K.group.Word .two
  | .inl (i, j) => K.group.sum .two ((List.finRange u).map fun a => K.group.smul .two (f (a, j)) (K.a₁Two i a))
  | .inr (j, i) => K.group.sum .two ((List.finRange v).map fun b => K.group.smul .two (f (j, b)) (K.a₂ i b))

private theorem quadAdjustment_eq (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) (index : QuadStackIndex u v) :
    quadAdjustment F (paddedDecryptQuadInput K f key ct) (quadStackIndexEquiv u v index).val =
      List.ofFn (quadNativeAdjustment K f index) := by
  obtain ⟨hg, hl, hr⟩ := paddedDecryptQuadInput_shape K f key ct
  cases index with
  | inl pair =>
    rcases pair with ⟨i, j⟩
    have hv : 0 < v := j.isLt.pos
    have isLeft : i.val * v + j.val < 2 * v := by
      calc
        _ < i.val * v + v := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * v := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
    have q : (i.val * v + j.val) / v = i.val := by
      rw [Nat.mul_comm i.val v, Nat.add_comm, Nat.add_mul_div_left _ _ hv, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have r : (i.val * v + j.val) % v = j.val := by
      rw [Nat.mul_comm i.val v, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    unfold quadAdjustment quadNativeAdjustment
    rw [quadStackIndexEquiv_left_val, hr, ite_eq_left isLeft, hl, hg, ← paddedDecryptSum_eq, List.map_map]
    apply congrArg (fun x => paddedDecryptSum F .two (K.group.paddedDecryptGroup, x))
    apply paddedDecrypt_range_map
    intro a
    unfold quadLeftAdjustmentTerm
    rw [hr, hl, q, r, paddedDecryptQuadInput_coeff, paddedDecryptQuadInput_a1, hg, paddedDecryptSmul_eq]
    rfl
  | inr pair =>
    rcases pair with ⟨j, i⟩
    have isRight : ¬2 * v + 2 * j.val + i.val < 2 * v := by omega
    have localRow : 2 * v + 2 * j.val + i.val - 2 * v = 2 * j.val + i.val := by omega
    have q : (2 * j.val + i.val) / 2 = j.val := by omega
    have r : (2 * j.val + i.val) % 2 = i.val := by omega
    unfold quadAdjustment quadNativeAdjustment
    rw [quadStackIndexEquiv_right_val, hr, ite_eq_right isRight, hg, ← paddedDecryptSum_eq, List.map_map]
    apply congrArg (fun x => paddedDecryptSum F .two (K.group.paddedDecryptGroup, x))
    apply paddedDecrypt_range_map
    intro b
    unfold quadRightAdjustmentTerm
    dsimp only
    rw [hr, localRow, q, r, paddedDecryptQuadInput_coeff, paddedDecryptQuadInput_a2, hg, paddedDecryptSmul_eq]
    rfl

private theorem quadPaired_eq (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) :
    quadPaired F (paddedDecryptQuadInput K f key ct) = List.ofFn (K.group.sum .target
      ((List.finRange (2 * v + 2 * u)).map fun i =>
        let index := (quadStackIndexEquiv u v).symm i
        K.group.pair (ct.y₀ index) (quadNativeAdjustment K f index))) := by
  obtain ⟨hg, hl, hr⟩ := paddedDecryptQuadInput_shape K f key ct
  unfold quadPaired
  rw [hl, hr, hg, ← paddedDecryptSum_eq, List.map_map]
  apply congrArg (fun x => paddedDecryptSum F .target (K.group.paddedDecryptGroup, x))
  apply paddedDecrypt_range_map
  intro i
  unfold quadPairTerm
  have h := quadAdjustment_eq K f key ct ((quadStackIndexEquiv u v).symm i)
  rw [Equiv.apply_symm_apply] at h
  rw [paddedDecryptQuadInput_y0, h, hg, paddedDecryptPair_eq]
  rfl

/-- The bounded word machine evaluates precisely the frozen quadratic decryptor. -/
theorem paddedDecryptQuad_eq (K : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → K.group.Word .two) (ct : QuadEncodedCiphertext F κ u v) :
    paddedDecryptQuad F (paddedDecryptQuadInput K f key ct) = List.ofFn (quadDecryptWord K f key ct) := by
  obtain ⟨hg, _, _⟩ := paddedDecryptQuadInput_shape K f key ct
  unfold paddedDecryptQuad
  rw [quadTensor_eq, quadKeyed_eq, quadPaired_eq, hg, paddedDecryptAdd_eq, paddedDecryptNeg_eq, paddedDecryptAdd_eq]
  rfl

end Obfuscation.FE1

end
