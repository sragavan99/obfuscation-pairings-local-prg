module

public import Obfuscation.Lib.FE1.PaddedDecryptCiphertextFields
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: cslib-frontier's list enumeration and all-element test
machines, unary arithmetic, and Mathlib's `Nat.mul_add_div` and
`Nat.mul_add_mod_self_right`.
Checks complete encoded ciphertext operand vectors and the exact
native guard that all omitted positions were supplied.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

def paddedDecryptCiphertextStack (F : def_pairing) (p : PaddedDecryptCiphertextInput) (k : ℕ) :
    List Bool :=
  let v := p.1.2.2
  if k < 2 * v then
    paddedDecryptCiphertextLeft F p (k / v) (k % v)
  else
    let width := F.elementLength .one p.1.1.1
    let start := 3 + p.1.2.1 + 2 * p.2.1.1.length
    paddedDecryptSlice (width, (start + (k - 2 * v)) * width, p.2.1.2)

theorem paddedDecryptCiphertextStack_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : PaddedDecryptCiphertextInput × ℕ => paddedDecryptCiphertextStack F p.1 p.2)
      (encProd PaddedDecryptCiphertextEncoding encUnary) encBits := by
  let p := id' (encIn := encProd PaddedDecryptCiphertextEncoding encUnary)
  let v := p.fst'.fst'.snd'.snd'
  let twoV := unary_mul' (const 2) v
  let u := p.fst'.fst'.snd'.fst'
  let easyCount := (length_list encUnary).comp p.fst'.snd'.fst'.fst'
  let index := unary_sub' p.snd' twoV
  let start := unary_add' (unary_add' (unary_add' (const 3) u) (unary_mul' (const 2) easyCount)) index
  let width := ((computable_pairingWidths valid).2.2 .one).comp p.fst'.fst'.fst'.fst'
  let left := (paddedDecryptCiphertextLeft_polyTime valid).comp
    (p.fst'.prod ((unary_div' p.snd' v).prod (unary_mod' p.snd' v)))
  let right := paddedDecryptSlice_polyTime.comp
    (width.prod ((unary_mul' start width).prod p.fst'.snd'.fst'.snd'))
  exact ite_decide (unary_lt' p.snd' twoV) left right

theorem paddedDecryptCiphertextStack_eq {κ u v : ℕ} (G : EncodedGroup F κ)
    (omissions : Finset (Fin v)) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) (k : Fin (2 * v + 2 * u)) :
    paddedDecryptCiphertextStack F (paddedDecryptCtInput (u := u) G omissions word recovered) k.val =
      List.ofFn ((paddedDecryptCompleted (u := u) G omissions word recovered).y₀
        ((quadStackIndexEquiv u v).symm k)) := by
  obtain ⟨index, rfl⟩ := (quadStackIndexEquiv u v).surjective k
  rw [Equiv.symm_apply_apply]
  rcases index with ⟨i, j⟩ | ⟨j, i⟩
  · rw [quadStackIndexEquiv_left_val]
    unfold paddedDecryptCiphertextStack
    have fit : i.val * v + j.val < 2 * v := by
      have h := (finProdFinEquiv (i, j)).isLt
      simpa only [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using h
    have div : (i.val * v + j.val) / v = i.val := by
      rw [Nat.mul_comm i.val v, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,
        Nat.add_zero]
    have mod : (i.val * v + j.val) % v = j.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    change (if i.val * v + j.val < 2 * v then paddedDecryptCiphertextLeft F _ _ _ else _) = _
    rw [ite_eq_left fit]
    change paddedDecryptCiphertextLeft F _ ((i.val * v + j.val) / v) ((i.val * v + j.val) % v) = _
    rw [div, mod]
    exact paddedDecryptCiphertextLeft_eq G omissions word recovered i j
  · rw [quadStackIndexEquiv_right_val]
    unfold paddedDecryptCiphertextStack
    change (if 2 * v + 2 * j.val + i.val < 2 * v then _ else _) = _
    rw [ite_eq_right (by omega)]
    have diff : 2 * v + 2 * j.val + i.val - 2 * v = 2 * j.val + i.val := by omega
    simp only [paddedDecryptCtInput, EncodedGroup.paddedDecryptGroup, List.length_map, diff,
      paddedDecryptSlice_eq, paddedDecryptCompleted, PartialQuadWords.complete, partialQuadFromWord]
    congr 2
    ring

abbrev PaddedDecryptCiphertextVectors :=
  List (List Bool) × List (List Bool) × List (List Bool) × List (List Bool)
abbrev PaddedDecryptCiphertextVectorsEncoding :=
  encProd (encList encBits) (encProd (encList encBits) (encProd (encList encBits) (encList encBits)))

def paddedDecryptCiphertextVectors (F : def_pairing) (p : PaddedDecryptCiphertextInput) :
    PaddedDecryptCiphertextVectors :=
  let width := F.elementLength .one p.1.1.1
  let (u, v) := p.1.2
  (paddedDecryptBlocks ((width, 3 * width, u), p.2.1.2),
   (List.range v).map (paddedDecryptCiphertextTwo F p),
   paddedDecryptBlocks ((width, 0, 3), p.2.1.2),
   (List.range (2 * v + 2 * u)).map (paddedDecryptCiphertextStack F p))

theorem paddedDecryptCiphertextVectors_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptCiphertextVectors F) PaddedDecryptCiphertextEncoding
      PaddedDecryptCiphertextVectorsEncoding := by
  let p := id' (encIn := PaddedDecryptCiphertextEncoding)
  let word := p.snd'.fst'.snd'
  let width := ((computable_pairingWidths valid).2.2 .one).comp p.fst'.fst'.fst'
  let u := p.fst'.snd'.fst'
  let v := p.fst'.snd'.snd'
  let y₁ := paddedDecryptBlocks_polyTime.comp
    ((width.prod ((unary_mul' (const 3) width).prod u)).prod word)
  let y₂ := mapWithInput (f := paddedDecryptCiphertextTwo F) (range.comp v)
    (paddedDecryptCiphertextTwo_polyTime valid)
  let c₀ := paddedDecryptBlocks_polyTime.comp ((width.prod ((const 0).prod (const 3))).prod word)
  let size := unary_add' (unary_mul' (const 2) v) (unary_mul' (const 2) u)
  let y₀ := mapWithInput (f := paddedDecryptCiphertextStack F) (range.comp size)
    (paddedDecryptCiphertextStack_polyTime valid)
  exact y₁.prod (y₂.prod (c₀.prod y₀))

theorem paddedDecryptCiphertextVectors_eq {κ u v : ℕ} (G : EncodedGroup F κ)
    (omissions : Finset (Fin v)) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) :
    let ct := paddedDecryptCompleted (u := u) G omissions word recovered
    paddedDecryptCiphertextVectors F (paddedDecryptCtInput (u := u) G omissions word recovered) =
      (List.ofFn (fun i => List.ofFn (ct.y₁ i)), List.ofFn (fun j => List.ofFn (ct.y₂ j)),
       List.ofFn (fun i => List.ofFn (ct.c₀ i)),
       List.ofFn (fun k => List.ofFn (ct.y₀ ((quadStackIndexEquiv u v).symm k)))) := by
  intro ct
  unfold paddedDecryptCiphertextVectors
  dsimp only [paddedDecryptCtInput, EncodedGroup.paddedDecryptGroup]
  rw [paddedDecryptBlocks_eq, paddedDecryptBlocks_eq]
  rw [← selector_finValues v, ← selector_finValues (2 * v + 2 * u), List.map_map, List.map_map]
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map]
  have y1 : List.ofFn (fun i : Fin u => List.ofFn (tapeWord (F.elementLength .one κ)
      (3 * F.elementLength .one κ + i.val * F.elementLength .one κ) word)) =
      List.ofFn (fun i => List.ofFn (ct.y₁ i)) := by
    apply congrArg List.ofFn
    funext i
    change List.ofFn (tapeWord _ (3 * _ + i.val * _) _) = List.ofFn (tapeWord _ ((3 + i.val) * _) _)
    rw [Nat.add_mul]
  have y2 : List.ofFn (fun j : Fin v => paddedDecryptCiphertextTwo F
      (paddedDecryptCtInput (u := u) G omissions word recovered) j.val) =
      List.ofFn (fun j => List.ofFn (ct.y₂ j)) :=
    congrArg List.ofFn (funext (paddedDecryptCiphertextTwo_eq (u := u) G omissions word recovered))
  have y0 : List.ofFn (fun k : Fin (2 * v + 2 * u) => paddedDecryptCiphertextStack F
      (paddedDecryptCtInput (u := u) G omissions word recovered) k.val) =
      List.ofFn (fun k => List.ofFn (ct.y₀ ((quadStackIndexEquiv u v).symm k))) :=
    congrArg List.ofFn (funext (paddedDecryptCiphertextStack_eq (u := u) G omissions word recovered))
  simp only [Function.comp_def]
  simp only [paddedDecryptCtInput, EncodedGroup.paddedDecryptGroup] at y2 y0
  rw [y1, y2, y0]
  simp only [Nat.zero_add]
  rfl

def paddedDecryptCiphertextReady (p : PaddedDecryptCiphertextInput) : Bool :=
  let easy := p.2.1.1
  (List.range p.1.2.2).all fun j =>
    decide (easy.idxOf j < easy.length) || (paddedDecryptFindRecovered p j).isSome

theorem paddedDecryptCiphertextReady_polyTime :
    ComputableInPolyTime paddedDecryptCiphertextReady PaddedDecryptCiphertextEncoding encBool := by
  let p := id' (encIn := PaddedDecryptCiphertextEncoding)
  let v := p.fst'.snd'.snd'
  let q := id' (encIn := encProd PaddedDecryptCiphertextEncoding encUnary)
  let easy := q.fst'.snd'.fst'.fst'
  let rank := (idxOf encUnary).comp (easy.prod q.snd')
  let size := (length_list encUnary).comp easy
  let supplied := optionIsSome paddedDecryptFindRecovered_polyTime
  exact allWithInput (test := fun p j => decide (p.2.1.1.idxOf j < p.2.1.1.length) ||
    (paddedDecryptFindRecovered p j).isSome) (range.comp v) (bool_or' (unary_lt' rank size) supplied)

theorem paddedDecryptCiphertextReady_eq {κ u v : ℕ} (G : EncodedGroup F κ)
    (omissions : Finset (Fin v)) (word : List Bool)
    (recovered : List (ℕ × SelectorEncodedTriple F κ)) :
    paddedDecryptCiphertextReady (paddedDecryptCtInput (u := u) G omissions word recovered) =
      omissions.toList.all (fun j => ((recovered.find? fun x => x.1 == j.val).map Prod.snd).isSome) := by
  apply Bool.eq_iff_iff.mpr
  simp only [paddedDecryptCiphertextReady, paddedDecryptCtInput, List.all_eq_true,
    List.mem_range, Finset.mem_toList]
  constructor
  · intro all j miss
    have req := all j.val j.isLt
    simpa only [paddedDecryptFindRecovered_eq, Option.isSome_map, List.idxOf_lt_length_iff,
      paddedDecryptEasy_mem omissions j, miss, not_true_eq_false, decide_false, Bool.false_or] using req
  · intro all j fit
    let i : Fin v := ⟨j, fit⟩
    change (decide (_ < _) || (paddedDecryptFindRecovered _ i.val).isSome) = true
    simp only [paddedDecryptFindRecovered_eq, Option.isSome_map, List.idxOf_lt_length_iff]
    change (decide (i.val ∈ (PartialQuadWords.easyOrder omissions).map (fun a => a.val.val)) ||
      (recovered.find? fun x => x.1 == i.val).isSome) = true
    simp only [paddedDecryptEasy_mem]
    by_cases miss : i ∈ omissions
    · simpa only [miss, not_true_eq_false, decide_false, Bool.false_or, Option.isSome_map] using all i miss
    · simp only [miss, not_false_eq_true, decide_true, Bool.true_or]

end Obfuscation.FE1

end
