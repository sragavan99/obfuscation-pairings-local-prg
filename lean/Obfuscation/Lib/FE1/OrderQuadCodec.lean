module

public import Obfuscation.Defs.FE1.EncodedQuad
public import Obfuscation.Defs.FE1.PartialQuad
import Mathlib.Algebra.BigOperators.Fin

/-!
Outside Lean: cslib-frontier's `BitString.block_apply` and `BitString.equivFin_symm_apply`,
and Mathlib's `Fin.append_left`, `Fin.append_right`, `ZMod.ringEquivCongr_val` and
`Fin.sum_univ_two`.

Checks decoding of complete quadratic words and agreement of the native
encoded group operations with their typed counterparts in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.BitString (block)

variable {F : def_pairing} {κ u v Q : ℕ} {d : F.Desc κ}

private theorem bitsLeft_append {a b : ℕ} (x : def_bits a) (y : def_bits b) :
    bitsLeft (bitsAppend x y) = x :=
  funext (Fin.append_left x y)

private theorem bitsRight_append {a b : ℕ} (x : def_bits a) (y : def_bits b) :
    bitsRight (bitsAppend x y) = y :=
  funext (Fin.append_right x y)

private theorem block_quadVector {A : Type} {n w : ℕ} (encode : A → def_bits w)
    (values : Fin n → A) (i : Fin n) : block (quadEncodeVector encode values) i = encode (values i) := by
  funext j
  simp only [Cslib.BitString.block_apply, quadEncodeVector, Equiv.symm_apply_apply]

private theorem readGroupMatrix_encode {l k : ℕ} {side : PairingSide}
    (A : Matrix (Fin l) (Fin k) (F.Carrier side κ d)) (i : Fin l) (j : Fin k) :
    readGroupMatrix (encodeGroupMatrix F κ side d A) i j = F.encode side κ d (A i j) := by
  funext b
  simp only [readGroupMatrix, Cslib.BitString.block_apply, encodeGroupMatrix, Equiv.symm_apply_apply]

theorem quadSplitView_encode (pk : QuadPublicKey F κ d u v) (keys : Fin Q → QuadKeyColumn F κ d)
    (ct : QuadCiphertext F κ d u v) :
    quadSplitView (quadEncodeView pk keys ct) =
      ⟨quadEncodePublicKey pk, encodeGroupMatrix F κ .two d keys, quadEncodeCiphertext ct⟩ := by
  simp only [quadSplitView, quadEncodeView, bitsLeft_append, bitsRight_append]

theorem quadSplitCiphertext_encode (ct : QuadCiphertext F κ d u v) :
    quadSplitCiphertext (quadEncodeCiphertext ct) =
      ⟨F.encode .one κ d ∘ ct.c₀, F.encode .one κ d ∘ ct.y₁,
        F.encode .one κ d ∘ ct.y₀, F.encode .two κ d ∘ ct.y₂⟩ := by
  simp only [quadSplitCiphertext, quadEncodeCiphertext, bitsLeft_append, bitsRight_append]
  congr 1
  · exact funext (block_quadVector _ _)
  · exact funext (block_quadVector _ _)
  · funext j
    exact (block_quadVector _ _ _).trans (by simp)
  · exact funext (block_quadVector _ _)

abbrev EncodedGroup.ofDescription (F : def_pairing) (κ : ℕ) (d : F.Desc κ) : EncodedGroup F κ :=
  ⟨F.encodeDesc κ d⟩

@[expose] def quadPublicKeyWords (pk : QuadPublicKey F κ d u v) : QuadEncodedPublicKey F κ u v :=
  ⟨EncodedGroup.ofDescription F κ d,
    fun i j => F.encode .one κ d (pk.a₀ i j),
    fun i j => F.encode .one κ d (pk.a₀w₀ i j),
    fun i j => F.encode .one κ d (pk.a₁One i j),
    fun i j => F.encode .two κ d (pk.a₁Two i j),
    fun i j => F.encode .two κ d (pk.a₂ i j)⟩

theorem quadSplitPublicKey_encode (pk : QuadPublicKey F κ d u v) :
    quadSplitPublicKey (quadEncodePublicKey pk) = quadPublicKeyWords pk := by
  simp only [quadSplitPublicKey, quadEncodePublicKey, quadPublicKeyWords, bitsLeft_append, bitsRight_append]
  congr 1
  · exact funext fun i => funext (readGroupMatrix_encode _ i)
  · funext i j
    exact (readGroupMatrix_encode _ i _).trans (by simp)
  · exact funext fun i => funext (readGroupMatrix_encode _ i)
  · exact funext fun i => funext (readGroupMatrix_encode _ i)
  · exact funext fun i => funext (readGroupMatrix_encode _ i)

theorem natWord_value {width value : ℕ} (h : value < 2 ^ width) :
    (Cslib.BitString.equivFin width (pairingNatWord width value)).val = value := by
  have read : (Cslib.BitString.equivFin width).symm ⟨value, h⟩ = pairingNatWord width value := by
    funext i
    exact Cslib.BitString.equivFin_symm_apply _ _
  rw [← read, Equiv.apply_symm_apply]

theorem EncodedGroup.ofDescription_order (F : def_pairing) (κ : ℕ) (d : F.Desc κ) :
    (EncodedGroup.ofDescription F κ d).order = F.order κ d := by
  unfold EncodedGroup.order
  rw [F.orderCorrect κ d]
  exact natWord_value ((F.format κ).orderFits d)

def EncodedGroup.scalarEquiv (F : def_pairing) (κ : ℕ) (d : F.Desc κ) :
    (EncodedGroup.ofDescription F κ d).Scalar ≃+* F.Scalar κ d :=
  ZMod.ringEquivCongr (EncodedGroup.ofDescription_order F κ d)

theorem EncodedGroup.ofDescription_add (side : PairingSide) (x y : F.Carrier side κ d) :
    (EncodedGroup.ofDescription F κ d).add side (F.encode side κ d x) (F.encode side κ d y) =
      F.encode side κ d (x + y) :=
  (F.operations κ side).addCorrect d x y

theorem EncodedGroup.ofDescription_smul (side : PairingSide)
    (a : (EncodedGroup.ofDescription F κ d).Scalar) (x : F.Carrier side κ d) :
    (EncodedGroup.ofDescription F κ d).smul side a (F.encode side κ d x) =
      F.encode side κ d (EncodedGroup.scalarEquiv F κ d a • x) := by
  unfold EncodedGroup.smul
  have h := (F.operations κ side).smulCorrect d (EncodedGroup.scalarEquiv F κ d a) x
  simpa only [def_pairing.encodeScalar, PairingFormat.encodeScalar, EncodedGroup.scalarEquiv,
    ZMod.ringEquivCongr_val] using h

theorem EncodedGroup.ofDescription_bracket (side : PairingSide)
    (a : (EncodedGroup.ofDescription F κ d).Scalar) :
    (EncodedGroup.ofDescription F κ d).bracket side a =
      F.encode side κ d (bracketElement F side κ d (EncodedGroup.scalarEquiv F κ d a)) := by
  unfold EncodedGroup.bracket EncodedGroup.generator bracketElement
  rw [(F.operations κ side).generatorCorrect d, EncodedGroup.ofDescription_smul]

theorem EncodedGroup.ofDescription_draw {width : ℕ} (tape : def_bits width) :
    EncodedGroup.scalarEquiv F κ d ((EncodedGroup.ofDescription F κ d).draw tape) =
      (modPDraw tape : F.Scalar κ d) := by
  unfold EncodedGroup.draw modPDraw
  exact map_natCast (EncodedGroup.scalarEquiv F κ d) _

theorem quadWordRowProduct_encode (side : PairingSide)
    (a : Fin 2 → (EncodedGroup.ofDescription F κ d).Scalar) (X : Fin 2 → F.Carrier side κ d) :
    quadWordRowProduct (EncodedGroup.ofDescription F κ d) side a (fun i => F.encode side κ d (X i)) =
      F.encode side κ d (∑ i, EncodedGroup.scalarEquiv F κ d (a i) • X i) := by
  simp only [quadWordRowProduct, EncodedGroup.ofDescription_smul,
    EncodedGroup.ofDescription_add, Fin.sum_univ_two]

/-- Transport the three row tapes along the order equality of an encoded description. -/
@[expose] def quadFieldRows (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (rows : QuadEncTape (EncodedGroup.ofDescription F κ d).Scalar) : QuadEncTape (F.Scalar κ d) :=
  ⟨EncodedGroup.scalarEquiv F κ d ∘ rows.r₀, EncodedGroup.scalarEquiv F κ d ∘ rows.r₁,
    EncodedGroup.scalarEquiv F κ d ∘ rows.r₂⟩

theorem EncodedGroup.scalarEquiv_valCast (a : (EncodedGroup.ofDescription F κ d).Scalar) :
    (a.val : F.Scalar κ d) = EncodedGroup.scalarEquiv F κ d a := by
  simpa only [EncodedGroup.scalarEquiv, ZMod.ringEquivCongr_val] using
    ZMod.natCast_zmod_val (EncodedGroup.scalarEquiv F κ d a)

theorem quadEncodedBase_encode (pk : QuadPublicKey F κ d u v)
    (rows : QuadEncTape (EncodedGroup.ofDescription F κ d).Scalar) (j : Fin v) :
    quadEncodedBase (quadPublicKeyWords pk) rows j =
      selectorEncodeOmitted (quadOmittedBase pk (quadFieldRows F κ d rows) j) := by
  apply Prod.ext
  · exact quadWordRowProduct_encode (F := F) (κ := κ) (d := d) .two rows.r₂ (fun i => pk.a₂ i j)
  · exact funext fun a => quadWordRowProduct_encode (F := F) (κ := κ) (d := d)
      .one rows.r₀ (fun i => pk.a₀w₀ i (.inl (a, j)))

theorem quadEncryptWords_encode (pk : QuadPublicKey F κ d u v)
    (rows : QuadEncTape (EncodedGroup.ofDescription F κ d).Scalar)
    (z₁ : Fin u → (EncodedGroup.ofDescription F κ d).Scalar) (z₂ : Fin v → F.Scalar κ d)
    (omissions : Finset (Fin v)) (onWire : EasyPosition omissions → (EncodedGroup.ofDescription F κ d).Scalar)
    (agree : ∀ j : EasyPosition omissions, EncodedGroup.scalarEquiv F κ d (onWire j) = z₂ j.val) :
    quadEncryptWords (quadPublicKeyWords pk) rows z₁ omissions onWire =
    PartialQuadWords.erase
      (quadSplitCiphertext (quadEncodeCiphertext
        ((def_quad_scheme F κ u v).encryptOnTape pk (EncodedGroup.scalarEquiv F κ d ∘ z₁) z₂
          (quadFieldRows F κ d rows)))) omissions := by
  simp only [quadEncryptWords, quadSplitCiphertext_encode, PartialQuadWords.erase, quadPublicKeyWords,
    PartialQuadWords.mk.injEq]
  refine ⟨funext fun j => quadWordRowProduct_encode (F := F) (κ := κ) (d := d)
    .one rows.r₀ (fun i => pk.a₀ i j), ?_, ?_, ?_, ?_⟩
  · funext j
    simp only [Function.comp_def, quadWordRowProduct_encode, EncodedGroup.ofDescription_bracket,
      EncodedGroup.ofDescription_add]
    rfl
  · funext i j
    simp only [quadEncodedEntry, quadEncodedBase, Function.comp_def, quadWordRowProduct_encode,
      EncodedGroup.ofDescription_bracket, EncodedGroup.ofDescription_add, map_mul, agree]
    rfl
  · funext j i
    simp only [Function.comp_def, quadWordRowProduct_encode, EncodedGroup.ofDescription_bracket,
      EncodedGroup.ofDescription_smul, EncodedGroup.ofDescription_add]
    rfl
  · funext j
    simp only [quadEncodedEntry, quadEncodedBase, Function.comp_def, quadWordRowProduct_encode,
      EncodedGroup.ofDescription_bracket, EncodedGroup.ofDescription_add, agree]
    rfl

theorem quadEncryptWords_encode_val (pk : QuadPublicKey F κ d u v)
    (encoded : QuadEncodedPublicKey F κ u v) (hencoded : encoded = quadPublicKeyWords pk)
    (rows : QuadEncTape encoded.group.Scalar) (z₁ : Fin u → encoded.group.Scalar)
    (z₂ : Fin v → F.Scalar κ d) (omissions : Finset (Fin v))
    (onWire : EasyPosition omissions → encoded.group.Scalar)
    (agree : ∀ j : EasyPosition omissions, (onWire j).val = z₂ j.val) :
    quadEncryptWords encoded rows z₁ omissions onWire =
      PartialQuadWords.erase
        (quadSplitCiphertext (quadEncodeCiphertext ((def_quad_scheme F κ u v).encryptOnTape pk
          (fun j => (z₁ j).val) z₂ ⟨fun j => (rows.r₀ j).val, fun j => (rows.r₁ j).val, fun j => (rows.r₂ j).val⟩)))
        omissions := by
  subst encoded
  have left : (fun j => ((z₁ j).val : F.Scalar κ d)) = EncodedGroup.scalarEquiv F κ d ∘ z₁ :=
    funext fun j => EncodedGroup.scalarEquiv_valCast (z₁ j)
  have transport : (⟨fun j => ((rows.r₀ j).val : F.Scalar κ d), fun j => (rows.r₁ j).val,
      fun j => (rows.r₂ j).val⟩ : QuadEncTape (F.Scalar κ d)) = quadFieldRows F κ d rows := by
    apply QuadEncTape.mk.injEq .. |>.mpr
    exact ⟨funext fun j => EncodedGroup.scalarEquiv_valCast (rows.r₀ j),
      funext fun j => EncodedGroup.scalarEquiv_valCast (rows.r₁ j),
      funext fun j => EncodedGroup.scalarEquiv_valCast (rows.r₂ j)⟩
  rw [left, transport]
  exact quadEncryptWords_encode pk rows z₁ z₂ omissions onWire
    (fun j => (EncodedGroup.scalarEquiv_valCast _).symm.trans (agree j))

end Obfuscation.FE1

end
