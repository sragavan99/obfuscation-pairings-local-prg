module

public import Obfuscation.Defs.FE1.EncodedGroup
public import Obfuscation.Defs.FE1.QuadViewCodec
public import Obfuscation.Defs.FE1.WordParser

/-!
Provenance: new-here — `def:quad-scheme`, `lem:missing-entries`, `def:fe-scheme` and [Wee20] Appendix A.

The public arrays use the existing quad serialization. Encryption evaluates
the public row products and asks for second-list values only at easy
positions. Decryption evaluates the quadratic pairing formula on the fixed
group words after the selector has supplied the missing triples.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.BitString (block)

variable {F : def_pairing} {κ u v : ℕ}

def readGroupMatrix {l d w : ℕ} (bits : def_bits (l * d * w)) :
    Matrix (Fin l) (Fin d) (def_bits w) :=
  fun i j => block bits (finProdFinEquiv (i, j))

structure QuadEncodedPublicKey (F : def_pairing) (κ u v : ℕ) where
  group : EncodedGroup F κ
  a₀ : Matrix (Fin 2) (Fin 3) (def_bits (F.elementLength .one κ))
  a₀w₀ : Matrix (Fin 2) (QuadStackIndex u v) (def_bits (F.elementLength .one κ))
  a₁One : Matrix (Fin 2) (Fin u) (def_bits (F.elementLength .one κ))
  a₁Two : Matrix (Fin 2) (Fin u) (def_bits (F.elementLength .two κ))
  a₂ : Matrix (Fin 2) (Fin v) (def_bits (F.elementLength .two κ))

def quadSplitPublicKey (word : def_bits (quadPublicKeyLength F κ u v)) :
    QuadEncodedPublicKey F κ u v :=
  let tail := bitsRight (n := F.descriptionLength κ) word
  let tail₂ := bitsRight (n := groupMatrixLength F κ .one 2 3) tail
  let tail₃ := bitsRight (n := groupMatrixLength F κ .one 2 (2 * v + 2 * u)) tail₂
  let tail₄ := bitsRight (n := groupMatrixLength F κ .one 2 u) tail₃
  ⟨⟨bitsLeft word⟩, readGroupMatrix (bitsLeft tail),
    fun i j => readGroupMatrix (bitsLeft tail₂) i (quadStackIndexEquiv u v j),
    readGroupMatrix (bitsLeft tail₃), readGroupMatrix (bitsLeft tail₄),
    readGroupMatrix (bitsRight tail₄)⟩

def quadDrawRows (G : EncodedGroup F κ) (ellP start : ℕ) (tape : List Bool) :
    QuadEncTape G.Scalar :=
  let row := fun r (i : Fin 2) => G.draw (tapeWord ellP (start + (2 * r + i.val) * ellP) tape)
  ⟨row 0, row 1, row 2⟩

def quadWordRowProduct (G : EncodedGroup F κ) (s : PairingSide)
    (r : Fin 2 → G.Scalar) (a : Fin 2 → G.Word s) : G.Word s :=
  G.add s (G.smul s (r 0) (a 0)) (G.smul s (r 1) (a 1))

def quadEncodedBase (pk : QuadEncodedPublicKey F κ u v) (r : QuadEncTape pk.group.Scalar)
    (j : Fin v) : SelectorEncodedTriple F κ :=
  (quadWordRowProduct pk.group .two r.r₂ (fun i => pk.a₂ i j),
    fun a => quadWordRowProduct pk.group .one r.r₀ (fun i => pk.a₀w₀ i (.inl (a, j))))

def quadEncodedEntry (pk : QuadEncodedPublicKey F κ u v) (r : QuadEncTape pk.group.Scalar)
    (j : Fin v) (z : pk.group.Scalar) : SelectorEncodedTriple F κ :=
  let G := pk.group
  let base := quadEncodedBase pk r j
  (G.add .two base.1 (G.bracket .two z),
    fun i => G.add .one (base.2 i) (G.bracket .one (r.r₁ i * z)))

structure PartialQuadWords (F : def_pairing) (κ u v : ℕ) (omissions : Finset (Fin v)) where
  c₀ : Fin 3 → def_bits (F.elementLength .one κ)
  y₁ : Fin u → def_bits (F.elementLength .one κ)
  y₀Left : Fin 2 → EasyPosition omissions → def_bits (F.elementLength .one κ)
  y₀Right : Fin u → Fin 2 → def_bits (F.elementLength .one κ)
  y₂ : EasyPosition omissions → def_bits (F.elementLength .two κ)

def quadEncryptWords (pk : QuadEncodedPublicKey F κ u v) (r : QuadEncTape pk.group.Scalar)
    (z₁ : Fin u → pk.group.Scalar) (omissions : Finset (Fin v))
    (z₂ : EasyPosition omissions → pk.group.Scalar) : PartialQuadWords F κ u v omissions :=
  let G := pk.group
  let y₁ := fun j => G.add .one (quadWordRowProduct G .one r.r₁ (fun i => pk.a₁One i j))
    (G.bracket .one (z₁ j))
  let entry := fun j : EasyPosition omissions => quadEncodedEntry pk r j.val (z₂ j)
  { c₀ := fun j => quadWordRowProduct G .one r.r₀ (fun i => pk.a₀ i j)
    y₁ := y₁
    y₀Left := fun i j => (entry j).2 i
    y₀Right := fun j i => G.add .one
      (quadWordRowProduct G .one r.r₀ (fun a => pk.a₀w₀ a (.inr (j, i))))
      (G.smul .one (r.r₂ i) (y₁ j))
    y₂ := fun j => (entry j).1 }

namespace PartialQuadWords

variable {omissions : Finset (Fin v)}

/-- Retain the transmitted words of a complete quadratic ciphertext. -/
def erase (ct : QuadEncodedCiphertext F κ u v) (omissions : Finset (Fin v)) :
    PartialQuadWords F κ u v omissions where
  c₀ := ct.c₀
  y₁ := ct.y₁
  y₀Left i j := ct.y₀ (.inl (i, j.val))
  y₀Right j i := ct.y₀ (.inr (j, i))
  y₂ j := ct.y₂ j.val

def easyOrder (omissions : Finset (Fin v)) : List (EasyPosition omissions) :=
  (List.finRange v).filterMap fun j => if h : j ∉ omissions then some ⟨j, h⟩ else none

def wordWidth (F : def_pairing) (κ u : ℕ) (omissions : Finset (Fin v)) : ℕ :=
  (3 + u + 2 * (easyOrder omissions).length + 2 * u) * F.elementLength .one κ +
    (easyOrder omissions).length * F.elementLength .two κ

def word (ct : PartialQuadWords F κ u v omissions) : List Bool :=
  let easy := easyOrder omissions
  (List.finRange 3).flatMap (List.ofFn ∘ ct.c₀) ++
    (List.finRange u).flatMap (List.ofFn ∘ ct.y₁) ++
    (List.finRange 2).flatMap (fun i => easy.flatMap fun j => List.ofFn (ct.y₀Left i j)) ++
    (List.finRange u).flatMap (fun i => (List.finRange 2).flatMap fun h => List.ofFn (ct.y₀Right i h)) ++
    easy.flatMap (List.ofFn ∘ ct.y₂)

def read (F : def_pairing) (κ u : ℕ) (omissions : Finset (Fin v)) :
    WordParser (PartialQuadWords F κ u v omissions) := fun word => do
  let (bits, rest) ← WordParser.readFixed (wordWidth F κ u omissions) word
  let field := List.ofFn bits
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let easy := easyOrder omissions
  let rank := fun (j : EasyPosition omissions) => easy.idxOf j
  let left := 3 + u
  let right := left + 2 * easy.length
  pure (⟨fun i => tapeWord one (i.val * one) field,
    fun i => tapeWord one ((3 + i.val) * one) field,
    fun i j => tapeWord one ((left + i.val * easy.length + rank j) * one) field,
    fun j i => tapeWord one ((right + 2 * j.val + i.val) * one) field,
    fun j => tapeWord two ((right + 2 * u) * one + rank j * two) field⟩, rest)

def complete (ct : PartialQuadWords F κ u v omissions)
    (recover : (j : Fin v) → j ∈ omissions → SelectorEncodedTriple F κ) :
    QuadEncodedCiphertext F κ u v where
  c₀ := ct.c₀
  y₁ := ct.y₁
  y₀ := fun
    | .inl (i, j) => if h : j ∈ omissions then (recover j h).2 i else ct.y₀Left i ⟨j, h⟩
    | .inr (j, i) => ct.y₀Right j i
  y₂ := fun j => if h : j ∈ omissions then (recover j h).1 else ct.y₂ ⟨j, h⟩

end PartialQuadWords

def quadDecryptWord (pk : QuadEncodedPublicKey F κ u v) (f : QuadForm ℤ u v)
    (key : Fin 3 → def_bits (F.elementLength .two κ)) (ct : QuadEncodedCiphertext F κ u v) :
    def_bits (F.elementLength .target κ) :=
  let G := pk.group
  let tensor := G.sum .target ((List.finRange u).flatMap fun i =>
    (List.finRange v).map fun j => G.smul .target (f (i, j)) (G.pair (ct.y₁ i) (ct.y₂ j)))
  let keyed := G.sum .target ((List.finRange 3).map fun i => G.pair (ct.c₀ i) (key i))
  let hf := fun row =>
    match row with
    | .inl (i, j) => G.sum .two ((List.finRange u).map fun a => G.smul .two (f (a, j)) (pk.a₁Two i a))
    | .inr (j, i) => G.sum .two ((List.finRange v).map fun b => G.smul .two (f (j, b)) (pk.a₂ i b))
  let paired := G.sum .target ((List.finRange (2 * v + 2 * u)).map fun i =>
    let row := (quadStackIndexEquiv u v).symm i
    G.pair (ct.y₀ row) (hf row))
  G.add .target (G.add .target tensor keyed) (G.neg .target paired)

end Obfuscation.FE1

end
