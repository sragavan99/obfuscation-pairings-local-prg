module

public import Obfuscation.Defs.Quad

/-!
Provenance: new-here — `lem:missing-entries`, `def:selector` and [Wee20] Appendix A.

The ciphertext fields follow the quadratic scheme. The positions to transmit
are determined from the public omission set. The encryption function takes the
second vector only at those positions. Bracket notation uses the additive
group convention.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

/-- The entries at one omitted second-side position, in the paper's order. -/
structure QuadOmitted (F : def_pairing) (κ : ℕ) (d : F.Desc κ) where
  two : F.Carrier .two κ d
  one : Fin 2 → F.Carrier .one κ d

variable {F : def_pairing} {κ u v : ℕ} {d : F.Desc κ}

def QuadOmitted.add (x y : QuadOmitted F κ d) : QuadOmitted F κ d :=
  ⟨x.two + y.two, fun i => x.one i + y.one i⟩

def QuadOmitted.neg (x : QuadOmitted F κ d) : QuadOmitted F κ d :=
  ⟨-x.two, fun i => -x.one i⟩

/-- The rows of the two public arrays required for every guess at position `j`. -/
def quadOmittedBase (pk : QuadPublicKey F κ d u v) (r : QuadEncTape (F.Scalar κ d))
    (j : Fin v) : QuadOmitted F κ d :=
  ⟨quadGroupRowProduct r.r₂ pk.a₂ j,
    fun i => quadGroupRowProduct r.r₀ pk.a₀w₀ (.inl (i, j))⟩

/-- The omitted entries if the private sum is `z` in the field. -/
def quadOmitted (pk : QuadPublicKey F κ d u v) (r : QuadEncTape (F.Scalar κ d))
    (j : Fin v) (z : F.Scalar κ d) : QuadOmitted F κ d :=
  (quadOmittedBase pk r j).add
    ⟨bracketElement F .two κ d z, fun i => bracketElement F .one κ d (r.r₁ i * z)⟩

def quadOmittedAt (ct : QuadCiphertext F κ d u v) (j : Fin v) : QuadOmitted F κ d :=
  ⟨ct.y₂ j, fun i => ct.y₀ (.inl (i, j))⟩

abbrev EasyPosition (omissions : Finset (Fin v)) := {j : Fin v // j ∉ omissions}

/-- All transmitted fields, indexed by the public omission set. -/
structure PartialQuadCiphertext (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (u v : ℕ)
    (omissions : Finset (Fin v)) where
  c₀ : Fin 3 → F.Carrier .one κ d
  y₁ : Fin u → F.Carrier .one κ d
  y₀Left : Fin 2 → EasyPosition omissions → F.Carrier .one κ d
  y₀Right : Fin u → Fin 2 → F.Carrier .one κ d
  y₂ : EasyPosition omissions → F.Carrier .two κ d

/-- Construct only the transmitted fields. There is no input for any omitted position. -/
def quadEncryptPartial (pk : QuadPublicKey F κ d u v) (r : QuadEncTape (F.Scalar κ d))
    (z₁ : Fin u → F.Scalar κ d) (omissions : Finset (Fin v))
    (z₂ : EasyPosition omissions → F.Scalar κ d) : PartialQuadCiphertext F κ d u v omissions :=
  let y₁ := fun i => quadGroupRowProduct r.r₁ pk.a₁One i + bracketElement F .one κ d (z₁ i)
  let entry := fun j : EasyPosition omissions => quadOmitted pk r j.val (z₂ j)
  { c₀ := quadGroupRowProduct r.r₀ pk.a₀
    y₁ := y₁
    y₀Left := fun i j => (entry j).one i
    y₀Right := fun i h => quadGroupRowProduct r.r₀ pk.a₀w₀ (.inr (i, h)) + r.r₂ h • y₁ i
    y₂ := fun j => (entry j).two }

def quadErase (ct : QuadCiphertext F κ d u v) (omissions : Finset (Fin v)) :
    PartialQuadCiphertext F κ d u v omissions where
  c₀ := ct.c₀
  y₁ := ct.y₁
  y₀Left i j := ct.y₀ (.inl (i, j.val))
  y₀Right i h := ct.y₀ (.inr (i, h))
  y₂ j := ct.y₂ j.val

namespace PartialQuadCiphertext

variable {omissions : Finset (Fin v)}

/-- Insert the omitted triples into exactly the public missing positions. -/
def complete (ct : PartialQuadCiphertext F κ d u v omissions)
    (fill : (j : Fin v) → j ∈ omissions → QuadOmitted F κ d) : QuadCiphertext F κ d u v where
  c₀ := ct.c₀
  y₁ := ct.y₁
  y₀ := fun
    | .inl (i, j) => if h : j ∈ omissions then (fill j h).one i else ct.y₀Left i ⟨j, h⟩
    | .inr (i, h) => ct.y₀Right i h
  y₂ := fun j => if h : j ∈ omissions then (fill j h).two else ct.y₂ ⟨j, h⟩

/-- Encode fields in quadratic ciphertext order, with omitted fields absent. -/
def words (ct : PartialQuadCiphertext F κ d u v omissions) : List Bool :=
  let one := fun x => List.ofFn (F.encode .one κ d x)
  let two := fun x => List.ofFn (F.encode .two κ d x)
  let easy := (List.finRange v).flatMap fun j =>
    if h : j ∈ omissions then [] else [(⟨j, h⟩ : EasyPosition omissions)]
  (List.finRange 3).flatMap (fun i => one (ct.c₀ i)) ++
    (List.finRange u).flatMap (fun i => one (ct.y₁ i)) ++
    (List.finRange 2).flatMap (fun i => easy.flatMap (fun j => one (ct.y₀Left i j))) ++
    (List.finRange u).flatMap (fun i => (List.finRange 2).flatMap (fun h => one (ct.y₀Right i h))) ++
    easy.flatMap (fun j => two (ct.y₂ j))

end PartialQuadCiphertext

end Obfuscation.FE1

end
