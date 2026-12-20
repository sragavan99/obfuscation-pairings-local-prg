module

public import Obfuscation.Defs.Indist
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product.Split

/-!
Outside Lean: `Cslib.Probability.PMF` (`uniformOfFintype_map_equiv`, `uniformOfFintype_prod`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`BitString.equivFin`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.blocksEquiv`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_pi_map_comp_embedding`),
`CslibFrontier.Probability.Product` (`pi_uniformOfFintype`, `pi_map`), and
Mathlib's finite sum, product and function equivalences and `PMF.map_bind`, `PMF.map_comp`.

Cutting the fair tape at its fixed boundaries makes the
secret prefix and the bucket tapes independent and uniform. Each bucket
decodes into a uniform threshold integer and independent uniform grid cells.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib
open Cslib.Probability.PMF (pi pi_map pi_uniformOfFintype uniformOfFintype uniformOfFintype_map_equiv
  uniformOfFintype_prod uniformOfFintype_pi_map_comp_embedding)

/-- One bucket's threshold integer and its independent grid positions. -/
abbrev BucketTape (u A c : ℕ) := Fin (2 ^ u) × (Fin A → Fin (2 ^ c * 2 ^ c))

/-- Two c-bit coordinate fields encode one grid position in row-major order. -/
def lfnHitTapeEquiv (c : ℕ) : def_bits (c + c) ≃ Fin (2 ^ c * 2 ^ c) :=
  (Fin.appendEquiv c c).symm.trans
    ((Equiv.prodCongr (BitString.equivFin c) (BitString.equivFin c)).trans finProdFinEquiv)

/-- Decode the threshold word, then the pair of coordinate words for each hit. -/
def lfnBucketTapeEquiv (u A c : ℕ) : def_bits (u + A * (c + c)) ≃ BucketTape u A c :=
  (Fin.appendEquiv u _).symm.trans (Equiv.prodCongr (BitString.equivFin u)
    (BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => lfnHitTapeEquiv c)))

/-- Decode the secret and bucket tapes from their consecutive prefix of the full tape. -/
def lfnTapeParts {m n K u A c : ℕ} (fit : n + K * (u + A * (c + c)) ≤ m)
    (tape : def_bits m) : def_bits n × (Fin K → BucketTape u A c) :=
  let front := (Fin.appendEquiv n (K * (u + A * (c + c)))).symm (fun j => tape (Fin.castLE fit j))
  (front.1, fun b => lfnBucketTapeEquiv u A c (BitString.block front.2 b))

/-- The index of a bit inside a bucket's tape chunk. -/
def lfnBucketTapeIndex {m n K u A c : ℕ} (fit : n + K * (u + A * (c + c)) ≤ m)
    (b : Fin K) (j : Fin (u + A * (c + c))) : Fin m :=
  Fin.castLE fit (Fin.natAdd n (finProdFinEquiv (b, j)))

theorem lfnTapeParts_secret {m n K u A c : ℕ} (fit : n + K * (u + A * (c + c)) ≤ m)
    (tape : def_bits m) (j : Fin n) :
    (lfnTapeParts fit tape).1 j = tape (Fin.castLE fit (Fin.castAdd _ j)) := rfl

theorem lfnTapeParts_threshold {m n K u A c : ℕ} (fit : n + K * (u + A * (c + c)) ≤ m)
    (tape : def_bits m) (b : Fin K) :
    ((lfnTapeParts fit tape).2 b).1 = BitString.equivFin u
      (fun j => tape (lfnBucketTapeIndex fit b (Fin.castAdd _ j))) := rfl

theorem lfnTapeParts_coordinates {m n K u A c : ℕ} (fit : n + K * (u + A * (c + c)) ≤ m)
    (tape : def_bits m) (b : Fin K) (h : Fin A) :
    finProdFinEquiv.symm (((lfnTapeParts fit tape).2 b).2 h) =
      (BitString.equivFin c (fun j => tape (lfnBucketTapeIndex fit b
        (Fin.natAdd u (finProdFinEquiv (h, Fin.castAdd c j))))),
      BitString.equivFin c (fun j => tape (lfnBucketTapeIndex fit b
        (Fin.natAdd u (finProdFinEquiv (h, Fin.natAdd c j)))))) :=
  Equiv.symm_apply_apply finProdFinEquiv _

/-- A fair tape splits into an independent uniform secret and independent uniform buckets. -/
theorem lfnTapeParts_uniform {m n K u A c : ℕ} (fit : n + K * (u + A * (c + c)) ≤ m) :
    (uniformBits m).map (lfnTapeParts fit) = uniformOfFintype (def_bits n × (Fin K → BucketTape u A c)) := by
  let e : def_bits (n + K * (u + A * (c + c))) ≃ def_bits n × (Fin K → BucketTape u A c) :=
    (Fin.appendEquiv n _).symm.trans (Equiv.prodCongr (Equiv.refl _)
      (BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => lfnBucketTapeEquiv u A c)))
  change (uniformBits m).map (e ∘ fun tape j => tape (Fin.castLE fit j)) = _
  rw [← PMF.map_comp]
  have hPrefix : (uniformBits m).map (fun tape j => tape (Fin.castLE fit j)) =
      uniformBits (n + K * (u + A * (c + c))) :=
    uniformOfFintype_pi_map_comp_embedding ⟨Fin.castLE fit, Fin.castLE_injective fit⟩
  rw [hPrefix]
  exact uniformOfFintype_map_equiv e

/-- After applying a fixed function to each bucket, the bucket outputs are still independent. -/
theorem lfnTapeParts_map {α : Type} [Finite α] {m n K u A c : ℕ}
    (fit : n + K * (u + A * (c + c)) ≤ m) (f : BucketTape u A c → α) :
    (uniformBits m).map (fun tape =>
      let parts := lfnTapeParts fit tape
      (parts.1, fun b : Fin K => f (parts.2 b))) =
      (uniformBits n).bind (fun s =>
        (pi fun _ : Fin K => (uniformOfFintype (BucketTape u A c)).map f).map (fun vals => (s, vals))) := by
  change (uniformBits m).map ((fun p : def_bits n × (Fin K → BucketTape u A c) =>
    (p.1, fun b : Fin K => f (p.2 b))) ∘ lfnTapeParts fit) = _
  rw [← PMF.map_comp, lfnTapeParts_uniform, ← uniformOfFintype_prod, PMF.map_bind]
  apply congrArg ((uniformBits n).bind)
  funext s
  rw [PMF.map_comp, ← pi_uniformOfFintype, pi_map (fun _ : Fin K => uniformOfFintype (BucketTape u A c))
    (fun _ => f), PMF.map_comp]
  rfl

end Obfuscation.SPRG

end
