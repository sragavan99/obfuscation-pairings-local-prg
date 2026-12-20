module

public import Obfuscation.Lib.FE1.OrderQuadAuxCircuit
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Checks the complete quadratic word for a fixed master key, fixed forms, and
fixed rows, using bounded circuits for the two potentially live operands.
Outside Lean: Mathlib's `finProdFinEquiv` and `Fintype.card_fin`, and Lean's sum eliminators.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ u v Q n : ℕ} {α : Type} {src : α → def_bits n} {d : F.Desc κ}

/-- The ciphertext port count times a common bound on its four coordinates, with fixed key bits. -/
def earlierQuadGates (F : def_pairing) (κ u v Q entry : ℕ) : ℕ :=
  quadPublicKeyLength F κ u v + groupMatrixLength F κ .two Q 3 +
    (3 + (u + ((2 * v + 2 * u) + v))) *
      (entry + F.scalarLength κ + 2 * F.elementLength .one κ + F.elementLength .two κ +
        5 * quadProcessorUnit F κ)

private theorem groupVector_computes (K : QuadProcessor F κ src) (s : PairingSide) {width cost : ℕ}
    (values : (x : α) → Fin width → K.Group s x)
    (h : ∀ i, K.GroupComputes s (fun x => values x i) cost) :
    QuadComputes src (fun x => quadEncodeVector (F.encode s κ (K.desc x)) (values x)) (width * cost) := by
  have hv := QuadComputes.family_uniform
    (fun i x => F.encode s κ (K.desc x) (values x i)) finProdFinEquiv.symm h
  simpa only [Fintype.card_fin] using hv.eq_output
    (f' := fun x => quadEncodeVector (F.encode s κ (K.desc x)) (values x)) (fun _ => rfl)

set_option maxHeartbeats 1000000 in
/-- At an earlier description fixed by the advice, the typed ciphertext is affine in its inputs. -/
theorem earlierQuad_computes (readDesc : QuadComputes src (fun _ => F.encodeDesc κ d) 0)
    (master : QuadMasterKey F κ d u v) (rows : QuadEncTape (F.Scalar κ d))
    (forms : Fin Q → QuadForm (F.Scalar κ d) u v)
    (left : α → Fin u → F.Scalar κ d) (right : α → Fin v → F.Scalar κ d) {entry : ℕ}
    (hLeft : ∀ i, QuadComputes src (fun x => F.encodeScalar κ d (left x i)) entry)
    (hRight : ∀ i, QuadComputes src (fun x => F.encodeScalar κ d (right x i)) entry) :
    QuadComputes src (fun x => quadEncodeView master.publicKey ((def_quad_scheme F κ u v).key master ∘ forms)
      ((def_quad_scheme F κ u v).encryptOnTape master.publicKey (left x) (right x) rows))
      (earlierQuadGates F κ u v Q entry) := by
  let K : QuadProcessor F κ src := ⟨fun _ => d, readDesc⟩
  let U := quadProcessorUnit F κ
  let e₁ := F.elementLength .one κ
  let e₂ := F.elementLength .two κ
  let b := F.scalarLength κ
  let cap := entry + b + 2 * e₁ + e₂ + 5 * U
  let pk := master.publicKey
  let ct x := (def_quad_scheme F κ u v).encryptOnTape pk (left x) (right x) rows
  have fixed (s : PairingSide) (a : F.Carrier s κ d) : K.GroupComputes s (fun _ => a) (F.elementLength s κ) :=
    QuadComputes.const (F.encode s κ d a)
  have scalar (a : F.Scalar κ d) : K.ScalarComputes (fun _ => a) b :=
    QuadComputes.const (F.encodeScalar κ d a)
  have hc₀ (i : Fin 3) : K.GroupComputes .one (fun x => (ct x).c₀ i) cap := by
    exact (fixed .one (quadGroupRowProduct rows.r₀ pk.a₀ i)).budget (by unfold cap; omega)
  have hy₁ (i : Fin u) : K.GroupComputes .one (fun x => (ct x).y₁ i) (entry + e₁ + 3 * U) := by
    have h := K.groupAdd (fixed .one (quadGroupRowProduct rows.r₁ pk.a₁One i)) (K.bracket .one (hLeft i))
    exact h.budget (by change e₁ + (entry + 2 * U) + U ≤ _; omega)
  have hy₂ (i : Fin v) : K.GroupComputes .two (fun x => (ct x).y₂ i) cap := by
    have h := K.groupAdd (fixed .two (quadGroupRowProduct rows.r₂ pk.a₂ i)) (K.bracket .two (hRight i))
    exact h.budget (by change e₂ + (entry + 2 * U) + U ≤ cap; unfold cap; omega)
  have hy₀ (i : QuadStackIndex u v) : K.GroupComputes .one (fun x => (ct x).y₀ i) cap := by
    have hc := fixed .one (quadGroupRowProduct rows.r₀ pk.a₀w₀ i)
    rcases i with ⟨j, k⟩ | ⟨j, k⟩
    · have h := K.groupAdd hc (K.bracket .one (K.scalarMul (scalar (rows.r₁ j)) (hRight k)))
      exact h.budget (by change e₁ + (b + entry + U + 2 * U) + U ≤ cap; unfold cap; omega)
    · have h := K.groupAdd hc (K.groupSmul (scalar (rows.r₂ k)) (hy₁ j))
      exact h.budget (by change e₁ + (b + (entry + e₁ + 3 * U) + U) + U ≤ cap; unfold cap; omega)
  have hw₀ := groupVector_computes K .one (fun x => (ct x).c₀) hc₀
  have hCap : entry + e₁ + 3 * U ≤ cap := by unfold cap; omega
  have hw₁ := groupVector_computes K .one (fun x => (ct x).y₁)
    (fun i => (hy₁ i).budget hCap)
  have hw₂ := groupVector_computes K .one (fun x => (ct x).y₀ ∘ (quadStackIndexEquiv u v).symm)
    (fun i => hy₀ ((quadStackIndexEquiv u v).symm i))
  have hw₃ := groupVector_computes K .two (fun x => (ct x).y₂) hy₂
  have hCt : QuadComputes src (fun x => quadEncodeCiphertext (ct x))
      (3 * cap + (u * cap + ((2 * v + 2 * u) * cap + v * cap))) :=
    hw₀.append (hw₁.append (hw₂.append hw₃))
  let hp := QuadComputes.const (src := src) (quadEncodePublicKey pk)
  let hk := QuadComputes.const (src := src) (encodeGroupMatrix F κ .two d ((def_quad_scheme F κ u v).key master ∘ forms))
  have hview := hp.append (hk.append hCt)
  refine hview.budget ?_
  unfold earlierQuadGates cap U e₁ e₂ b
  simp only [Nat.add_mul]
  omega

end Obfuscation.FE1
