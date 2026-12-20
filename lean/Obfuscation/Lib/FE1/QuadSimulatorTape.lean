module

public import Obfuscation.Defs.FE1.QuadOrderHybrid
public import Obfuscation.Lib.FE1.SelectiveFieldCharges
import CslibFrontier.Probability.PMF.Uniform

/-!
Checks the exact and bounded fair-bit tapes of the quadratic-order simulator.
Outside Lean: Mathlib's `Equiv.sumArrowEquivProdArrow`, `Equiv.curry` and finite
cardinalities, and cslib-frontier's `PMF.uniformOfFintype_map_equiv`,
`PMF.uniformOfFintype_prod`, `PMF.pi_map` and `PMF.dist_map_le`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Matrix Cslib.Probability.PMF

/-- Distinct field slots for the stack and the six independent simulator arrays. -/
abbrev QuadSimulatorSlot (u v : ℕ) :=
  (Fin 2 × Fin 3) ⊕ (Fin 3 ⊕ ((Fin 2 × QuadStackIndex u v) ⊕ (QuadStackIndex u v ⊕
    ((Fin 2 × Fin u) ⊕ ((Fin 2 × Fin v) ⊕ (Fin u ⊕ Fin v))))))

theorem card_quadSimulatorSlot (u v : ℕ) :
    Fintype.card (QuadSimulatorSlot u v) = 9 + 9 * (u + v) := by
  simp only [QuadSimulatorSlot, QuadStackIndex, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

namespace QuadSimulatorSlot

variable {u v : ℕ}

def A₀ (i : Fin 2) (j : Fin 3) : QuadSimulatorSlot u v := .inl (i, j)
def c₀ (j : Fin 3) : QuadSimulatorSlot u v := .inr (.inl j)
def product (i : Fin 2) (j : QuadStackIndex u v) : QuadSimulatorSlot u v := .inr (.inr (.inl (i, j)))
def y₀ (j : QuadStackIndex u v) : QuadSimulatorSlot u v := .inr (.inr (.inr (.inl j)))
def A₁ (i : Fin 2) (j : Fin u) : QuadSimulatorSlot u v := .inr (.inr (.inr (.inr (.inl (i, j)))))
def A₂ (i : Fin 2) (j : Fin v) : QuadSimulatorSlot u v := .inr (.inr (.inr (.inr (.inr (.inl (i, j))))))
def y₁ (j : Fin u) : QuadSimulatorSlot u v := .inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))
def y₂ (j : Fin v) : QuadSimulatorSlot u v := .inr (.inr (.inr (.inr (.inr (.inr (.inr j))))))

end QuadSimulatorSlot

variable {F : def_pairing} {κ u v Q : ℕ} {d : F.Desc κ}

def quadSimulatorStack (tape : QuadSimulatorSlot u v → F.Scalar κ d) :
    Matrix (Fin 3) (Fin 3) (F.Scalar κ d) :=
  quadSimStack (fun i j => tape (QuadSimulatorSlot.A₀ i j)) (tape ∘ QuadSimulatorSlot.c₀)

/-- The nonsingular computation, with the numerical arrays provided explicitly. -/
def quadSimulatorPayload (forms : Fin Q → QuadForm (F.Scalar κ d) u v)
    (powers : Fin Q → F.Carrier .two κ d) (tape : QuadSimulatorSlot u v → F.Scalar κ d) :
    def_bits (quadViewLength F κ u v Q) :=
  let a₀ := fun i j => tape (QuadSimulatorSlot.A₀ i j)
  let c₀ := tape ∘ QuadSimulatorSlot.c₀
  let prod' := fun i j => tape (QuadSimulatorSlot.product i j)
  let y₀ := tape ∘ QuadSimulatorSlot.y₀
  let a₁ := fun i j => tape (QuadSimulatorSlot.A₁ i j)
  let a₂ := fun i j => tape (QuadSimulatorSlot.A₂ i j)
  let y₁ := tape ∘ QuadSimulatorSlot.y₁
  let y₂ := tape ∘ QuadSimulatorSlot.y₂
  let pk : QuadPublicKey F κ d u v :=
    ⟨def_bracket F .one κ d a₀, def_bracket F .one κ d prod',
      def_bracket F .one κ d a₁, def_bracket F .two κ d a₁, def_bracket F .two κ d a₂⟩
  let keys := fun q => quadSimKey (quadSimulatorStack tape) pk prod' y₀ y₁ y₂ (forms q) (powers q)
  let ct : QuadCiphertext F κ d u v :=
    ⟨bracketElement F .one κ d ∘ c₀, bracketElement F .one κ d ∘ y₁,
      bracketElement F .one κ d ∘ y₀, bracketElement F .two κ d ∘ y₂⟩
  quadEncodeView pk keys ct

def quadSimulatorOnTape (forms : Fin Q → QuadForm (F.Scalar κ d) u v)
    (powers : Fin Q → F.Carrier .two κ d) (tape : QuadSimulatorSlot u v → F.Scalar κ d) :
    Option (def_bits (quadViewLength F κ u v Q)) :=
  if (quadSimulatorStack tape).det = 0 then none else some (quadSimulatorPayload forms powers tape)

private theorem bind_uniformSum {α β R X : Type} [Fintype (α ⊕ β → R)]
    [Fintype (α → R)] [Fintype (β → R)] [Nonempty R] (f : (α ⊕ β → R) → PMF X) :
    (PMF.uniformOfFintype _).bind f =
      (PMF.uniformOfFintype (α → R)).bind fun a =>
        (PMF.uniformOfFintype (β → R)).bind fun b => f (Sum.elim a b) := by
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.sumArrowEquivProdArrow α β R).symm,
    ← PMF.uniformOfFintype_prod, PMF.bind_map, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

private theorem bind_uniformMatrix {α β R X : Type} [Fintype (α × β → R)]
    [Fintype (Matrix α β R)] [Nonempty R] [Nonempty (Matrix α β R)]
    (f : (α × β → R) → PMF X) :
    (PMF.uniformOfFintype _).bind f =
      (PMF.uniformOfFintype (Matrix α β R)).bind fun M => f (fun i => M i.1 i.2) := by
  let e : Matrix α β R ≃ (α × β → R) := (Equiv.curry α β R).symm
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  rfl

set_option synthInstance.maxSize 512 in
/-- Pre-sampling all the arrays preserves the exact law, including the abort. -/
theorem quadSimulatorOnTape_uniform (forms : Fin Q → QuadForm (F.Scalar κ d) u v)
    (powers : Fin Q → F.Carrier .two κ d) :
    (PMF.uniformOfFintype (QuadSimulatorSlot u v → F.Scalar κ d)).map
      (quadSimulatorOnTape forms powers) = quadOrderFromPowers forms powers := by
  rw [← PMF.bind_pure_comp]
  simp only [Function.comp_def]
  rw [bind_uniformSum (f := fun x => PMF.pure (quadSimulatorOnTape forms powers x))]
  rw [bind_uniformMatrix]
  simp only [quadOrderFromPowers, quadOrderGivenUniformStack, quadRowSample, Bool.false_eq_true,
    ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply congrArg (PMF.bind _)
  funext a₀
  rw [bind_uniformSum]
  apply congrArg (PMF.bind _)
  funext c₀
  by_cases h : (quadSimStack a₀ c₀).det = 0
  · simp only [quadSimulatorOnTape, quadSimulatorStack, QuadSimulatorSlot.A₀, QuadSimulatorSlot.c₀,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, h, ↓reduceIte, PMF.bind_const]
  · simp only [quadSimulatorOnTape, quadSimulatorStack, QuadSimulatorSlot.A₀, QuadSimulatorSlot.c₀,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr, h, ↓reduceIte,
      quadSimGivenStack, PMF.map_bind, PMF.map_comp]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    simp only [bind_uniformSum, bind_uniformMatrix]
    rfl

/-- A field slot is read by reducing a fixed-width fair word modulo the public order. -/
abbrev quadSimulatorBounded {w : ℕ} (forms : Fin Q → QuadForm (F.Scalar κ d) u v)
    (powers : Fin Q → F.Carrier .two κ d) (tape : QuadSimulatorSlot u v → def_bits w) :
    Option (def_bits (quadViewLength F κ u v Q)) :=
  quadSimulatorOnTape forms powers (fun i => modPDraw (tape i))

theorem Configuration.quadSimulatorBounded_dist (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I)
    {d : C.pairing.Desc (C.groupIndex I)} (hd : d ∈ (C.pairing.setup (C.groupIndex I)).support)
    (forms : Fin Q → QuadForm (C.pairing.Scalar (C.groupIndex I) d) u v)
    (powers : Fin Q → C.pairing.Carrier .two (C.groupIndex I) d) :
    dist ((PMF.uniformOfFintype (QuadSimulatorSlot u v → def_bits (C.scalarTapeWidth I))).map
      (quadSimulatorBounded forms powers)) (quadOrderFromPowers forms powers) ≤
      ((9 + 9 * (u + v) : ℕ) : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  let read (i : QuadSimulatorSlot u v) (word : def_bits (C.scalarTapeWidth I)) :
      C.pairing.Scalar (C.groupIndex I) d := modPDraw word
  rw [← quadSimulatorOnTape_uniform forms powers]
  have hcoin : (PMF.uniformOfFintype (QuadSimulatorSlot u v → def_bits (C.scalarTapeWidth I))).map
      (fun bits i => read i (bits i)) = PMF.pi fun _ : QuadSimulatorSlot u v =>
        modPDrawLaw (C.scalarTapeWidth I) (C.pairing.order (C.groupIndex I) d) := by
    rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map (fun _ => PMF.uniformOfFintype _) read]
    rfl
  have hmap := congrArg (PMF.map (quadSimulatorOnTape forms powers)) hcoin
  rw [PMF.map_comp] at hmap
  rw [show (quadSimulatorBounded forms powers) =
    quadSimulatorOnTape forms powers ∘ (fun bits i => read i (bits i)) from rfl, hmap]
  exact (PMF.dist_map_le _ _ _).trans (by
    simpa only [card_quadSimulatorSlot] using C.boundedFieldDraws_dist I valid shape
      (fun _ : QuadSimulatorSlot u v => d) (fun _ => hd))

end Obfuscation.FE1

end
