module

public import Obfuscation.Defs.FE1.OrderComparison
public import Obfuscation.Defs.QuadHybrid

/-!
Provenance: new-here — `lem:order` (i) and `lem:quad-instance`.
The quadratic scheme is the paper's specialization of [Wee20] Appendix A.

The five laws reuse the quadratic scheme and its exact-field games. An absent instance marks the singular-stack abort. The auxiliary
law is sampled given the receiving description before any quadratic
matrix or row. The current public key and keys arrive with the ciphertext
in the current instance word.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

inductive QuadOrderPhase where
  | honest
  | uniformStack
  | abortSingular
  | uniformFirstRow
  | uniformSecondRow

variable {F : def_pairing} {κ u v Q a : ℕ} {d : F.Desc κ}

def quadOrderHonest (out : QuadAuxData (F.Scalar κ d) u v Q a) :
    BitLaw (quadViewLength F κ u v Q) :=
  let scheme := def_quad_scheme F κ u v
  (quadSetupTapeLaw F κ d u v).bind fun setup =>
    let msk := scheme.setupOnTape d setup
    let keys := fun j => scheme.key msk (out.forms j)
    (scheme.encrypt msk.publicKey out.z₁ out.z₂).map (quadEncodeView msk.publicKey keys)

def quadOrderUniformStack (out : QuadAuxData (F.Scalar κ d) u v Q a) :
    BitLaw (quadViewLength F κ u v Q) :=
  (quadRowSample (F.Scalar κ d) 3 false).bind fun stack =>
    let A₀ := def_bracket F .one κ d stack.1
    let c₀ := bracketElement F .one κ d ∘ stack.2
    (PMF.uniformOfFintype _).bind fun A₁ =>
      (PMF.uniformOfFintype _).bind fun A₂ =>
        (PMF.uniformOfFintype _).bind fun W₀ =>
          (PMF.uniformOfFintype _).bind fun r₁ =>
            (PMF.uniformOfFintype _).map fun r₂ => quadResponseView out A₀ c₀ A₁ A₂ W₀ r₁ r₂

/-- The common post-abort wrapper for the last two comparisons and the simulator. -/
def quadOrderGivenUniformStack
    (produce : Matrix (Fin 2) (Fin 3) (F.Scalar κ d) → (Fin 3 → F.Scalar κ d) →
      BitLaw (quadViewLength F κ u v Q)) : PMF (Option (def_bits (quadViewLength F κ u v Q))) :=
  (quadRowSample (F.Scalar κ d) 3 false).bind fun (A₀, c₀) =>
    if (quadSimStack A₀ c₀).det = 0 then PMF.pure none
    else (produce A₀ c₀).map some

/-- The simulator consumes one second-source element per public column. -/
def quadOrderFromPowers (forms : Fin Q → QuadForm (F.Scalar κ d) u v)
    (powers : Fin Q → F.Carrier .two κ d) : PMF (Option (def_bits (quadViewLength F κ u v Q))) :=
  quadOrderGivenUniformStack (quadSimGivenStack F κ u v Q d forms powers)

/-- The exact-field laws for one complete quadratic instance, given its description. -/
def quadOrderGivenGroup (out : QuadAuxData (F.Scalar κ d) u v Q a) :
    QuadOrderPhase → PMF (Option (def_bits (quadViewLength F κ u v Q)))
  | .honest => (quadOrderHonest out).map some
  | .uniformStack => (quadOrderUniformStack out).map some
  | .abortSingular => quadOrderGivenUniformStack fun A₀ c₀ => quadHybridGivenStack out A₀ c₀ true true
  | .uniformFirstRow => quadOrderGivenUniformStack fun A₀ c₀ =>
      quadHybridGivenStack out A₀ c₀ false true
  | .uniformSecondRow => quadOrderFromPowers out.forms fun j =>
      bracketElement F .two κ d (quadValue out.z₁ out.z₂ (out.forms j))

/-- Draw the current group and the auxiliary data before the current instance. -/
def quadOrderView {X : Type} {n : ℕ}
    (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) u v Q a))
    (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n)
    (phase : QuadOrderPhase) : BitLaw n :=
  (F.setup κ).bind fun desc => (aux desc).bind fun (earlier, out) =>
    (quadOrderGivenGroup out phase).bind (finish desc earlier)

def quadOrderAbortCharge (F : def_pairing) (κ : ℕ) : ℝ :=
  groupAverage F κ fun desc => 1 / ((F.order κ desc : ℝ) - 1)

def quadOrderAbortProbability (F : def_pairing) (κ : ℕ) (desc : F.Desc κ) : ℝ :=
  (((quadRowSample (F.Scalar κ desc) 3 false).map fun (A₀, c₀) =>
    decide ((quadSimStack A₀ c₀).det = 0)) true).toReal

/-- The three challenges and the single statistical link of step (i). -/
structure QuadOrderLinks (F : def_pairing) (κ u v Q : ℕ) {n : ℕ}
    (view : QuadOrderPhase → BitLaw n) : Prop where
  auxiliary : ∃ (X : Type) (a : ℕ)
    (aux : (d : F.Desc κ) → PMF (X × QuadAuxData (F.Scalar κ d) u v Q a))
    (finish : F.Desc κ → X → Option (def_bits (quadViewLength F κ u v Q)) → BitLaw n),
    ∀ phase, view phase = quadOrderView aux finish phase
  stack : WidthComparison F κ 3 (some .one) (view .honest) (view .uniformStack)
  abortProbability : ∀ desc ∈ (F.setup κ).support,
    quadOrderAbortProbability F κ desc ≤ 1 / ((F.order κ desc : ℝ) - 1)
  abort : dist (view .uniformStack) (view .abortSingular) ≤ quadOrderAbortCharge F κ
  first : WidthComparison F κ u none (view .abortSingular) (view .uniformFirstRow)
  second : WidthComparison F κ v (some .two) (view .uniformFirstRow) (view .uniformSecondRow)

end Obfuscation.FE1

end
