module

public import Obfuscation.Lib.FE1.OrderEncryptionTapeLaw
public import Obfuscation.Lib.FE1.GarblingMatrix
import Obfuscation.Lib.CompilerExpansionCircuits
import Obfuscation.Proofs.lem_modp_draw
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin

/-!
Outside Lean: cslib-frontier's independent finite laws
(`PMF.pi_uniformOfFintype`, `PMF.pi_fin_succ_dep`, `PMF.dist_pi_le_sum`,
`PMF.uniformOfFintype_map_equiv`) and Mathlib's finite sums
(`Fin.sum_univ_succ`), bit indexing and list concatenation laws.

Checks the fair-bit laws of the packed blocks and the statistical charge
for replacing a block of bounded field draws by exact field draws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

theorem uniformWord_append (a b : ℕ) :
    ((uniformBits a).bind fun left => (uniformBits b).map fun right => List.ofFn left ++ List.ofFn right) =
      (uniformBits (a + b)).map List.ofFn := by
  rw [← Compiler.uniformBits_append_expansion, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, bitsAppend, List.ofFn_fin_append]

theorem uniformWord_cast {a b : ℕ} (h : a = b) :
    (uniformBits a).map List.ofFn = (uniformBits b).map List.ofFn := by
  subst b
  rfl

theorem uniformWords_ofFn {n : ℕ} (w : Fin n → ℕ) :
    (PMF.uniformOfFintype ((i : Fin n) → def_bits (w i))).map
      (fun bits => (List.ofFn fun i => List.ofFn (bits i)).flatten) =
      (uniformBits (∑ i : Fin n, w i)).map List.ofFn := by
  induction n with
  | zero =>
    simp only [Fin.sum_univ_zero, List.ofFn_zero, List.flatten_nil]
    have h : (List.ofFn : def_bits 0 → List Bool) = fun _ => [] := by funext; simp
    rw [h]
    exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  | succ n ih =>
    rw [← PMF.pi_uniformOfFintype, PMF.pi_fin_succ_dep, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, List.ofFn_succ, List.flatten_cons,
      Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ, ← uniformWord_append]
    change ((uniformBits (w 0)).bind fun left =>
      (PMF.pi (fun i : Fin n => uniformBits (w i.succ))).map
        (fun draws => List.ofFn left ++ (List.ofFn fun i => List.ofFn (draws i)).flatten)) = _
    apply congrArg ((uniformBits (w 0)).bind)
    funext left
    have h := congrArg (PMF.map (fun rest : List Bool => List.ofFn left ++ rest))
      (ih (fun i => w i.succ))
    have hPi : PMF.uniformOfFintype ((i : Fin n) → def_bits (w i.succ)) =
        PMF.pi (fun i : Fin n => uniformBits (w i.succ)) := PMF.pi_uniformOfFintype.symm
    rw [hPi] at h
    simpa only [PMF.map_comp, Function.comp_def] using h

abbrev boundedScalarDraws (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (width count : ℕ) :
    PMF (Fin count → F.Scalar κ d) :=
  PMF.pi fun _ => modPDrawLaw width (F.order κ d)

theorem boundedScalarDraws_eq (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (width count : ℕ) :
    boundedScalarDraws F κ d width count =
      (PMF.uniformOfFintype (Fin count → def_bits width)).map (fun bits i => modPDraw (bits i)) := by
  rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map]
  rfl

theorem Configuration.boundedScalarDraws_dist (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I)
    {d : C.pairing.Desc (C.groupIndex I)}
    (hd : d ∈ (C.pairing.setup (C.groupIndex I)).support) (count : ℕ) :
    dist (boundedScalarDraws C.pairing (C.groupIndex I) d (C.scalarTapeWidth I) count)
      (PMF.uniformOfFintype (Fin count → C.pairing.Scalar (C.groupIndex I) d)) ≤
      (count : ℝ) / (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) := by
  have h := lem_modp_draw C.implementation C.generator C.compression C.constants I C.groupExponent
    valid.2.1 shape valid.2.2.1 d hd
  rw [div_eq_mul_inv]
  exact modPProduct_dist (ι := Fin count) (C.scalarTapeWidth I)
    ((2 : ℝ) ^ (2 * (C.groupW I) ^ 4))⁻¹
    (h.1.trans (by simpa only [one_div] using h.2)) |>.trans_eq (by rw [Fintype.card_fin])

end Obfuscation.FE1

end
