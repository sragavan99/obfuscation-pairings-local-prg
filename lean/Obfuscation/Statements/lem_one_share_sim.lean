module

public import Obfuscation.Defs.Sharing.Simulation
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
Provenance: new-here — `lem:one-share-sim`.

Fix the public data, one share, and the other shares' arrays. The selected
array is uniformly random, independently of the one global additive split.
The unselected input shares and the wire coins at their own addresses are each
jointly uniform. All offset reads reuse the same wire coins. The tree-incidence
map is injective with image the even-parity subspace, giving uniform vertices
subject to the required XOR when its edge bits are uniform. The aggregate
source-two powers and the emitted bits are jointly simulatable from `[d′]₂`
and `[B]₂` with error at most `A_m M² · 2^(-2W^4)`. The kernel uses standard
smudging to replace each true `y` by the known sum of other mask words plus a
fresh uniform integer in `[0,2^L_ω)`, and computes `[ω]₂ = [y]₂/[d′]₂`.
The aggregate is in source two at this switch and in the target group for
decoding. Lean's formula-realization
premise is the conclusion used from `lem:formula` for the chosen formulas.
The caller fixes `data` independently of `x` and `rawB` as in `TrackD.realizesOpening_of_formula`.
-/

@[expose] public section

namespace Obfuscation.Statements

open ExpGarbling LocalVariables OpenPower Routing
open scoped BigOperators ENNReal

/-- `lem:one-share-sim` gives the exact local laws and the joint distance bound. -/
def lem_one_share_sim : Prop :=
  (∀ XLen h (u : Fin (h + 1)) (X : def_bits XLen),
    Sharing.outsideInputsLaw u X = Cslib.Probability.PMF.uniformOfFintype (SharingInputShares XLen h)) ∧
  (∀ q ellP W h S₀ (u : Fin (h + 1))
      (outside : Fin h → Sharing.ShareArray (Routing.M q) (Sharing.outputTypeCount q ellP W h S₀)),
    Sharing.wireCoinsLaw u outside = Cslib.Probability.PMF.uniformOfFintype
      (Sharing.ShareArray (Routing.M q) (wireCoinCount q ellP))) ∧
  (∀ q ellP W h S₀
      (output : OutputMatrix (h + 1) (Sharing.outputTypeCount q ellP W h S₀) (Routing.M q))
      (site : Site q) (wire : WireVariable q ellP),
    let address := applyOffset wire.1 site
    localValue (Sharing.slotPrefixFits q ellP W h S₀) output site (.inl wire) =
      Sharing.wireCoinGrid output wire.2 address.column address.row) ∧
  (∀ m : ℕ,
    Function.Injective (Sharing.treeIncidence (m := m)) ∧
    ∀ bits : Sharing.TreeVertex m → ZMod 2,
      (∃ pads : Sharing.TreeEdge m → ZMod 2, Sharing.treeIncidence pads = bits) ↔ (∑ v, bits v) = 0) ∧
  ∀ (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (q n o ellP W h S₀ : ℕ)
      (data : Sharing.SharingPublic q ellP W h S₀ (n + NB ellP)) (layout : Layout q n o)
      (x : def_bits n) (rawB : def_bits (NB ellP)) (u : Fin (h + 1))
      (outside : Fin h → Sharing.ShareArray (Routing.M q) (Sharing.outputTypeCount q ellP W h S₀)),
    Sharing.RealizesOpening data layout x rawB →
    Cslib.Probability.CloseTo (Sharing.realLaw F κ d data layout x rawB u outside)
      (Sharing.idealLaw F κ d data layout x rawB u outside)
      ((↑(AM q ellP * Routing.M q ^ 2) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * W ^ 4))⁻¹)

end Obfuscation.Statements

end
