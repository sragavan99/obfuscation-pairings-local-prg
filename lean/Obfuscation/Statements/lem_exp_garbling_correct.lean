module

public import Obfuscation.Defs.ExpGarbling.Evaluation

/-!
Provenance: new-here — `lem:exp-garbling-correct`.

Lean gives the local exponent identity and the all-tape evaluation law.
The order premise is the candidate order from `lem:routing` (A). Group
operations use the additive pairing interface. The conclusion holds for
the selected and complete forms of the layout. The opened powers are the interface with the
quadratic decoder and the power opening. The proof obligation starts after
those steps produce their prescribed powers.
-/

@[expose] public section

namespace Obfuscation.Statements

open Routing ExpGarbling

/-- `lem:exp-garbling-correct` applies to the routed layout in its public
topological order. For every plaintext, every B tape and every output array,
give the evaluator [B]₂ and [d′]T for each of the Am positions at each of the
M² sites. For any gate and any semantic input tuple, subtracting the active
pads from the row selected by the active colours leaves the indicated
output-label bit in the exponent. Evaluating sources and then gates in the
public order recovers the complete active label of each wire and the exact
ordered plaintext outputs. In particular the claim requires no restriction
on equal raw labels or colliding residues. -/
def lem_exp_garbling_correct : Prop :=
  ∀ (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (q n o ellP hS P0 : ℕ),
    0 < q → OrderedCandidateGraph q →
    ∀ (layout : Layout q n o) (output : OutputMatrix hS P0 (M q))
    (reserve : wireCoinCount q ellP ≤ P0) (x : def_bits n) (tape : def_bits (NB ellP)),
    let coins := wireCoins output reserve
    let powers := openedTranscript F κ d tape (transcriptExponent layout output reserve x tape)
    (∀ (v : Position q) (g : Gate v), layout.cell v = .gate g →
      ∀ (b : def_bits g.arity) (k : Fin (ellM ellP)),
        gateBitPower F κ d powers g (fun j => label coins (g.input j).position (b j)) k =
          bracketElement F .target κ d ((label coins v (g.table b) k).toNat : F.Scalar κ d)) ∧
    (∀ v, decodeLabels F κ d layout powers v = label coins v (layout.values x v)) ∧
    decodeOutputs F κ d layout powers = layout.eval x

end Obfuscation.Statements

end
