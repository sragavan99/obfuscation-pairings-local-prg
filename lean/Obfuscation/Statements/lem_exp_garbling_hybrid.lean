module

public import Obfuscation.Defs.FE1.ExpGarblingHybrid
public import Obfuscation.Defs.FE1.Groups
public import Obfuscation.Defs.FE1.OrderComparison

/-!
Provenance: new-here — `lem:exp-garbling-hybrid` and `def:exp-garbling`.
The label-linear pads and point-and-permute carry the credits of
`def:exp-garbling` [GHV10, HvdHJ25, Yao86, BMR90].

The public layout is fixed. Its evaluation gives the function value, and
the index tuple, chosen share and outside arrays can be fixed in the common
readout. The raw public matrix becomes exactly uniform first. The real
challenge changes the two inactive words at the next wire to field draws,
and its random counterpart gives the law after processing that wire. Use
one width-w_B comparison in source two per wire, for n_trk M² wires in all.
The rank cost of lifting
width three is a separate contribution to the full FE count. The terminal
disclosure uses the public layout and its output value. The comparison is
stated on the fixed-width encoding consumed by the group operations.
All statistical links are stated after any shared readout of the typed
disclosure, so the one-share simulator can use them directly. The challenge
encoding is injective, so the continuation of `garblingChallengeLaw`
defines one kernel on the encoded challenge. Appending the view encoder
or the shared circuit-mixture readout gives the two comparisons by
construction. The common kernels leave size and gap unrestricted.
`widthComparison_iff_processMixture` gives the equivalent circuit-mixture form.
The proof of `lem:fe-selective` constructs its own size-bounded reductions
and charges their bounded draws, including the raw-word changes here.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1 ExpGarbling Routing
open scoped BigOperators Cslib.Probability.PMF

/-- `lem:exp-garbling-hybrid` relates the garbled disclosures by the per-wire chain. -/
def lem_exp_garbling_hybrid : Prop :=
  ∀ {F : def_pairing} (P : Theorem.PairingImplementation F) (B : SPRG.Family)
    (c : ℚ) (C : Constants) (I : Instance) (jP o : ℕ),
    P.Valid → I.Valid B c C → 6 ≤ jP →
    let q := I.gridLog B c C
    let ellP := I.drawBits B c C P jP
    let κ := I.groupParameter B c C P jP
    let W := I.groupW B c C
    let wireCount := D q * I.matrixWidth B c C ^ 2
    let reserve : ℝ := 1 / (2 : ℝ) ^ (2 * W ^ 4)
    ∀ (layout : Layout q I.messageWidth o) (x : def_bits I.messageWidth),
      let order := orderedPositions q
      let honest := garblingHonestLaw F κ ellP layout x
      let processed := garblingPrefixLaw F κ ellP layout x
      let challenge := garblingChallengeLaw F κ ellP layout x
      let terminal := garblingTerminalLaw F κ ellP layout (layout.eval x)
      order.length = wireCount ∧
      (∀ step : Fin order.length, challenge step false = processed (step.val + 1)) ∧
      processed order.length = terminal ∧
      (∀ step : Fin order.length,
        WidthComparison F κ (wB ellP) (some .two)
          ((challenge step true).map encodeGarblingView)
          ((challenge step false).map encodeGarblingView)) ∧
      ∀ {m : ℕ} (readout : GarblingView F κ q ellP → BitLaw m),
        let matrixChange := dist (honest.bind readout) ((processed 0).bind readout)
        let wordChange := fun step : Fin order.length =>
          dist ((processed step.val).bind readout) ((challenge step true).bind readout)
        matrixChange ≤ (2 * wB ellP : ℕ) * reserve ∧
        (∀ step, wordChange step ≤ 2 * reserve) ∧
        matrixChange + ∑ step, wordChange step ≤ (2 * wB ellP + 2 * wireCount : ℕ) * reserve ∧
        ∀ processors : PMF (def_circuit (garblingViewLength F κ q ellP) m),
          (∀ powers, readout powers = processors.map (fun A => evalCircuit A (encodeGarblingView powers))) →
          ∀ step : Fin order.length,
            WidthComparison F κ (wB ellP) (some .two)
              ((challenge step true).bind readout) ((challenge step false).bind readout)

end Obfuscation.Statements

end
