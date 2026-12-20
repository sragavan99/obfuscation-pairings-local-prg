module

public import Obfuscation.Defs.FE1.SelectiveSecurity

/-!
Provenance: new-here — `lem:fe-selective`.

The statement uses the actual joint setup and encryption tapes, with a
fixed polynomial envelope for the test's padded encoding. The
test pays for all viewWidth(Y) input ports, including the padding. A test
adapted from the shorter native view must budget for these ports. The statement
chooses both the envelope and one reserve polynomial before the instance,
test size, mass and gaps. The paper uses a reserve of at least 16(1 + K_FE + F_*).
The game uses only the output native length and discards the first-good
residual once across both sides. The common-kernel comparisons of `lem:selector`,
`lem:order` and `lem:exp-garbling-hybrid` leave sizes and gaps unrestricted. This lemma's
proof constructs its own size-bounded reductions and charges their bounded
draws at both real endpoints and both ends of every comparison.
The setup matrices count among the real-endpoint draws. The separate maxima
give the sharp gap. The corollary uses the same polynomial reserve and
replaces the two maxima by the combined bound. The paper specializes
the concrete gap to the sub-exponential onsets in `rem:fe-onsets`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `lem:fe-selective` states the sharp selective gap for the native view. -/
def lem_fe_selective : Prop :=
  ∀ (C : Configuration) (valid : C.Valid),
    ∃ viewWidth reductionReserve : Polynomial ℕ,
      (∀ I, C.ValidInstance I → NativeViewFits C I
        (viewWidth.eval (I.innerY C.generator C.compression C.constants))) ∧
      NativeSelectiveGuarantee C valid viewWidth reductionReserve SecurityCounts.sharpError

/-- `lem:fe-selective` also gives this common-bound consequence with the same reserve. -/
def cor_fe_selective_common : Prop :=
  ∀ (C : Configuration) (valid : C.Valid) (viewWidth reductionReserve : Polynomial ℕ),
    NativeSelectiveGuarantee C valid viewWidth reductionReserve SecurityCounts.sharpError →
    NativeSelectiveGuarantee C valid viewWidth reductionReserve SecurityCounts.commonError

end Obfuscation.Statements

end
