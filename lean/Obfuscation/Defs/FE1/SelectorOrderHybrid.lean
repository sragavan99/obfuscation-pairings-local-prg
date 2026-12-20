module

public import Obfuscation.Defs.FE1.EncodedSelector
public import Obfuscation.Defs.FE1.QuadViewCodec
public import Obfuscation.Defs.FE1.SelectorHybrid

/-!
Provenance: new-here — `lem:order` (ii)–(iii), `lem:selector` and `lem:masked-shares`.

The selector row comparisons occur before the masked-share identities.
Each identity replaces the written payload at one omission, in the public
order of grids and matchings. At the last endpoint each node uses only the
encoded entries of the preceding complete ciphertext. The outgoing
column order is the order of the public selection instructions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

inductive SelectorOrderPhase where
  | repaired
  | rows (replaced : ℕ)
  | placed

variable {F : def_pairing} {κ n : ℕ} (S : SelectionInstructions)

abbrev SelectionInstructions.Omission := Fin S.grids × Fin S.matchings

def SelectionInstructions.omissionOrdinal (pair : S.Omission) : ℕ :=
  pair.1.val * S.matchings + pair.2.val

abbrev SelectionInstructions.PowerArray (d : F.Desc κ) :=
  SelectorPowers F κ d S.matchingCap (Fin S.grids) (Fin S.matchings)

def SelectionInstructions.columnPowers {d : F.Desc κ} (powers : S.PowerArray d) :
    List (F.Carrier .two κ d) :=
  (S.outputOrder F κ).map fun (pair, guess, bit, entry) => powers pair guess bit entry

/-- Read the three omitted entries using their coordinates in the public instructions. -/
def SelectionInstructions.encodedOmissions {u v : ℕ} (old : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) (pair : S.Omission) : SelectorEncodedTriple F κ :=
  let j := S.position pair.1 pair.2
  if hj : j < v then quadEncodedOmittedAt (F := F) (κ := κ) (u := u) ct ⟨j, hj⟩
  else selectorEncodeOmitted (⟨0, fun _ => 0⟩ : QuadOmitted F κ old)

def selectorOrderPowers {A : Type} (next : F.Desc κ)
    (data : SelectorData F κ S.matchingCap (Fin S.grids) (Fin S.matchings) A) :
    SelectorOrderPhase → PMF (S.PowerArray next)
  | .repaired => selectorRepairedPowers next data
  | .rows count => selectorRowsPowers next data count
  | .placed => selectorSimulatedPowers next data.correctPayloads

/-- Exactly the row prefix, uniform placement endpoint and repair charge of one node. -/
structure SelectorOrderLinks (F : def_pairing) (κ : ℕ) (S : SelectionInstructions)
    (view : SelectorOrderPhase → BitLaw n) : Prop where
  auxiliary : ∃ (A : Type)
    (aux : F.Desc κ → PMF (SelectorData F κ S.matchingCap (Fin S.grids) (Fin S.matchings) A))
    (run : SelectorProcessor F κ S.matchingCap n (Fin S.grids) (Fin S.matchings) A),
    (∀ d ∈ (F.setup κ).support, ∀ data ∈ (aux d).support, ∀ pair,
      (data.sum pair).val ≤ S.matchingCap) ∧
    view .repaired = selectorRepairedView aux run ∧
    (∀ count, view (.rows count) = selectorRowsView aux run count) ∧
    view .placed = selectorSimulatedView aux run
  repair : dist (view .repaired) (view (.rows 0)) ≤ groupAverage F κ fun d =>
    (selectorRepairCharge (SelectorPayloadLength F κ) S.grids S.matchings S.digitBase
      (F.order κ d) : ℝ)
  rows : ∀ i : Fin (selectorComparisonCount (SelectorPayloadLength F κ) S.grids S.digitBase),
    WidthComparison F κ (S.matchings * S.digitBase) (some .two)
      (view (.rows i.val)) (view (.rows (i.val + 1)))
  placed : view (.rows (selectorComparisonCount (SelectorPayloadLength F κ) S.grids S.digitBase)) =
    view .placed

/-- Write the two shares as `U` and `E - U`, using the encoded addition circuits. -/
def selectorWrittenUniformPayload {d : F.Desc κ} (E : SelectorEncodedTriple F κ)
    (m : SelectorMasks F κ d) : def_bits (SelectorPayloadLength F κ) :=
  let U := bracketOmitted m
  let low := selectorMultiplyShares F κ (F.encodeDesc κ d) E (selectorEncodeOmitted U.neg)
  selectorJoinPayload (selectorWriteShare U) (selectorWriteEncodedShare F κ low)

/-- Replace the first `shared` payloads with fresh sharings of the complete triples. -/
def selectorResharedPowers (old next : F.Desc κ) (shared : ℕ)
    (original : SelectorPayloads F κ (Fin S.grids) (Fin S.matchings))
    (omitted : S.Omission → SelectorEncodedTriple F κ) : PMF (S.PowerArray next) :=
  (PMF.uniformOfFintype (S.Omission → SelectorMasks F κ old)).bind fun coins =>
    selectorSimulatedPowers next fun pair =>
      if S.omissionOrdinal pair < shared then selectorWrittenUniformPayload (omitted pair) (coins pair)
      else original pair

/-- Sample the powers for every incoming column, from the preceding ciphertext. -/
def selectorLevelFromOmissions {u v : ℕ} (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) (nodes : List SelectionInstructions) :
    PMF (List (F.Carrier .two κ next)) :=
  (nodes.mapM fun node =>
    (selectorResharedPowers node old next node.triples (fun _ _ => false)
      (node.encodedOmissions (u := u) old ct)).map node.columnPowers).map List.flatten

end Obfuscation.FE1

end
