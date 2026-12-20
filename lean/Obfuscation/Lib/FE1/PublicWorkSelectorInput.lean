module

public import Obfuscation.Lib.FE1.SelectorBlockPrinter
public import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Checks reconstruction of a selector's public data and conversion of raw
numeric register addresses into the typed inputs of its uniform printer.
Outside Lean: Lean's `Array.toList_toArray` and list indexing laws,
Mathlib's `Nat.mod_eq_of_lt`, and cslib-frontier's unary indexed tabulation
and clamped binary-to-unary conversion.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits Compiler PublicWorkNetwork Network Turing.MultiTapeTM ComputableInPolyTime

/-- Reconstruct the selector record. Clamp the unary iteration bounds to values of polynomial
size from the shape or parsed omission list. Honest records meet the clamps. -/
def selectorFromRaw (M : ℕ) (R : RawSelector) : SelectionInstructions where
  node := R.1.getD 0 0
  matchingCap := min M (R.1.getD 1 0)
  grids := min R.2.length (R.1.getD 2 0)
  matchings := min R.2.length (R.1.getD 3 0)
  omissions := R.2.toArray
  tapeStart := R.1.getD 4 0
  firstStart := R.1.getD 5 0
  secondStart := R.1.getD 6 0
  columnStart := R.1.getD 7 0

theorem selectorFromRaw_eq (M : ℕ) (S : SelectionInstructions) (hCap : S.matchingCap ≤ M)
    (hCount : S.omissions.size = S.triples) (active : 0 < S.triples) :
    selectorFromRaw M S.raw = S := by
  have hg : S.grids ≤ S.omissions.size := by
    rw [hCount]
    simpa [SelectionInstructions.triples] using Nat.mul_le_mul_left S.grids (Nat.pos_of_mul_pos_left active)
  have hm : S.matchings ≤ S.omissions.size := by
    rw [hCount]
    simpa [SelectionInstructions.triples] using Nat.mul_le_mul_right S.matchings (Nat.pos_of_mul_pos_right active)
  cases S
  simpa [selectorFromRaw, SelectionInstructions.raw] using
    And.intro (Nat.min_eq_right hCap) (And.intro (Nat.min_eq_right hg) (Nat.min_eq_right hm))

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing} {κ ell n input : α → ℕ}
  {S : α → SelectionInstructions} {old next : (a : α) → EncodedGroup F (κ a)}
  {P : Primitives} {Pairing : Theorem.PairingImplementation F}

theorem computable_selectorFromRaw_fields {M : α → ℕ} {R : α → RawSelector}
    (hM : ComputableInPolyTime M enc encUnary) (hR : ComputableInPolyTime R enc rawSelectorEncoding) :
    PublicSelectorFields enc (fun a => selectorFromRaw (M a) (R a)) := by
  have head := hR.fst'
  have n := (length_list encNat).comp hR.snd'
  exact ⟨binary_min_unary' n (listGetD_binary 0 head (const 2)),
    binary_min_unary' n (listGetD_binary 0 head (const 3)),
    binary_min_unary' hM (listGetD_binary 0 head (const 1)), listGetD_binary 0 head (const 4)⟩

theorem computable_selectorFromRaw_header {R : α → RawSelector}
    (hR : ComputableInPolyTime R enc rawSelectorEncoding) (i : ℕ) :
    ComputableInPolyTime (fun a => (R a).1.getD i 0) enc encNat :=
  listGetD_binary 0 hR.fst' (const i)

/-- Interpret a parsed description field at the fixed width of the pairing. -/
def groupFromRaw (F : def_pairing) (κ : ℕ) (word : List Bool) : EncodedGroup F κ :=
  ⟨BitString.ofList (F.descriptionLength κ) word⟩

theorem groupFromRaw_eq {i : ℕ} (G : EncodedGroup F i) :
    groupFromRaw F i (List.ofFn G.description) = G := by
  cases G
  unfold groupFromRaw
  rw [BitString.ofList_ofFn]

theorem computable_groupFromRaw
    (valid : Pairing.Valid)
    (hκ : ComputableInPolyTime κ enc encUnary)
    {raw : α → List Bool} (hRaw : ComputableInPolyTime raw enc encBits) :
    ComputableInPolyTime (fun a => List.ofFn (groupFromRaw F (κ a) (raw a)).description) enc encBits := by
  have width := (computable_pairingWidths valid).1.comp hκ
  have pad := (bitsReplicate false).comp width
  exact (bitsTakeWithInput (ComputableInPolyTime.bitsAppend hRaw pad) width).of_enc_eq fun a =>
    congrArg encBits (BitString.ofFn_ofList_eq_take _ _)

/-- Register addresses use binary naturals. Pair addresses are row-major across grids and matchings. -/
structure WireAddresses (α : Type) where
  tape : α × ℕ → ℕ
  row : Fin 2 → α × ℕ → ℕ
  baseTwo : α × ℕ × ℕ → ℕ
  baseOne : Fin 2 → α × ℕ × ℕ → ℕ

namespace WireAddresses

variable (R : WireAddresses α)

structure Uniform (R : WireAddresses α) (enc : α ↪ List Bool) : Prop where
  tape : ComputableInPolyTime R.tape (encProd enc encNat) encNat
  row : ∀ i, ComputableInPolyTime (R.row i) (encProd enc encNat) encNat
  baseTwo : ComputableInPolyTime R.baseTwo (encProd enc (encProd encNat encNat)) encNat
  baseOne : ∀ i, ComputableInPolyTime (R.baseOne i) (encProd enc (encProd encNat encNat)) encNat

/-- Interpret a raw address in a nonempty register file. The modulo is the identity for
a valid address and makes the construction total for every input of the raw printer. -/
def bindAddress (n : ℕ) (positive : 0 < n) (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ positive⟩

theorem bindAddress_val_eq {n i : ℕ} (h : i < n) (positive : 0 < n) :
    (bindAddress n positive i).val = i :=
  Nat.mod_eq_of_lt h

def tapeAt (positive : ∀ a, 0 < n a) (a : α) (i : ℕ) : Fin (n a) :=
  bindAddress (n a) (positive a) (R.tape (a, i))

def bind (positive : ∀ a, 0 < n a) (a : α) : ShareInputs F (κ a) (S a) (n a) where
  tape := R.tapeAt positive a
  row := fun i b => bindAddress (n a) (positive a) (R.row i (a, b.val))
  baseTwo := fun p b => bindAddress (n a) (positive a)
    (R.baseTwo (a, (finProdFinEquiv p : Fin ((S a).grids * (S a).matchings)).val, b.val))
  baseOne := fun p j b => bindAddress (n a) (positive a)
    (R.baseOne j (a, (finProdFinEquiv p : Fin ((S a).grids * (S a).matchings)).val, b.val))

theorem computable_tapeAt (uniform : R.Uniform enc) (hn : ComputableInPolyTime n enc encNat)
    (positive : ∀ a, 0 < n a) :
    ComputableInPolyTime (fun q : α × ℕ => (R.tapeAt positive q.1 q.2).val)
      (encProd enc encNat) encNat :=
  binary_mod' uniform.tape (hn.comp (fst enc encNat))

private theorem computable_ofFn_binary {w : α → ℕ} {f : α × ℕ → ℕ}
    (hw : ComputableInPolyTime w enc encUnary)
    (hf : ComputableInPolyTime f (encProd enc encNat) encNat) :
    ComputableInPolyTime (fun a => List.ofFn fun b : Fin (w a) => f (a, b.val)) enc (encList encNat) := by
  apply Circuit.computableInPolyTime_ofFn_unary hw
  let base := id' (encIn := Circuit.encWithFinUnary enc w)
  exact hf.comp ((Circuit.computableInPolyTime_withFinUnary_fst base).prod
    (Circuit.computableInPolyTime_withFinUnary_val_binary base))

theorem computable_row (uniform : R.Uniform enc) (hn : ComputableInPolyTime n enc encNat)
    (hW : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary)
    (positive : ∀ a, 0 < n a) (i : Fin 2) :
    ComputableInPolyTime (fun a => List.ofFn fun b =>
      ((R.bind (F := F) (κ := κ) (S := S) positive a).row i b).val) enc (encList encNat) :=
  computable_ofFn_binary hW (binary_mod' (uniform.row i) (hn.comp (fst enc encNat)))

private theorem computable_base {f : α × ℕ × ℕ → ℕ} {width : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (hWidth : ComputableInPolyTime width enc encUnary)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (hf : ComputableInPolyTime f (encProd enc (encProd encNat encNat)) encNat) :
    ComputableInPolyTime (fun q : ShareContext S => List.ofFn fun b : Fin (width q.1) =>
      f (q.1, q.2.val / (S q.1).digitBase, b.val) % n q.1)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) (encList encNat) := by
  let share := Circuit.encWithFinUnary enc (fun a => shareCount (S a))
  let fstQ := fst share encNat
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := share))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := share))
  have pair := binary_div' idx (hBase.comp arg)
  exact computable_ofFn_binary (hWidth.comp arg)
    (binary_mod' (hf.comp ((arg.comp fstQ).prod ((pair.comp fstQ).prod (snd share encNat))))
      (hn.comp (arg.comp fstQ)))

theorem computable_baseTwo (uniform : R.Uniform enc) (hn : ComputableInPolyTime n enc encNat)
    (hW : ComputableInPolyTime (fun a => F.elementLength .two (κ a)) enc encUnary)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (positive : ∀ a, 0 < n a) :
    ComputableInPolyTime (fun q : ShareContext S => List.ofFn fun b =>
      ((R.bind (F := F) (κ := κ) (S := S) positive q.1).baseTwo (shareIndex (S q.1) q.2).1 b).val)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) (encList encNat) := by
  exact (computable_base hn hW hBase uniform.baseTwo).of_enc_eq fun q => congrArg (encList encNat)
    (congrArg List.ofFn (funext fun b => by simp only [bind, bindAddress, shareIndex_pair_ordinal]))

theorem computable_baseOne (uniform : R.Uniform enc) (hn : ComputableInPolyTime n enc encNat)
    (hW : ComputableInPolyTime (fun a => F.elementLength .one (κ a)) enc encUnary)
    (hBase : ComputableInPolyTime (fun a => (S a).digitBase) enc encNat)
    (positive : ∀ a, 0 < n a) (i : Fin 2) :
    ComputableInPolyTime (fun q : ShareContext S => List.ofFn fun b =>
      ((R.bind (F := F) (κ := κ) (S := S) positive q.1).baseOne (shareIndex (S q.1) q.2).1 i b).val)
      (Circuit.encWithFinUnary enc fun a => shareCount (S a)) (encList encNat) := by
  exact (computable_base hn hW hBase (uniform.baseOne i)).of_enc_eq fun q => congrArg (encList encNat)
    (congrArg List.ofFn (funext fun b => by simp only [bind, bindAddress, shareIndex_pair_ordinal]))

end WireAddresses

theorem computable_selectorNetwork_of_addresses (R : WireAddresses α) (uniform : R.Uniform enc)
    (positive : ∀ a, 0 < n a) {N : (a : α) → Network (input a) (n a)}
    (hN : ComputableInPolyTime (fun a => (N a).rawSteps) enc (encList rawStepEncoding))
    (hP : P.Printers) (valid : Pairing.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hEll : ComputableInPolyTime ell enc encUnary) (fields : PublicSelectorFields enc S)
    (hn : ComputableInPolyTime n enc encNat)
    (hOld : ComputableInPolyTime (fun a => List.ofFn (old a).description) enc encBits)
    (hNext : ComputableInPolyTime (fun a => List.ofFn (next a).description) enc encBits) :
    ComputableInPolyTime (fun a => (selectorNetwork (S a) (P.weights (old a) (next a) (ell a))
      (P.shares (old a) (S a)) (P.entries (next a) (S a)) (old a) (next a) (R.bind positive a) (N a)).rawSteps)
      enc (encList rawStepEncoding) := by
  obtain ⟨_, hW, hE⟩ := computable_pairingWidths valid
  have hb := unary_to_binary.comp fields.digitBase
  exact computable_selectorNetwork hN hP valid hκ hEll fields hn hOld hNext
    (R.computable_tapeAt uniform hn positive) (R.computable_row uniform hn (hW.comp hκ) positive)
    (R.computable_baseTwo uniform hn ((hE .two).comp hκ) hb positive)
    (R.computable_baseOne uniform hn ((hE .one).comp hκ) hb positive)

/-- The raw weight jobs can be appended to any network with the given register count. -/
def rawWeightJobs {F : def_pairing} {κ ell n : ℕ} (S : SelectionInstructions) (A : WeightCircuits (F.scalarLength κ) ell)
    (tape : ℕ → Fin n) : List RawStep :=
  (weightsNetwork (F := F) (κ := κ) S A (.start : Network n n) tape).rawSteps

theorem weightsNetwork_rawSteps_append {F : def_pairing} {κ ell n input : ℕ}
    (S : SelectionInstructions) (A : WeightCircuits (F.scalarLength κ) ell)
    (N : Network input n) (tape : ℕ → Fin n) :
    (weightsNetwork (F := F) (κ := κ) S A N tape).rawSteps =
      N.rawSteps ++ rawWeightJobs S A tape := by
  simp only [rawWeightJobs, weightsNetwork_rawSteps, Network.rawSteps, List.nil_append, List.append_assoc]

theorem computable_rawWeightJobs {tape : (a : α) → ℕ → Fin (n a)}
    (hP : P.Printers) (valid : Pairing.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hEll : ComputableInPolyTime ell enc encUnary) (fields : PublicSelectorFields enc S)
    (hOld : ComputableInPolyTime (fun a => List.ofFn (old a).description) enc encBits)
    (hNext : ComputableInPolyTime (fun a => List.ofFn (next a).description) enc encBits)
    (hTape : ComputableInPolyTime (fun q : α × ℕ => (tape q.1 q.2).val)
      (encProd enc encNat) encNat) :
    ComputableInPolyTime (fun a => rawWeightJobs (S a) (P.weights (old a) (next a) (ell a)) (tape a))
      enc (encList rawStepEncoding) :=
  computable_weightsNetwork (N := fun a => (.start : Network (n a) (n a))) (const [])
    hP valid hκ hEll fields hOld hNext hTape

/-- The raw selector jobs use the supplied register count for their source addresses. -/
def rawSelectorJobs {F : def_pairing} {κ n : ℕ} (ell : ℕ) (S : SelectionInstructions) (P : Primitives)
    (old next : EncodedGroup F κ) (W : ShareInputs F κ S n) : List RawStep :=
  (selectorNetwork S (P.weights old next ell) (P.shares old S) (P.entries next S) old next W
    (.start : Network n n)).rawSteps

theorem selectorNetwork_rawSteps_append {F : def_pairing} {κ ell n input : ℕ}
    (S : SelectionInstructions) (P : Primitives) (old next : EncodedGroup F κ)
    (N : Network input n) (W : ShareInputs F κ S n) :
    (selectorNetwork S (P.weights old next ell) (P.shares old S) (P.entries next S) old next W N).rawSteps =
      N.rawSteps ++ rawSelectorJobs ell S P old next W := by
  simp only [rawSelectorJobs, selectorNetwork_rawSteps, sharesNetwork_rawSteps, weightsNetwork_rawSteps,
    Network.rawSteps, List.nil_append, List.append_assoc]

theorem computable_rawSelectorJobs (R : WireAddresses α) (uniform : R.Uniform enc)
    (positive : ∀ a, 0 < n a) (hP : P.Printers) (valid : Pairing.Valid)
    (hκ : ComputableInPolyTime κ enc encUnary) (hEll : ComputableInPolyTime ell enc encUnary)
    (fields : PublicSelectorFields enc S) (hn : ComputableInPolyTime n enc encNat)
    (hOld : ComputableInPolyTime (fun a => List.ofFn (old a).description) enc encBits)
    (hNext : ComputableInPolyTime (fun a => List.ofFn (next a).description) enc encBits) :
    ComputableInPolyTime (fun a => rawSelectorJobs (ell a) (S a) P (old a) (next a) (R.bind positive a))
      enc (encList rawStepEncoding) :=
  computable_selectorNetwork_of_addresses R uniform positive
    (N := fun a => (.start : Network (n a) (n a))) (const []) hP valid hκ hEll fields hn hOld hNext

theorem leftEntryWire_val {F : def_pairing} {κ n : ℕ} (S : SelectionInstructions)
    (i : Fin (leftSlotCount S F κ)) (b : Fin (F.scalarLength κ)) :
    (leftEntryWire (n := n) S i b).val = SharesWidth S F κ n + i.val * F.scalarLength κ + b.val := rfl

theorem rightEntryWire_val {F : def_pairing} {κ n : ℕ} (S : SelectionInstructions)
    (i : Fin (rightSlotCount S F κ)) (b : Fin (F.scalarLength κ)) :
    (rightEntryWire (n := n) S i b).val = LeftRegisters S F κ n + i.val * F.scalarLength κ + b.val := rfl

end Obfuscation.FE1.SelectorNetwork

end
