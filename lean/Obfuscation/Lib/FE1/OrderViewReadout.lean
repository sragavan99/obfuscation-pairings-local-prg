module

public import Obfuscation.Defs.FE1.OrderTerminal
public import Obfuscation.Lib.TrackC.QuadCircuitCalculus
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
Checks the terminal native-view readout, including both copies of the public key,
the omitted ciphertext entries, zero padding and the switch on the abort bit.
Outside Lean: Mathlib's `List.map_ofFn`, `List.map_flatMap`, `List.getD_map`,
and cslib-frontier's `BitString.block` and `BitString.ofList`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.BitString Cslib.Encoding ExpGarbling

private abbrev ReadoutBit (n : ℕ) := Bool ⊕ Fin n

private def readBit {n : ℕ} (input : def_bits n) : ReadoutBit n → Bool :=
  Sum.elim id input

/-- The ciphertext's transmitted positions, in the order specified by its partial codec. -/
private def orderSentPositions (F : def_pairing) (κ u v : ℕ) (omitted : Finset (Fin v)) :
    List (Fin (quadCiphertextLength F κ u v)) :=
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let c₀ (i : Fin 3) (j : Fin one) :=
    Fin.castAdd (u * one + ((2 * v + 2 * u) * one + v * two)) (finProdFinEquiv (i, j))
  let tail := Fin.natAdd (3 * one)
  let y₁ (i : Fin u) (j : Fin one) :=
    tail (Fin.castAdd ((2 * v + 2 * u) * one + v * two) (finProdFinEquiv (i, j)))
  let tail₂ := tail ∘ Fin.natAdd (u * one)
  let y₀ (i : QuadStackIndex u v) (j : Fin one) :=
    tail₂ (Fin.castAdd (v * two) (finProdFinEquiv (quadStackIndexEquiv u v i, j)))
  let y₂ (i : Fin v) (j : Fin two) :=
    tail₂ (Fin.natAdd ((2 * v + 2 * u) * one) (finProdFinEquiv (i, j)))
  let easy := PartialQuadWords.easyOrder omitted
  (List.finRange 3).flatMap (List.ofFn ∘ c₀) ++
    (List.finRange u).flatMap (List.ofFn ∘ y₁) ++
    (List.finRange 2).flatMap (fun i => easy.flatMap fun j => List.ofFn (y₀ (.inl (i, j.val)))) ++
    (List.finRange u).flatMap (fun i => (List.finRange 2).flatMap (fun h => List.ofFn (y₀ (.inr (i, h))))) ++
    easy.flatMap (fun j => List.ofFn (y₂ j.val))

private theorem map_orderSentPositions {F : def_pairing} {κ u v : ℕ} (omitted : Finset (Fin v))
    (word : def_bits (quadCiphertextLength F κ u v)) :
    (orderSentPositions F κ u v omitted).map word =
      (PartialQuadWords.erase (quadSplitCiphertext word) omitted).word := by
  simp only [orderSentPositions, List.map_append, List.map_flatMap, List.map_ofFn, Function.comp_def]
  rfl

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o n w : ℕ} (S : SetupPlan C I o)

abbrev LevelViewAddress (t : Fin C.levels) := Fin (quadViewLength C.pairing (C.groupIndex I)
  (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t))

private def orderViewSchedule
    (matrix : Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) → Fin n)
    (level : ∀ t, S.LevelViewAddress t → Fin n) : List (ReadoutBit n) :=
  let F := C.pairing
  let κ := C.groupIndex I
  let pk := fun t => quadPublicKeyLength F κ (S.plan.firstWidth t) (S.plan.secondWidth t)
  let keys := fun t => groupMatrixLength F κ .two (S.plan.columns t) 3
  let ct := fun t => quadCiphertextLength F κ (S.plan.firstWidth t) (S.plan.secondWidth t)
  let publicKey :=
    (I.word ++ (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings) ++ S.plan.instructions.word).map Sum.inl ++
    (List.finRange C.levels).flatMap fun t =>
      List.ofFn fun j : Fin (pk t) => Sum.inr (level t (Fin.castAdd (keys t + ct t) j))
  let encodedKeys := (List.finRange C.levels).flatMap fun t =>
    List.ofFn fun j : Fin (keys t) =>
      Sum.inr (level t (Fin.natAdd (pk t) (Fin.castAdd (ct t) j)))
  let sent := (List.finRange C.levels).flatMap fun t =>
    let omitted := S.plan.instructions.omitted (F := F) (κ := κ) t
    (orderSentPositions F κ (S.plan.firstWidth t) (S.plan.secondWidth t) omitted).map fun j =>
      Sum.inr (level t (Fin.natAdd (pk t) (Fin.natAdd (keys t) j)))
  publicKey ++ (publicKey ++ (delimit (keyLayoutWord o S.layout)).map Sum.inl ++ encodedKeys) ++
    (List.ofFn (Sum.inr ∘ matrix) ++ sent)

set_option maxRecDepth 2048 in
private theorem orderViewSchedule_read
    (matrix : Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) → Fin n)
    (level : ∀ t, S.LevelViewAddress t → Fin n) (input : def_bits n) :
    (S.orderViewSchedule matrix level).map (readBit input) =
      S.orderViewWord (input ∘ matrix) (fun t => input ∘ level t) := by
  simp only [orderViewSchedule, List.map_append, List.map_flatMap, List.map_ofFn, List.map_map,
    Function.comp_def, readBit, Sum.elim_inl, Sum.elim_inr, id_eq]
  unfold orderViewWord viewWord PublicKey.word FunctionalKey.word FunctionalKey.layoutFrame ciphertextWord
  simp only [PublicPlan.splitCompleteLevel, quadSplitView, Function.comp_def]
  simp only [← map_orderSentPositions]
  simp only [List.map_id', List.append_assoc, PublicKey.word]
  rfl

/-- Read the native view through wires and two shared constant gates. The group descriptions
are already part of the encoded public keys, so their bits remain live in this readout. -/
theorem orderViewReadout_computes {α : Type} {src : α → def_bits n}
    (matrix : Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) → Fin n)
    (level : ∀ t, S.LevelViewAddress t → Fin n) :
    QuadComputes src (fun x => ofList w (S.orderViewWord (src x ∘ matrix) (fun t => src x ∘ level t))) 2 := by
  let constants := fun i : Fin 2 => decide (i = 1)
  let j₀ : Fin 2 := 0
  let route : ReadoutBit n → Fin (n + 2) :=
    Sum.elim (fun b => Fin.natAdd n (if b then 1 else j₀)) (Fin.castAdd 2)
  let table := S.orderViewSchedule matrix level
  have hSelect (input : def_bits n) (b : ReadoutBit n) :
      bitsAppend input constants (route b) = readBit input b := by
    rcases b with b | j
    · change Fin.append input constants (Fin.natAdd n (if b then 1 else j₀)) = b
      rw [Fin.append_right]
      cases b <;> rfl
    · exact Fin.append_left input constants j
  let wire (i : Fin w) := route (table.getD i.val (.inl false))
  have h := ((QuadComputes.project (src := src) id).append (QuadComputes.const constants)).select wire
  apply h.eq_output
  intro x
  funext i
  change bitsAppend (src x) constants (route (table.getD i.val (.inl false))) = _
  rw [hSelect]
  unfold ofList
  rw [← S.orderViewSchedule_read matrix level (src x)]
  exact (List.getD_map (l := table) (d := .inl false) (readBit (src x))).symm

/-- The abort switch uses a single multiplexer on each bit of the packed native view. -/
theorem packOrderViewReadout_computes {α : Type} {src : α → def_bits n} {ok : α → Bool} {cost : ℕ}
    (matrix : Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) → Fin n)
    (level : ∀ t, S.LevelViewAddress t → Fin n)
    (hOk : QuadComputes src (fun x (_ : Fin 1) => ok x) cost) :
    QuadComputes src (fun x => S.packOrderView (n := w) (src x ∘ matrix)
      (if ok x then some (fun t => src x ∘ level t) else none)) (cost + 2 + 4 * w) := by
  have h := hOk.mux (S.orderViewReadout_computes (w := w) matrix level) QuadComputes.zero
  have he := h.eq_output (f' := fun x => S.packOrderView (n := w) (src x ∘ matrix)
    (if ok x then some (fun t => src x ∘ level t) else none)) fun x => by cases ok x <;> rfl
  simpa only [Nat.add_zero] using he

end SetupPlan

end Obfuscation.FE1

end
