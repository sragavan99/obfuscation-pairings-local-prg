module

public import Obfuscation.Lib.FE1.PublicWorkSeeds
public import Obfuscation.Lib.FE1.PublicWorkMachine
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two

/-!
Outside Lean: cslib-frontier's `CircuitValue.exists_uniformCircuitFamily_exact`,
`ProbComp.completeShares`, `BitString.bitEquiv_symm_foldl_xor`, and the
native bit fold and list map laws. Uses Mathlib's `Fin.sum_univ_succ`
and `CharTwo.neg_eq`.
Checks the free input shares and the completed share, with its uniform circuit,
physical references, exact ciphertext input bits and gate cost.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler ExpGarbling Sharing Turing.MultiTapeTM ComputableInPolyTime

/-- One parity circuit for each number of input shares. -/
structure InputParity where
  circuit (h : ℕ) : def_circuit (h + 1) 1
  gatePolynomial : Polynomial ℕ
  uniform : ComputableInPolyTime (fun h => (circuit h).code) encUnary Boolean.encCode
  size (h : ℕ) : (circuit h).size ≤ gatePolynomial.eval h
  eval (h : ℕ) (x : def_bits (h + 1)) :
    evalCircuit (circuit h) x 0 = (List.ofFn x).foldl Bool.xor false

theorem exists_inputParity : Nonempty InputParity := by
  let close (p : ℕ × List Bool) := [p.2.foldl Bool.xor false]
  have hClose : ComputableInPolyTime close (encProd encUnary encBits) encBits :=
    (of_finite (fun b : Bool => [b])).comp (bitsFoldlWithInput Bool.xor (snd encUnary encBits) (const false))
  obtain ⟨D, P, hD, hSize, hCorrect⟩ :=
    Complexity.CircuitValue.exists_uniformCircuitFamily_exact (unary_add' id' (const 1)) (const 1)
      hClose (fun _ _ _ => rfl)
  refine ⟨⟨D, P, hD, fun h => ?_, fun h x => ?_⟩⟩
  · simpa only [encUnary_apply, List.length_replicate] using hSize h
  · have w := (Complexity.evalCircuitOutputs_code (D h) x).symm.trans
      (hCorrect h (List.ofFn x) List.length_ofFn)
    exact List.cons.inj (by simpa [close, List.ofFn_succ] using w :
      [evalCircuit (D h) x 0] = [(List.ofFn x).foldl Bool.xor false]) |>.1

theorem InputParity.gateCost_le (Q : InputParity) (h : ℕ) :
    circuitGateCost (Q.circuit h) ≤ 3 * Q.gatePolynomial.eval h :=
  by
    have bound := circuitSize_le_of_gateCount (Q.circuit h) (Q.size h)
    rw [circuitSize_eq_ports_add_gateCost] at bound
    omega

variable {C : Configuration} {I : Instance}

def freeShareOffset (C : Configuration) (I : Instance)
    (u : Fin (C.sharingIndex I)) (i : Fin (C.extendedWidth I)) : ℕ :=
  C.padBits I + u.val * C.extendedWidth I + i.val

theorem freeShareOffset_lt (u : Fin (C.sharingIndex I)) (i : Fin (C.extendedWidth I)) :
    freeShareOffset C I u i < C.encryptionPrefixWidth I := by
  have h := Nat.mul_le_mul_right (C.extendedWidth I) (Nat.succ_le_of_lt u.isLt)
  rw [Nat.succ_mul] at h
  unfold freeShareOffset Configuration.encryptionPrefixWidth Configuration.inputSplitWidth
  omega

/-- The unshared global message is the message followed by the raw matrix tape. -/
def globalInputWire {tapeWidth : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (i : Fin (C.extendedWidth I)) : Fin (I.messageWidth + tapeWidth) := by
  have h : C.padBits I ≤ C.encryptionPrefixWidth I := by
    unfold Configuration.encryptionPrefixWidth
    omega
  exact i.castLE (Nat.add_le_add_left (h.trans fit) I.messageWidth)

theorem globalInputWire_value {tapeWidth : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth) (i : Fin (C.extendedWidth I)) :
    bitsAppend x r (globalInputWire fit i) =
      globalMessage x (tapeWord (C.padBits I) 0 (List.ofFn r)) i := by
  refine Fin.addCases (m := I.messageWidth) (n := C.padBits I) (fun j => ?_) (fun j => ?_) i
  · have hi : globalInputWire fit (Fin.castAdd (C.padBits I) j) = Fin.castAdd tapeWidth j := Fin.ext rfl
    simp only [hi, bitsAppend, globalMessage, Fin.append_left]
  · have padFit : 0 + C.padBits I ≤ tapeWidth := by
      simp only [Nat.zero_add]
      unfold Configuration.encryptionPrefixWidth at fit
      omega
    let k : Fin tapeWidth := ⟨j.val, j.isLt.trans_le (by simpa only [Nat.zero_add] using padFit)⟩
    have hi : globalInputWire (C := C) (I := I) fit (Fin.natAdd I.messageWidth j) =
        Fin.natAdd I.messageWidth k := Fin.ext rfl
    simp only [globalMessage, hi, bitsAppend, Fin.append_right, tapeWord_ofFn_apply r padFit]
    exact congrArg r (Fin.ext (Nat.zero_add _).symm)

def shareJob (Q : InputParity) {tapeWidth n : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (inputWire : Fin (I.messageWidth + tapeWidth) → Fin n)
    (i : Fin (C.extendedWidth I)) : Step n 1 where
  inputs := C.sharingIndex I + 1
  wires := fun j => inputWire (Fin.cases (globalInputWire fit i) (fun u =>
    tapeInput I.messageWidth ⟨freeShareOffset C I u i, (freeShareOffset_lt u i).trans_le fit⟩) j)
  circuit := Q.circuit (C.sharingIndex I)

private theorem bitValue_eq_equiv (b : Bool) : bitValue b = BitString.bitEquiv.symm b := by
  cases b <;> rfl

private theorem bitValue_eq_one (b : Bool) : bitValue b = 1 ↔ b = true := by
  cases b <;> simp [bitValue]

private theorem bitValue_parity {h : ℕ} (x : def_bits (h + 1)) :
    bitValue ((List.ofFn x).foldl Bool.xor false) =
      bitValue (x 0) - ∑ u : Fin h, bitValue (x u.succ) := by
  rw [bitValue_eq_equiv, BitString.bitEquiv_symm_foldl_xor, List.map_ofFn, List.sum_ofFn,
    Fin.sum_univ_succ, ← sub_neg_eq_add, CharTwo.neg_eq]
  simp only [bitValue_eq_equiv, Function.comp_apply]

private theorem sharingInputSplit_apply {w h : ℕ} (x : def_bits w) (coins : SharingInputShares w h)
    (s : Fin (h + 1)) (i : Fin w) :
    sharingInputSplit x coins s i =
      if hs : s.val < h then coins ⟨s.val, hs⟩ i else bitValue (x i) - ∑ u : Fin h, coins u i := by
  simp only [sharingInputSplit, ProbComp.completeShares, Nat.add_sub_cancel]
  split
  · rfl
  · simp only [Pi.sub_apply, Finset.sum_apply, Function.comp_apply]
    rfl

theorem encryptionState_inputShare (Q : InputParity) (pk : PublicKey C I) {tapeWidth : ℕ}
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixFits : C.encryptionPrefixWidth I ≤ tapeWidth)
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth) {E : EncryptionState C I}
    (hE : encryptionState pk x (List.ofFn r) = some E)
    (s : Fin (C.shares I)) (i : Fin (C.extendedWidth I)) :
    (E.inputShares s i = 1) ↔
      (if h : s.val < C.sharingIndex I then
        r ⟨freeShareOffset C I ⟨s.val, h⟩ i, (freeShareOffset_lt ⟨s.val, h⟩ i).trans_le prefixFits⟩
       else
         evalCircuit ((shareJob (C := C) (I := I) Q prefixFits id i).circuit)
           (bitsAppend x r ∘ (shareJob Q prefixFits id i).wires) 0) = true := by
  unfold encryptionState at hE
  simp only [dite_eq_left fit] at hE
  cases hE
  let free (u : Fin (C.sharingIndex I)) :=
    r ⟨freeShareOffset C I u i, (freeShareOffset_lt u i).trans_le prefixFits⟩
  have read (u : Fin (C.sharingIndex I)) :
      (List.ofFn r)[freeShareOffset C I u i]?.getD false = free u := by
    simp only [List.getElem?_ofFn, dite_eq_left ((freeShareOffset_lt u i).trans_le prefixFits), Option.getD_some,
      free]
  change sharingInputSplit (globalMessage x (tapeWord (C.padBits I) 0 (List.ofFn r)))
    (fun u j => bitValue ((List.ofFn r)[freeShareOffset C I u j]?.getD false)) s i = 1 ↔ _
  rw [sharingInputSplit_apply]
  simp only [read]
  split
  · exact bitValue_eq_one _
  · simp only [shareJob, Q.eval]
    rw [← bitValue_eq_one, bitValue_parity]
    apply iff_of_eq
    apply congrArg (fun z : ZMod 2 => z = 1)
    have main : (bitsAppend x r ∘ fun j => id (Fin.cases (globalInputWire prefixFits i)
        (fun u => tapeInput I.messageWidth ⟨freeShareOffset C I u i, (freeShareOffset_lt u i).trans_le prefixFits⟩) j))
        0 = globalMessage x (tapeWord (C.padBits I) 0 (List.ofFn r)) i :=
      globalInputWire_value prefixFits x r i
    rw [main]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    change bitValue (free u) = bitValue (bitsAppend x r (tapeInput I.messageWidth _))
    rw [tapeInput, bitsAppend, Fin.append_right]

theorem computable_sharingIndex (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.sharingIndex (instanceOfShape p)) shapeEncoding encUnary :=
  (unary_sub' (computable_shares C) (const 1)).of_enc_eq (fun p => by
    rw [Configuration.shares, Nat.add_sub_cancel])

/-- Print the completed share jobs. The other shares are direct tape references. -/
def shareRawSteps (Q : InputParity) (C : Configuration) (I : Instance) : List RawStep :=
  (List.range (C.extendedWidth I)).map fun i =>
    (i :: (List.range (C.sharingIndex I)).map
      (fun u => I.messageWidth + (C.padBits I + u * C.extendedWidth I + i)),
      (Q.circuit (C.sharingIndex I)).code)

private theorem computable_shareInputList (C : Configuration) :
    ComputableInPolyTime (fun p : Shape × ℕ =>
      let I := instanceOfShape p.1
      p.2 :: (List.range (C.sharingIndex I)).map
        (fun u => I.messageWidth + (C.padBits I + u * C.extendedWidth I + p.2)))
      (encProd shapeEncoding encUnary) (encList encNat) := by
  let enc := encProd shapeEncoding encUnary
  let hp := fst enc encUnary
  let hShape := hp.fst'
  let hMessage := hShape.snd'.fst'
  let hPad := (computable_padBits C).comp hShape
  let hWidth := (computable_extendedWidth C).comp hShape
  let hIndex := hp.snd'
  let hShare := snd enc encUnary
  have hAddr := unary_to_binary.comp (unary_add' hMessage (unary_add'
    (unary_add' hPad (unary_mul' hShare hWidth)) hIndex))
  have hList := mapWithInput (f := fun p u =>
    let I := instanceOfShape p.1
    I.messageWidth + (C.padBits I + u * C.extendedWidth I + p.2))
    (range.comp ((computable_sharingIndex C).comp (fst shapeEncoding encUnary))) hAddr
  exact (cons encNat).comp ((unary_to_binary.comp (snd shapeEncoding encUnary)).prod hList)

set_option maxRecDepth 2048 in
theorem computable_shareRawSteps (Q : InputParity) (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => shareRawSteps Q C (instanceOfShape p))
      shapeEncoding (encList rawStepEncoding) := by
  have code := Q.uniform.comp ((computable_sharingIndex C).comp (fst shapeEncoding encUnary))
  unfold shareRawSteps
  let job (p : Shape × ℕ) : RawStep :=
    let I := instanceOfShape p.1
    (p.2 :: (List.range (C.sharingIndex I)).map
      (fun j => I.messageWidth + (C.padBits I + j * C.extendedWidth I + p.2)),
      (Q.circuit (C.sharingIndex I)).code)
  have hJob : ComputableInPolyTime job (encProd shapeEncoding encUnary) rawStepEncoding :=
    ((computable_shareInputList C).prod code).of_enc_eq (fun _ => rfl)
  let width (p : Shape) := C.extendedWidth (instanceOfShape p)
  have hWidth : ComputableInPolyTime width shapeEncoding encUnary := computable_extendedWidth C
  have hCount := ComputableInPolyTime.comp (f := List.range) (g := width) range hWidth
  have hMap := mapWithInput (encA := encUnary) (encIn := shapeEncoding) (encB := rawStepEncoding)
    (f := fun p i => job (p, i)) (list := List.range ∘ width) hCount hJob
  apply hMap.of_enc_eq
  intro p
  simp only [Function.comp_apply, width, job]

def shareBatch (Q : InputParity) {tapeWidth input n : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) (N : Network input n) :
    Network input (Network.batchWidth n 1 (C.extendedWidth I)) :=
  N.batch _ (shareJob Q fit base)

def inputShareWire {tapeWidth n : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n)
    (s : Fin (C.shares I)) (i : Fin (C.extendedWidth I)) :
    Fin (Network.batchWidth n 1 (C.extendedWidth I)) :=
  if h : s.val < C.sharingIndex I then
    Network.batchInputWire (base (tapeInput I.messageWidth ⟨freeShareOffset C I ⟨s.val, h⟩ i,
      (freeShareOffset_lt ⟨s.val, h⟩ i).trans_le fit⟩))
  else Network.batchOutputWire i 0

theorem inputShareWire_val {tapeWidth n : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) (hBase : ∀ i, (base i).val = i.val)
    (s : Fin (C.shares I)) (i : Fin (C.extendedWidth I)) :
    (inputShareWire fit base s i).val = if s.val < C.sharingIndex I then
      I.messageWidth + (C.padBits I + s.val * C.extendedWidth I + i.val)
      else n + i.val := by
  unfold inputShareWire
  split <;> simp only [Network.val_batchInputWire, Network.val_batchOutputWire, hBase,
    tapeInput, freeShareOffset, Fin.val_natAdd, mul_one, Fin.val_zero, add_zero]

theorem registers_inputShareWire (Q : InputParity) (pk : PublicKey C I) {tapeWidth n : ℕ}
    (hCoins : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) (N : Network (I.messageWidth + tapeWidth) n)
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth) {E : EncryptionState C I}
    (hE : encryptionState pk x (List.ofFn r) = some E)
    (kept : N.registers (bitsAppend x r) ∘ base = bitsAppend x r)
    (s : Fin (C.shares I)) (i : Fin (C.extendedWidth I)) :
    (shareBatch Q fit base N).registers (bitsAppend x r) (inputShareWire fit base s i) =
      decide (E.inputShares s i = 1) := by
  have hh := encryptionState_inputShare Q pk hCoins fit x r hE s i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hh]
  unfold shareBatch inputShareWire
  split
  · rename_i h
    simp only [Network.registers_batchInput]
    rw [show N.registers (bitsAppend x r) (base _) = bitsAppend x r _ from congrFun kept _]
    rw [tapeInput, bitsAppend, Fin.append_right]
  · rename_i h
    simp only [Network.registers_batchOutput]
    have readEq : N.registers (bitsAppend x r) ∘ (shareJob Q fit base i).wires =
        bitsAppend x r ∘ (shareJob Q fit id i).wires :=
      congrArg (· ∘ (shareJob Q fit id i).wires) kept
    rw [readEq]
    rfl

theorem gateCost_shareBatch (Q : InputParity) {tapeWidth input n : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) (N : Network input n) :
    (shareBatch Q fit base N).gateCost =
      N.gateCost + C.extendedWidth I * circuitGateCost (Q.circuit (C.sharingIndex I)) := by
  rw [shareBatch, Network.gateCost_batch]
  simp only [shareJob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · simp

theorem rawSteps_shareBatch (Q : InputParity) {tapeWidth input n : ℕ} (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) (hBase : ∀ i, (base i).val = i.val)
    (N : Network input n) : (shareBatch Q fit base N).rawSteps = N.rawSteps ++ shareRawSteps Q C I := by
  rw [shareBatch, Network.rawSteps_batch]
  apply congrArg (N.rawSteps ++ ·)
  unfold shareRawSteps
  rw [range_eq_finRange (C.extendedWidth I), List.map_map, List.finRange, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply Prod.ext
  · change List.ofFn (fun j : Fin (C.sharingIndex I + 1) => ((shareJob Q fit base i).wires j).val) = _
    rw [List.ofFn_succ]
    simp only [shareJob, Function.comp_apply, Fin.cases_zero, Fin.cases_succ, hBase, globalInputWire,
      Fin.val_castLE, tapeInput, Fin.val_natAdd, freeShareOffset, List.cons.injEq, true_and]
    rw [range_eq_finRange (C.sharingIndex I), List.map_map, List.finRange, List.map_ofFn]
    rfl
  · rfl

end Obfuscation.FE1.PublicWorkNetwork

end
