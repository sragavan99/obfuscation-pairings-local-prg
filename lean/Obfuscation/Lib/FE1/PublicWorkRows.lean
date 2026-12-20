module

public import Obfuscation.Lib.FE1.PublicWorkLevelGroup
import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time circuit composition, binary
arithmetic and list mapping; Mathlib's `ZMod.val_natCast` and
`finProdFinEquiv_apply_val`.
Checks the six quadratic row draws per level, register readout, the
corresponding raw jobs and their polynomial gate charge.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM ComputableInPolyTime

variable {F : def_pairing} {κ : ℕ}

/-- One scalar reduction reads one interval of the quadratic encryption tape. -/
def rowJob (R : ScalarFamily) (G : EncodedGroup F κ) (ell start : ℕ)
    {n : ℕ} (tape : ℕ → Fin n) (j : Fin 6) : Step n (F.scalarLength κ) :=
  ⟨ell, fun b => tape (start + j.val * ell + b.val), R (powerBParameters G ell)⟩

theorem eval_rowJob (R : ScalarFamily) (G : EncodedGroup F κ) (ell start : ℕ)
    {n : ℕ} (tape : ℕ → Fin n) (j : Fin 6) (r : def_bits n) (word : List Bool)
    (hTape : ∀ i, r (tape i) = word[i]?.getD false)
    (hR : ∀ x : def_bits ell, evalCircuit (R (powerBParameters G ell)) x =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin ell x).val % G.order)) :
    (rowJob R G ell start tape j).evaluate r =
      scalarWord (G.draw (tapeWord ell (start + j.val * ell) word)) := by
  have inputs : (r ∘ (rowJob R G ell start tape j).wires) =
      tapeWord ell (start + j.val * ell) word := by
    funext b
    change r (tape (start + j.val * ell + b.val)) = tapeWord ell (start + j.val * ell) word b
    simp only [hTape, tapeWord, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [Step.evaluate, inputs]
  change evalCircuit (R (powerBParameters G ell)) _ = _
  refine (hR _).trans ?_
  let z := (BitString.equivFin ell (tapeWord ell (start + j.val * ell) word)).val
  change pairingNatWord (F.scalarLength κ) (z % G.order) =
    pairingNatWord (F.scalarLength κ) (z : ZMod G.order).val
  rw [ZMod.val_natCast]

def rowBatch (R : ScalarFamily) (G : EncodedGroup F κ) (ell start : ℕ)
    {input n : ℕ} (tape : ℕ → Fin n) (N : Network input n) :
    Network input (Network.batchWidth n (F.scalarLength κ) 6) :=
  N.batch 6 (rowJob R G ell start tape)

def rowOrdinal (a : Fin 3) (i : Fin 2) : Fin 6 := finProdFinEquiv (a, i)

theorem rowOrdinal_val (a : Fin 3) (i : Fin 2) : (rowOrdinal a i).val = 2 * a.val + i.val := by
  simp only [rowOrdinal, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]

def rowWire {F : def_pairing} {κ n : ℕ} (a : Fin 3) (i : Fin 2) (b : Fin (F.scalarLength κ)) :
    Fin (Network.batchWidth n (F.scalarLength κ) 6) :=
  Network.batchOutputWire (rowOrdinal a i) b

theorem registers_rowBatch (R : ScalarFamily) (G : EncodedGroup F κ) (ell start : ℕ)
    {input n : ℕ} (tape : ℕ → Fin n) (N : Network input n) (x : def_bits input) (word : List Bool)
    (hTape : ∀ i, N.registers x (tape i) = word[i]?.getD false)
    (hR : ∀ x : def_bits ell, evalCircuit (R (powerBParameters G ell)) x =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin ell x).val % G.order))
    (a : Fin 3) (i : Fin 2) (b : Fin (F.scalarLength κ)) :
    (rowBatch R G ell start tape N).registers x (rowWire a i b) =
      let rows := quadDrawRows G ell start word
      scalarWord (Fin.cases rows.r₀ (Fin.cases rows.r₁ (fun _ => rows.r₂)) a i) b := by
  rw [rowBatch, rowWire, Network.registers_batchOutput]
  change (rowJob R G ell start tape (rowOrdinal a i)).evaluate (N.registers x) b = _
  rw [eval_rowJob R G ell start tape (rowOrdinal a i) _ word hTape hR]
  rw [rowOrdinal_val]
  fin_cases a <;> rfl

theorem gateCost_rowBatch (R : ScalarFamily) (G : EncodedGroup F κ) (ell start : ℕ)
    {input n : ℕ} (tape : ℕ → Fin n) (N : Network input n) :
    (rowBatch R G ell start tape N).gateCost = N.gateCost + 6 * circuitGateCost (R (powerBParameters G ell)) := by
  rw [rowBatch, Network.gateCost_batch]
  simp only [rowJob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

variable {C : Configuration} {I : Instance}

abbrev RowPrinterInput := PrinterInput × ℕ
abbrev rowPrinterEncoding : RowPrinterInput ↪ List Bool := encProd printerEncoding encNat

def rawRowJob (message draw start : ℕ) (code : RawCode) (entry : ℕ) : RawStep :=
  ((List.range draw).map fun bit => message + (start + entry * draw + bit), code)

private theorem computable_rawRowJob :
    ComputableInPolyTime (fun p : ((ℕ × ℕ × ℕ) × RawCode) × ℕ =>
      rawRowJob p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encUnary encNat)) Boolean.encCode) encUnary)
      rawStepEncoding := by
  let e := encProd (encProd encUnary (encProd encUnary encNat)) Boolean.encCode
  let params := fst e encUnary
  let shape := params.fst'
  let idx := snd e encUnary
  let draw := shape.snd'.fst'
  let start := shape.snd'.snd'
  let msg := shape.fst'
  let offset := binary_add' (unary_to_binary.comp msg)
    (binary_add' start (unary_to_binary.comp (unary_mul' idx draw)))
  have wires := mapWith (binary_add' (fst encNat encUnary) (unary_to_binary.comp (snd encNat encUnary)))
    offset (range.comp draw)
  exact (wires.prod params.snd').of_enc_eq (fun p => by
    simp only [rawRowJob, Function.comp_apply]
    apply congrArg (fun w => rawStepEncoding (w, p.1.2))
    exact List.map_congr_left (fun _ _ => by omega))

/-- Print six contiguous tape references and the specialized reduction code for this level. -/
def rowRawSteps (R : ScalarFamily) (C : Configuration) (p : RowPrinterInput) : List RawStep :=
  let I := instanceOfShape p.1.1
  let ell := C.scalarTapeWidth I
  let G := groupFromLevelWord C p.1
  (List.range 6).map (rawRowJob I.messageWidth ell p.2 (R (powerBParameters G ell)).code)

theorem computable_rowRawSteps (R : ScalarFamily) (C : Configuration) (valid : C.Valid)
    (hR : ComputableInPolyTime (fun a => (R a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (rowRawSteps R C) rowPrinterEncoding (encList rawStepEncoding) := by
  let key := fst printerEncoding encNat
  let shape := key.fst'
  let message := shape.snd'.fst'
  let draw := (computable_drawBits C).comp shape
  let start := snd printerEncoding encNat
  let code := (computable_levelReduction C valid R hR).comp key
  let params := (message.prod (draw.prod start)).prod code
  let count := const (List.range 6) (encIn := rowPrinterEncoding) (encOut := encList encUnary)
  have jobs := mapWith (encIn := rowPrinterEncoding) (encB := rawStepEncoding) computable_rawRowJob params count
  apply jobs.of_enc_eq
  intro p
  simp only [rowRawSteps, Function.comp_apply]
  rfl

private theorem rawSteps_rowBatch_generic (R : ScalarFamily) (G : EncodedGroup F κ)
    (message ell start : ℕ) {input n : ℕ} (tape : ℕ → Fin n) (N : Network input n)
    (hTape : ∀ i, i < 6 * ell → (tape (start + i)).val = message + (start + i)) :
    (rowBatch R G ell start tape N).rawSteps = N.rawSteps ++
      (List.range 6).map (rawRowJob message ell start (R (powerBParameters G ell)).code) := by
  rw [rowBatch, Network.rawSteps_batch]
  apply congrArg (N.rawSteps ++ ·)
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Step.raw, rawRowJob]
  apply Prod.ext
  · apply List.ext_getElem (by simp [rowJob])
    intro b hb _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, rowJob]
    have hi' : i < 6 := by simpa only [List.length_ofFn] using hi
    have hb' : b < ell := by simpa only [List.length_ofFn, rowJob] using hb
    have hh : i * ell + b < 6 * ell := by
      have cap := Nat.mul_le_mul_right ell (Nat.succ_le_of_lt hi')
      rw [Nat.succ_mul] at cap
      omega
    exact (congrArg (fun x => (tape x).val) (Nat.add_assoc start _ _)).trans
      ((hTape _ hh).trans (congrArg (message + ·) (Nat.add_assoc start _ _).symm))
  · rfl

theorem rawSteps_rowBatch (R : ScalarFamily) (pk : PublicKey C I) (t : Fin C.levels)
    {input n : ℕ} (tape : ℕ → Fin n) (N : Network input n)
    (hTape : ∀ i, i < 6 * C.scalarTapeWidth I →
      (tape ((pk.instructions.levels t).rowStart + i)).val = I.messageWidth + ((pk.instructions.levels t).rowStart + i)) :
    (rowBatch R (pk.quad t).group (C.scalarTapeWidth I) (pk.instructions.levels t).rowStart tape N).rawSteps =
      N.rawSteps ++ rowRawSteps R C (((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)),
        (pk.instructions.levels t).rowStart) := by
  rw [rawSteps_rowBatch_generic R _ I.messageWidth _ _ tape N hTape, rowRawSteps, groupFromLevelWord_eq]
  cases I
  rfl

end Obfuscation.FE1.PublicWorkNetwork

end
