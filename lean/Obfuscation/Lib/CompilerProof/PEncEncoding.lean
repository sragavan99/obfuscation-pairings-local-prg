module

public import Obfuscation.Lib.CompilerProof.ChainEncoding

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits

/-- At a given hybrid the hole is fixed. All remaining tape fields may contain input bits. -/
structure TapeKeyFields (w k wiringWidth i : ℕ) where
  punctured : BitSource w
  hole : def_bits i
  root : Fin k → BitSource w
  siblings : Fin i → Fin k → BitSource w
  wirings : Fin (i + 1) → Fin wiringWidth → BitSource w

def TapeKeyFields.tape {w k wiringWidth i : ℕ} (fields : TapeKeyFields w k wiringWidth i)
    (x : def_bits w) : TapeKey k wiringWidth i :=
  ⟨fields.punctured.read x, fields.hole, fun j => (fields.root j).read x,
    fun i j => (fields.siblings i j).read x, fun i j => (fields.wirings i j).read x⟩

/-- The encryption key fields used in the circuit before the supplied FE encryptor. -/
structure EncryptionKeyFields (w k wiringWidth i : ℕ) where
  tape : TapeKeyFields w k wiringWidth i
  seed : Fin k → BitSource w
  slot : BitSource w

def EncryptionKeyFields.key {d : CompilerDimensions} {w wiringWidth i : ℕ}
    (fields : EncryptionKeyFields w d.d wiringWidth i)
    (pk : def_bits d.R) (x : def_bits w) : EncryptionKey d wiringWidth i :=
  ⟨pk, fields.tape.tape x, fun j => (fields.seed j).read x, fields.slot.read x⟩

private theorem tapeStep_hasTemplate {w k i : ℕ} (G : Generator k)
    (fields : TapeKeyFields w k G.wiringWidth i) (j : Fin i) :
    HasCodeTemplate (fun x => (fields.tape x).stepCircuit G j) := by
  let inputBit : Formula Boolean.signature (i + (k + 1)) := .input ⟨j.val, by have := j.isLt; omega⟩
  let prefixFlag : Formula Boolean.signature (i + (k + 1)) := .input ⟨i + k, by omega⟩
  let differs := if fields.hole j then inputBit.not else inputBit
  let firstDifference := (prefixFlag.and differs).toCircuit
  let stillEqual := (prefixFlag.and differs.not).toCircuit
  let seed : def_circuit (i + (k + 1)) k := inputs i (by omega)
  let chooseChild : def_circuit (1 + 2 * k) k :=
    (Boolean.muxCircuit k).comp ((inputs 0 (by omega)).append
      ((inputs (1 + k) (by omega)).append (inputs 1 (by omega))))
  let keepData : def_circuit (i + (k + 1)) i := inputs 0 (by omega)
  have hPair := (fixedStep_hasTemplate G (fields.wirings j.castSucc)).comp
    (HasCodeTemplate.const seed)
  have hNext := (HasCodeTemplate.const chooseChild).comp
    ((HasCodeTemplate.const inputBit.toCircuit).append hPair)
  have hNew := HasCodeTemplate.select firstDifference hNext
    (HasCodeTemplate.literal (fields.siblings j))
  exact (HasCodeTemplate.const keepData).append (hNew.append (HasCodeTemplate.const stillEqual))

private theorem foldl_comp_hasTemplate {w input state count : ℕ}
    (init : def_bits w → def_circuit input state) (hInit : HasCodeTemplate init)
    (step : Fin count → def_bits w → def_circuit state state)
    (hStep : ∀ j, HasCodeTemplate (step j)) :
    HasCodeTemplate (fun x => Fin.foldl count (fun acc j => (step j x).comp acc) (init x)) := by
  induction count with
  | zero => exact hInit
  | succ count ih =>
    simpa only [Fin.foldl_succ_last] using
      (hStep (Fin.last count)).comp (ih (fun j => step j.castSucc) (fun j => hStep j.castSucc))

private theorem tape_hasTemplate {w k i : ℕ} (G : Generator k)
    (fields : TapeKeyFields w k G.wiringWidth i) (out : ℕ) :
    HasCodeTemplate (fun x => (fields.tape x).circuit G out) := by
  let init (x : def_bits w) : def_circuit i (i + (k + 1)) :=
    (Circuit.id Boolean.signature i).append
      ((literal (fun j => (fields.root j).read x)).append
        (literal (fun _ : Fin 1 => fields.punctured.read x)))
  have hInit : HasCodeTemplate init :=
    (HasCodeTemplate.const (Circuit.id Boolean.signature i)).append
      ((HasCodeTemplate.literal (n := i) fields.root).append
        (HasCodeTemplate.literal (n := i) (fun _ : Fin 1 => fields.punctured)))
  have hPath := foldl_comp_hasTemplate init hInit
    (fun j x => (fields.tape x).stepCircuit G j) (tapeStep_hasTemplate G fields)
  have hLast := (expandCircuit_hasTemplate G (fields.wirings (Fin.last i)) out).comp
    (HasCodeTemplate.const (inputs i (by omega) : def_circuit (i + (k + 1)) k))
  let flag : def_circuit (i + (k + 1)) 1 := inputs (i + k) (by omega)
  exact (HasCodeTemplate.select flag hLast
    (HasCodeTemplate.const (literal fun _ : Fin out => false))).comp hPath

/-- The message and tape circuit that feeds the FE's public compiled encryptor. -/
def compilePEncInput {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i) :
    def_circuit i (d.messageWidth i + (I.feAt i).enc.coins) :=
  let suffix := bitsAppend key.seed (fun _ : Fin 1 => key.slot)
  let message := (Circuit.id Boolean.signature i).append (literal suffix)
  let tape := (resizeCircuit d.R (I.feAt i).enc.coins).comp (key.tape.circuit I.generator d.R)
  message.append tape

theorem compilePEnc_eq_inputCircuit {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i) :
    compilePEnc I key = (resizeCircuit (I.feAt i).ctLen d.R).comp
      (((I.feAt i).compileEnc (resize key.publicKey)).comp (compilePEncInput I key)) :=
  rfl

theorem size_compilePEncInput_le {d : CompilerDimensions} {n o i : ℕ} (I : Input d n o)
    (key : EncryptionKey d I.generator.wiringWidth i) :
    (compilePEncInput I key).size ≤ (compilePEnc I key).size := by
  rw [compilePEnc_eq_inputCircuit, Circuit.size_comp, Circuit.size_comp]
  omega

private theorem pencInput_hasTemplate {d : CompilerDimensions} {n o i w : ℕ}
    (I : Input d n o) (fields : EncryptionKeyFields w d.d I.generator.wiringWidth i)
    (pk : def_bits d.R) :
    HasCodeTemplate (fun x => compilePEncInput I (fields.key pk x)) := by
  let data : def_circuit i i := Circuit.id Boolean.signature i
  let suffix := Fin.append fields.seed (fun _ : Fin 1 => fields.slot)
  have hMsg := (HasCodeTemplate.const data).append (HasCodeTemplate.literal (n := i) suffix)
  have hTape := (HasCodeTemplate.const (resizeCircuit d.R (I.feAt i).enc.coins)).comp
    (tape_hasTemplate I.generator fields.tape d.R)
  refine (hMsg.append hTape).of_eq (fun x => ?_)
  have h : (fun j => (suffix j).read x) =
      bitsAppend (fun j => (fields.seed j).read x) (fun _ : Fin 1 => fields.slot.read x) := by
    funext j
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · simp only [suffix, bitsAppend, Fin.append_left]
    · simp only [suffix, bitsAppend, Fin.append_right]
  change (data.append (literal (fun j => (suffix j).read x))).append _ = _
  rw [h]
  rfl

/-- This part of the code depends on tape and message bits alone, for any public key. -/
theorem exists_compilePEncInputTable {d : CompilerDimensions} {n o i w : ℕ}
    (I : Input d n o) (fields : EncryptionKeyFields w d.d I.generator.wiringWidth i) (s : ℕ) :
    let m := d.messageWidth i + (I.feAt i).enc.coins
    ∃ C : def_circuit w (circuitTableWidth i s m + (s + 1)),
      (∀ x pk, evalCircuit C x =
        encodeCountedCircuitTable i s m (compilePEncInput I (fields.key pk x)).code) ∧
      circuitSize C ≤ w + 3 * (circuitTableWidth i s m + (s + 1)) := by
  obtain ⟨C, h, hSize⟩ := (pencInput_hasTemplate I fields (fun _ => false)).exists_countedTableCircuit s
  exact ⟨C, fun x _ => h x, hSize⟩

end Obfuscation.Compiler

end
