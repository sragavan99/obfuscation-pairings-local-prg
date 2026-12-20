module

public import Obfuscation.Lib.CompilerProof.CutCircuits
public import Obfuscation.Lib.CompilerProof.PEncEncoding
public import Obfuscation.Lib.CompilerProof.TableAssembly

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib.Circuits

/-- Fixed tape data in a description circuit with arbitrary extra inputs. -/
def TapeKeyFields.fixed {w k W i : ℕ} (key : TapeKey k W i) : TapeKeyFields w k W i :=
  ⟨.inl key.punctured, key.hole, fun j => .inl (key.root j),
    fun j b => .inl (key.siblings j b), fun j b => .inl (key.wirings j b)⟩

@[simp] theorem TapeKeyFields.tape_fixed {w k W i : ℕ} (key : TapeKey k W i)
    (x : def_bits w) : (TapeKeyFields.fixed key).tape x = key := rfl

def EncryptionKeyFields.fixed {w k W i : ℕ} (key : TapeKey k W i)
    (seed : def_bits k) (slot : Bool) : EncryptionKeyFields w k W i :=
  ⟨.fixed key, fun j => .inl (seed j), .inl slot⟩

@[simp] theorem EncryptionKeyFields.key_fixed {d : CompilerDimensions} {w W i : ℕ}
    (key : TapeKey d.d W i) (seed : def_bits d.d) (slot : Bool)
    (pk : def_bits d.R) (x : def_bits w) :
    (EncryptionKeyFields.fixed key seed slot).key pk x = ⟨pk, key, seed, slot⟩ := rfl

def compilePEncTableCost {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ) : ℕ :=
  let F := I.feAt i
  let m := d.messageWidth i + F.enc.coins
  let encS := F.encSizeCap
  let S := d.S
  countedTableWidth i S m + circuitGateCost F.comp +
    circuitGateCost (decodeCountedCircuitTable encS m F.ctLen) +
    circuitGateCost (compCircuitTables i m F.ctLen S encS) +
    countedTableWidth F.ctLen 1 d.R +
    circuitGateCost (compCircuitTables i F.ctLen d.R (S + encS) 1) +
    circuitGateCost (resizeCircuitTable i (S + encS + 1) d.R S)

/-- The FE public-key compiler supplies the encryptor's exact syntax. Connect it to the
message and tape inputs and ciphertext padding, preserving the compiler's gate order. -/
theorem exists_compilePEncTableCircuit {d : CompilerDimensions} {n o i w B : ℕ}
    (I : Input d n o) (fields : EncryptionKeyFields w d.d I.generator.wiringWidth i)
    (readPk : def_circuit w (I.feAt i).pkLen) (fits : (I.feAt i).pkLen ≤ d.R)
    (efficient : FEEfficient (I.feAt i) B) :
    let F := I.feAt i
    ∃ C : def_circuit w (countedTableWidth i d.S d.R),
      circuitGateCost C ≤ circuitGateCost readPk + compilePEncTableCost I i ∧
      ∀ (x : def_bits w) (f : BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i))
        (j : def_bits F.joint.coins),
        evalCircuit readPk x = (FEJoint F f j).1 →
        let key := fields.key (resize (evalCircuit readPk x)) x
        circuitSize (compilePEnc I key) ≤ d.S →
        evalCircuit C x = encodeCountedCircuitTable i d.S d.R (compilePEnc I key).code := by
  dsimp only
  let F := I.feAt i
  let m := d.messageWidth i + F.enc.coins
  let encS := F.encSizeCap
  let S := d.S
  let pad := resizeCircuit F.ctLen d.R
  obtain ⟨readInputs, hInputs, hInputSize⟩ := exists_compilePEncInputTable I fields S
  let readEnc := (decodeCountedCircuitTable encS m F.ctLen).comp (F.comp.comp readPk)
  let core := (compCircuitTables i m F.ctLen S encS).comp (readInputs.append readEnc)
  let added := (compCircuitTables i F.ctLen d.R (S + encS) 1).comp
    (core.append (literal (encodeCountedCircuitTable F.ctLen 1 d.R pad.code)))
  refine ⟨(resizeCircuitTable i (S + encS + 1) d.R S).comp added, ?_, ?_⟩
  · rw [circuitSize_eq_ports_add_gateCost] at hInputSize
    have hIn : circuitGateCost readInputs ≤ countedTableWidth i S m := by
      change w + 2 * countedTableWidth i S m + circuitGateCost readInputs ≤
        w + 3 * countedTableWidth i S m at hInputSize
      omega
    simp only [added, core, readEnc, circuitGateCost_comp, circuitGateCost_append, gateCost_literal,
      compilePEncTableCost]
    dsimp only [F, m, encS, S] at hIn ⊢
    change _ + countedTableWidth ((I.feAt i).ctLen) 1 d.R + _ + _ ≤ _
    omega
  · intro x f j issued hSize
    let key := fields.key (resize (evalCircuit readPk x)) x
    change circuitSize (compilePEnc I key) ≤ d.S at hSize
    change _ = encodeCountedCircuitTable i d.S d.R (compilePEnc I key).code
    let input := compilePEncInput I key
    let enc := F.compileEnc (resize key.publicKey)
    have hPk : resize key.publicKey = (FEJoint F f j).1 :=
      (resize_resize_of_le fits (evalCircuit readPk x)).trans issued
    obtain ⟨hEnc, hEncCode⟩ := efficient.2.2.2.2.2 f j
    have rEnc : evalCircuit readEnc x = encodeCountedCircuitTable m encS F.ctLen enc.code := by
      dsimp only [readEnc]
      rw [eval_comp, eval_comp, issued, hEncCode, eval_decodeCountedCircuitTable]
      change _ = encodeCountedCircuitTable m encS F.ctLen (F.compileEnc (resize key.publicKey)).code
      rw [hPk]
    have hInput : input.code.1.length ≤ S := by
      rw [Circuit.length_code_fst]
      exact (size_compilePEncInput_le I key).trans ((gateCount_le_circuitSize _).trans hSize)
    have hEnc' : enc.code.1.length ≤ encS := by
      change (F.compileEnc (resize key.publicKey)).code.1.length ≤ encS
      rw [hPk]
      exact bounded_code_length_fits ⟨_, hEnc⟩
    have hCore : (enc.comp input).code.1.length ≤ S + encS := by
      rw [Circuit.length_code_fst] at hInput hEnc'
      rw [Circuit.length_code_fst, Circuit.size_comp]
      omega
    have hPad : pad.code.1.length ≤ 1 := by
      rw [Circuit.length_code_fst]
      exact (Nat.le_add_right _ _ : pad.size ≤ circuitGateCost pad).trans (gateCost_resizeCircuit_le _ _)
    have hAdded : (pad.comp (enc.comp input)).code.1.length ≤ S + encS + 1 := by
      rw [Circuit.length_code_fst] at hCore hPad
      rw [Circuit.length_code_fst, Circuit.size_comp]
      omega
    have hCoreEval : evalCircuit core x =
        encodeCountedCircuitTable i (S + encS) F.ctLen (enc.comp input).code := by
      simp only [core, eval_comp, eval_append]
      rw [hInputs x (resize (evalCircuit readPk x)), rEnc]
      exact eval_compCircuitTables input enc hInput hEnc'
    simp only [added, eval_comp, eval_append, eval_literal]
    rw [hCoreEval, eval_compCircuitTables _ _ hCore hPad, eval_resizeCircuitTable _ hAdded]
    rw [compilePEnc_eq_inputCircuit I key]

private def extendCircuit (i : ℕ) (b : Bool) : def_circuit i (i + 1) :=
  (Circuit.id Boolean.signature i).append (literal fun _ : Fin 1 => b)

private theorem extendCircuit_code_length (i : ℕ) (b : Bool) :
    (extendCircuit i b).code.1.length ≤ 1 := by
  rw [Circuit.length_code_fst]
  refine (Nat.le_add_right _ _ : (extendCircuit i b).size ≤ circuitGateCost (extendCircuit i b)).trans ?_
  change circuitGateCost (extendCircuit i b) ≤ 1
  simp only [extendCircuit, circuitGateCost_append, gateCost_literal,
    show circuitGateCost (Circuit.id Boolean.signature i) = 0 from rfl, Nat.zero_add, le_refl]

def onExtensionsTableCost (i R S : ℕ) : ℕ :=
  2 * (countedTableWidth i 1 (i + 1) + circuitGateCost (compCircuitTables i (i + 1) R 1 S)) +
    circuitGateCost (appendCircuitTables i (1 + S) (1 + S) R R) +
    circuitGateCost (resizeCircuitTable i ((1 + S) + (1 + S)) (R + R) S)

/-- Feed one encryption circuit with the two possible one-bit extensions, preserving the
two copies in the frozen syntax. The encoding circuit takes just one table as input. -/
theorem exists_onExtensionsTableCircuit (i R S : ℕ) :
    ∃ C : def_circuit (countedTableWidth (i + 1) S R) (countedTableWidth i S (R + R)),
      circuitGateCost C ≤ onExtensionsTableCost i R S ∧
      ∀ enc : def_circuit (i + 1) R, enc.code.1.length ≤ S →
        (onExtensions enc).code.1.length ≤ S →
        evalCircuit C (encodeCountedCircuitTable (i + 1) S R enc.code) =
          encodeCountedCircuitTable i S (R + R) (onExtensions enc).code := by
  let read (b : Bool) :=
    (literal (encodeCountedCircuitTable i 1 (i + 1) (extendCircuit i b).code)).append
      (Circuit.id Boolean.signature (countedTableWidth (i + 1) S R))
  let extend (b : Bool) := (compCircuitTables i (i + 1) R 1 S).comp (read b)
  let join := (appendCircuitTables i (1 + S) (1 + S) R R).comp
    ((extend false).append (extend true))
  refine ⟨(resizeCircuitTable i ((1 + S) + (1 + S)) (R + R) S).comp join, ?_, ?_⟩
  · simp only [extend, read, join, circuitGateCost_comp, circuitGateCost_append, gateCost_literal,
      show ∀ n, circuitGateCost (Circuit.id Boolean.signature n) = 0 from fun _ => rfl,
      Nat.add_zero, onExtensionsTableCost, Nat.two_mul]
    rfl
  · intro enc hEnc hFinal
    have hSize (b : Bool) : (enc.comp (extendCircuit i b)).code.1.length ≤ 1 + S := by
      have h := extendCircuit_code_length i b
      rw [Circuit.length_code_fst] at h hEnc
      rw [Circuit.length_code_fst, Circuit.size_comp]
      omega
    have hBoth : (onExtensions enc).code.1.length ≤ (1 + S) + (1 + S) := by
      have h₀ := hSize false
      have h₁ := hSize true
      rw [Circuit.length_code_fst] at h₀ h₁
      change ((enc.comp (extendCircuit i false)).append (enc.comp (extendCircuit i true))).code.1.length ≤ _
      rw [Circuit.length_code_fst, Circuit.size_append]
      omega
    have hExt (b : Bool) :
        evalCircuit (extend b) (encodeCountedCircuitTable (i + 1) S R enc.code) =
          encodeCountedCircuitTable i (1 + S) R (enc.comp (extendCircuit i b)).code := by
      simp only [extend, read, eval_comp, eval_append, eval_id, eval_literal]
      exact eval_compCircuitTables _ _ (extendCircuit_code_length i b) hEnc
    simp only [eval_comp, join, eval_append, hExt]
    rw [eval_appendCircuitTables _ _ (hSize false) (hSize true)]
    exact eval_resizeCircuitTable (onExtensions enc) hBoth

end Obfuscation.Compiler

end
