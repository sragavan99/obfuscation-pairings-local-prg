module

public import Obfuscation.Statements.lem_sym_from_prg
import Obfuscation.Lib.FE1.SymmetricCircuit
import Obfuscation.Lib.FE1.SymmetricPath
import Obfuscation.Lib.FE1.PRFSecurity
import Obfuscation.Lib.SPRG.GeneratorStep
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Checks polynomial-time symmetric encryption and decryption, exact reconstruction,
the concrete circuit size, and the two-view security bound in lem:sym-from-prg.
Outside Lean: cslib-frontier's ComputableInPolyTime composition, product,
arithmetic and bit operations (bitsXorWithInput, bitsGetDWithInput, bool_xor),
BitString.listXor_pair, and Mathlib's polynomial evaluation laws.
-/

public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Compiler FE1 SPRG Theorem
open scoped NNReal

private abbrev symEncryptEncoding :
    (ℕ × ℕ × ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits encBits)))

private abbrev symDecryptEncoding :
    (ℕ × ℕ × ℕ × List Bool × Bool × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encBits (encProd encBool encNat))))

private def encryptList {B : Family} {e : ℕ} (circuits : TapePrefixCircuits B e) (qId : Polynomial ℕ) :
    ℕ × ℕ × ℕ × List Bool × List Bool → List Bool :=
  fun (m, h, n, key, message) => BitString.listXor n [message, symmetricPad circuits qId m h n key]

private def decryptList {B : Family} {e : ℕ} (circuits : TapePrefixCircuits B e) (qId : Polynomial ℕ) :
    ℕ × ℕ × ℕ × List Bool × Bool × ℕ → Bool :=
  fun (m, h, n, key, cipherBit, j) =>
    let pad := symmetricPad circuits qId m h n key
    cipherBit ^^ pad.getD (min pad.length j) false

private theorem computable_encryptList {B : Family} {e : ℕ} (circuits : TapePrefixCircuits B e)
    (hId : B.IdUniform) (qId : Polynomial ℕ) :
    ComputableInPolyTime (encryptList circuits qId) symEncryptEncoding encBits := by
  have H := ComputableInPolyTime.id' (encIn := symEncryptEncoding)
  have hPad := computable_symmetricPad circuits hId qId H.fst' H.snd'.fst' H.snd'.snd'.fst'
    H.snd'.snd'.snd'.fst'
  exact bitsXorWithInput H.snd'.snd'.fst' (cons' H.snd'.snd'.snd'.snd' (cons' hPad (const [])))

private theorem computable_decryptList {B : Family} {e : ℕ} (circuits : TapePrefixCircuits B e)
    (hId : B.IdUniform) (qId : Polynomial ℕ) :
    ComputableInPolyTime (decryptList circuits qId) symDecryptEncoding encBool := by
  have H := ComputableInPolyTime.id' (encIn := symDecryptEncoding)
  have hPad := computable_symmetricPad circuits hId qId H.fst' H.snd'.fst' H.snd'.snd'.fst'
    H.snd'.snd'.snd'.fst'
  have hIndex := binary_min_unary' (length_bits.comp hPad) H.snd'.snd'.snd'.snd'.snd'
  exact bool_xor.comp (H.snd'.snd'.snd'.snd'.fst'.prod (bitsGetDWithInput hPad hIndex false))

private theorem paddedSampler_sizeBound {B : Family} (hId : B.IdUniform) (qId : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ m h,
      circuitSize (packIndexSampler h (padIndexSampler (B.atLength m).idSampler (qId.eval m))).circuit ≤
        P.eval (m + h + 1) := by
  let input := encProd encUnary encUnary
  let circuit := fun p : ℕ × ℕ =>
    (packIndexSampler p.2 (padIndexSampler (B.atLength p.1).idSampler (qId.eval p.1))).circuit
  have hm : ComputableInPolyTime Prod.fst input encUnary := fst _ _
  have hh : ComputableInPolyTime Prod.snd input encUnary := snd _ _
  have hInputs := unary_add' (const 0) (unary_mul' hh ((computable_natPolynomial qId).comp hm))
  have hOutputs := unary_mul' hh ((computable_indexWidth hId).comp hm)
  obtain ⟨a, b, hBound⟩ := (sizeBound_of_code circuit hInputs hOutputs
    (computable_packedPaddedIndexCode hId qId)).exists_le
  refine ⟨Polynomial.C (a * 2 ^ b) * Polynomial.X ^ b, fun m h => (hBound (m, h)).trans ?_⟩
  have hLength : (input (m, h)).length + 1 ≤ 2 * (m + h + 1) := by
    simp only [input, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
    omega
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.mul_pow, Nat.mul_assoc] using Nat.mul_le_mul_left a (Nat.pow_le_pow_left hLength b)

private theorem symmetricCiphertextCharge_le {k M : ℕ} (G : def_gen k) (hk : 0 < k) (hM : 0 < M)
    (hStep : circuitSize G.step ≤ M) {length : ℕ} (hLength : length ≤ M) :
    sharedCiphertextCharge G length ≤ 30 * (M * M) := by
  have hPorts := ports_le_circuitSize G.step
  have hCount := expansionNodes_le_two_mul hk length
  have hWork : expansionNodes k length * (circuitSize G.step + k) ≤ 4 * (M * M) := calc
    _ ≤ (2 * M) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hMM := Nat.le_mul_of_pos_right M hM
  unfold sharedCiphertextCharge sharedExpansionCharge
  omega

theorem lem_sym_from_prg : Statements.lem_sym_from_prg := by
  intro B e valid eFit qId samplerBound
  obtain ⟨circuits⟩ := exists_tapePrefixCircuits B valid e
  have hId := valid.2.2.2.1
  obtain ⟨rawBound, hRawBound⟩ := rawIndexedGenerator_sizeBound circuits hId
  obtain ⟨sampleBound, hSampleBound⟩ := paddedSampler_sizeBound hId qId
  let steps : XorDoublingFamily B e := fun m h => (rawIndexedGenerator B e circuits m h).step
  have realizes : RealizesXorDoubling B e steps := by
    intro m h hm _hh
    dsimp only
    intro _hq fit indices support seed
    have fits := (B.atLength m).tapeFits_of_seedCosts (valid.2.2.1 m hm).2.2 eFit
    exact rawIndexedGenerator_eval circuits hm fit fits indices support seed
  let decryptBound : Polynomial ℕ := sampleBound + 6 * rawBound + 20
  let reserve : Polynomial ℕ := 30 * (rawBound + Polynomial.X) ^ 2
  refine ⟨steps, decryptBound, reserve, encryptList circuits qId, decryptList circuits qId, realizes,
    computable_encryptList circuits hId qId, computable_decryptList circuits hId qId, ?_⟩
  intro m h hm hh
  dsimp only
  intro hq fit n hn
  let D := B.atLength m
  let k := h * tapeLength m e
  let G := rawIndexedGenerator B e circuits m h
  let Gpad := symmetricGenerator D (qId.eval m) (steps m h)
  let coinFit := samplerBound m hm
  have hk2 : 2 ≤ k := two_le_tapeSeed hm hh fit
  have hk : 0 < k := by omega
  have hRaw : circuitSize G.step ≤ rawBound.eval (m + h + 1) := hRawBound m h hh
  refine ⟨expansionNodes_le k n, ?_, ?_, ⟨symmetricDecryptCircuit D (qId.eval m) n (steps m h), ?_, ?_⟩, ?_⟩
  · intro key message
    have hPad := symmetricPad_eq (length := n) circuits qId hk coinFit key
    change BitString.listXor n [List.ofFn message, symmetricPad circuits qId m h n (List.ofFn key)] =
      List.ofFn (symEncrypt D (fixPrefix (steps m h)) coinFit le_rfl key message)
    rw [hPad, BitString.listXor_pair]
    simp only [BitString.ofList_ofFn]
    rfl
  · intro key cipherBit j
    have hPad := symmetricPad_eq (length := n) circuits qId hk coinFit key
    let pad := symmetricPad circuits qId m h n (List.ofFn key)
    change (cipherBit ^^ pad.getD (min pad.length j.val) false) =
      symDecryptBit D (fixPrefix (steps m h)) hk coinFit le_rfl key cipherBit j
    change pad = _ at hPad
    rw [hPad, List.length_ofFn, Nat.min_eq_right j.isLt.le, List.getD_ofFn]
    exact (symDecryptBit_eq_xor_expand D _ hk coinFit le_rfl key cipherBit j).symm
  · refine (size_symmetricDecryptCircuit D hk hn (steps m h)).trans (Nat.mul_le_mul_left n ?_)
    have hSample := hSampleBound m h
    have hBounds := Nat.add_le_add (Nat.add_le_add hSample (Nat.mul_le_mul_left 6 hRaw)) (le_refl 20)
    change circuitSize (packIndexSampler h (padIndexSampler D.idSampler (qId.eval m))).circuit +
      6 * circuitSize G.step + 20 ≤ decryptBound.eval (m + h + 1)
    simpa only [decryptBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using hBounds
  · intro key cipher j
    have hEval := congrFun (eval_symmetricDecryptCircuit D coinFit hk (steps m h) key cipher) j
    exact hEval.trans (symDecryptBit_eq_xor_expand D _ hk coinFit le_rfl key (cipher j) j).symm
  · intro keyWidth keyFit
    constructor
    · intro key message j
      let material := symKeyMaterial D coinFit keyFit key
      have hDecrypt := symDecryptBit_eq_xor_expand D (fixPrefix (steps m h)) hk coinFit keyFit key
        (symEncrypt D (fixPrefix (steps m h)) coinFit keyFit key message j) j
      refine hDecrypt.trans ?_
      let pad := treeExpand (fixPrefix (steps m h) material.1) material.2 n j
      change ((message j ^^ pad) ^^ pad) = message j
      cases message j <;> cases pad <;> decide
    · intro t eps secure x₀ x₁
      let S := m + h + n + 1
      let M := rawBound.eval S + S
      have hM : 0 < M := by unfold M S; omega
      have hStep : circuitSize Gpad.step ≤ M :=
        hRaw.trans (((evalNatPolynomial_monotone rawBound)
          (show m + h + 1 ≤ S by unfold S; omega)).trans (Nat.le_add_right _ _))
      have hLength : n ≤ M := by unfold M S; omega
      have hCharge := symmetricCiphertextCharge_le Gpad hk hM hStep hLength
      have hReserve : reserve.eval S = 30 * (M * M) := by
        simp only [reserve, M, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_ofNat, pow_two]
      have hSecure : def_gen_secure Gpad (t + reserve.eval S) eps :=
        rawIndexGen_secure D hq fit Gpad.sampleWiring Gpad.step
          (symmetricGenerator_law D coinFit (steps m h)) (realizes m h hm hh hq fit) secure
      have hUse : def_gen_secure Gpad (t + sharedCiphertextCharge Gpad n) eps :=
        def_gen_secure_mono (Nat.add_le_add_left (hCharge.trans_eq hReserve.symm) t) hSecure
      have hViews := sharedCiphertext_indist Gpad hk2 eps hUse x₀ x₁
      rw [symmetricView_eq_sharedCiphertext D coinFit hk keyFit (steps m h),
        symmetricView_eq_sharedCiphertext D coinFit hk keyFit (steps m h)]
      exact hViews

end Obfuscation

end
