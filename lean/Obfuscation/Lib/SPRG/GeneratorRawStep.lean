module

public import Obfuscation.Lib.SPRG.GeneratorSampler
public import Obfuscation.Lib.SPRG.BundleXorCircuit
public import Obfuscation.Lib.CompilerExpansionCircuits
import Obfuscation.Lib.SPRG.TapeWiringLaw

/-!
This file checks the raw-index doubling step in `rem:prg-from-hypothesis`.

Outside Lean: `Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`,
`Circuit.eval_append`, `Circuit.eval_mapInputs`), `Mathlib.Data.Fin.Tuple.Basic`
(`Fin.append_left`, `Fin.append_right`), `Mathlib.Data.Fin.Tuple.Take` (`Fin.take_eq_self`),
`Mathlib.Data.Nat.Log` (`Nat.clog_le_of_le_pow`), and
`Mathlib.Algebra.Polynomial.Eval.Defs` (evaluation of powers, sums and products).
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits Obfuscation.SPRG

/-- A single component runner on the raw index, compiling the fields before reading the tape. -/
def rawRunner {B : Family} {e : ℕ} (C : TapePrefixCircuits B e) (m r : ℕ) :
    def_circuit ((B.atLength m).indexWidth + tapeLength m e) r :=
  let w := (B.atLength m).indexWidth
  let q := tapeLength m e
  (C.run m r).comp (((C.compile m r).mapInputs (Fin.castAdd q)).append
    (Compiler.inputs (m := q) w le_rfl))

/-- One raw index and one padded tape give the prescribed prefix. -/
theorem eval_rawRunner {B : Family} {e m r : ℕ} (C : TapePrefixCircuits B e)
    (hm : 0 < m) (hr : r ≤ outputLength m B.stretch) (fits : (B.atLength m).TapeFits e)
    (I : def_bits (B.atLength m).indexWidth) (hI : I ∈ (B.atLength m).indexLaw.support)
    (u : def_bits (tapeLength m e)) :
    evalCircuit (rawRunner C m r) (bitsAppend I u) =
      Trees.takePrefix hr ((B.atLength m).tapeEval fits.2.1 I u) := by
  have left : (fun j => bitsAppend I u (Fin.castAdd (tapeLength m e) j)) = I :=
    funext (Fin.append_left I u)
  have right : (fun j => bitsAppend I u (Fin.natAdd (B.atLength m).indexWidth j)) = u :=
    funext (Fin.append_right I u)
  simp only [rawRunner, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    Compiler.inputs, Circuit.eval_wiring, Function.comp_def, left]
  have tapeEq : (fun i : Fin (tapeLength m e) =>
      bitsAppend I u ⟨(B.atLength m).indexWidth + i.val, _⟩) = u := right
  rw [tapeEq]
  change evalCircuit (C.run m r) (bitsAppend (evalCircuit (C.compile m r) I) u) = _
  rw [C.compileCorrect m r hm hr I hI]
  exact C.runCorrect m r hm hr fits I hI u

/-- An indexed generator whose public wiring is its tuple of raw indices. -/
def rawIndexedGenerator (B : Family) (e : ℕ) (C : TapePrefixCircuits B e) (m h : ℕ) :
    def_gen (h * tapeLength m e) where
  wiringWidth := h * (B.atLength m).indexWidth
  sampleWiring := packIndexSampler h (B.atLength m).idSampler
  step := bundleXorStep le_rfl (rawRunner C m (2 * (h * tapeLength m e)))

/-- Specializing the public index bundle to its sampled value gives the XOR step. -/
theorem rawIndexedGenerator_eval {B : Family} {e m h : ℕ} (C : TapePrefixCircuits B e)
    (hm : 0 < m) (hr : 2 * (h * tapeLength m e) ≤ outputLength m B.stretch)
    (fits : (B.atLength m).TapeFits e)
    (indices : Fin h → def_bits (B.atLength m).indexWidth)
    (hSupport : ∀ v, indices v ∈ (B.atLength m).indexLaw.support)
    (seed : def_bits (h * tapeLength m e)) :
    evalCircuit (rawIndexedGenerator B e C m h).step
      (bitsAppend (BitString.blocksEquiv.symm indices) seed) =
      xorPrefix (B.atLength m) fits.2.1 hr indices seed := by
  have he := eval_bundleXorStep_xorPrefix (B.atLength m) fits.2.1 hr le_rfl
    (rawRunner C m _) indices indices seed
    (fun v u => eval_rawRunner C hm hr fits (indices v) (hSupport v) u)
  simpa only [rawIndexedGenerator, Fin.take_eq_self] using he

/-- The raw index sampler has exactly the independent-bundle law. -/
theorem rawIndexedGenerator_law {B : Family} {e m h : ℕ} (C : TapePrefixCircuits B e) :
    (rawIndexedGenerator B e C m h).sampleWiring.law Fin.elim0 =
      (independentIndices (B.atLength m) h).map BitString.blocksEquiv.symm :=
  packIndexSampler_law_independent (B.atLength m) h

private theorem rawRunner_size_le {B : Family} {e : ℕ} (C : TapePrefixCircuits B e) (m r : ℕ) :
    circuitSize (rawRunner C m r) ≤
      2 * circuitSize (C.compile m r) + circuitSize (C.run m r) + tapeLength m e + 2 * r := by
  have hc : (B.atLength m).indexWidth ≤ circuitSize (C.compile m r) :=
    (Nat.le_add_right _ _).trans (ports_le_circuitSize _)
  have hCompile := circuitGateCost_le_circuitSize (C.compile m r)
  have hRun := circuitGateCost_le_circuitSize (C.run m r)
  rw [circuitSize_eq_ports_add_gateCost]
  simp only [rawRunner, circuitGateCost_comp, circuitGateCost_append, circuitGateCost_mapInputs,
    Compiler.inputs, circuitGateCost_wiring, Nat.add_zero]
  omega

/-- One polynomial in the sum of native length and component count bounds every raw step. -/
theorem rawIndexedGenerator_sizeBound {B : Family} {e : ℕ} (C : TapePrefixCircuits B e)
    (hId : B.IdUniform) :
    ∃ stepBound : Polynomial ℕ, ∀ m h, 0 < h →
      circuitSize (rawIndexedGenerator B e C m h).step ≤ stepBound.eval (m + h + 1) := by
  obtain ⟨c, d, hc⟩ := C.compile_sizeBound hId
  obtain ⟨a, b, ha⟩ := C.run_sizeBound
  let X : Polynomial ℕ := Polynomial.X
  let q := X * X ^ e
  let r := 2 * (X * q)
  let compile := Polynomial.C c * (X + r + 1) ^ d
  let run := Polynomial.C a * (X + r + 1) ^ b
  let raw := 2 * compile + run + q + 2 * r
  let size := X * compile + X * q + 2 * r + 3 * (r + X * (raw + 15 * r))
  refine ⟨size, fun m h hh => ?_⟩
  let x := m + h + 1
  let k := h * tapeLength m e
  let ell := 2 * k
  have hmX : m ≤ x := by dsimp [x]; omega
  have hhX : h ≤ x := by dsimp [x]; omega
  have hLog : logLength m ≤ x :=
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m + 2)).le).trans (by dsimp [x]; omega)
  have hQ : tapeLength m e ≤ x * x ^ e :=
    Nat.mul_le_mul hmX (Nat.pow_le_pow_left hLog _)
  have hK : k ≤ x * (x * x ^ e) := Nat.mul_le_mul hhX hQ
  have hEll : ell ≤ 2 * (x * (x * x ^ e)) := Nat.mul_le_mul_left 2 hK
  have hArg : m + ell + 1 ≤ x + 2 * (x * (x * x ^ e)) + 1 := by omega
  have hCompile : circuitSize (C.compile m ell) ≤ c * (x + 2 * (x * (x * x ^ e)) + 1) ^ d :=
    (hc m ell).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hArg _))
  have hRun : circuitSize (C.run m ell) ≤ a * (x + 2 * (x * (x * x ^ e)) + 1) ^ b :=
    (ha m ell).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hArg _))
  have hw : (B.atLength m).indexWidth ≤ c * (x + 2 * (x * (x * x ^ e)) + 1) ^ d :=
    ((Nat.le_add_right _ _).trans (ports_le_circuitSize (C.compile m ell))).trans hCompile
  change circuitSize (bundleXorStep le_rfl (rawRunner C m ell)) ≤ size.eval x
  refine (circuitSize_bundleXorStep_le _ _).trans ?_
  simp only [size, raw, X, q, r, compile, run, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  have hRaw := rawRunner_size_le C m ell
  gcongr
  exact hRaw.trans (by gcongr)

end Obfuscation.Theorem

end
