module

public import Obfuscation.Defs.SPRG.CompiledWiring
public import Obfuscation.Defs.Compiler.Generator
public import CslibFrontier.Crypto.Computational.GeneratorXor
public import CslibFrontier.Probability.Product

/-!
Provenance: new-here — `rem:prg-from-hypothesis`.

One step XORs the indicated output prefixes of independent indexed generators,
each on its own tape, and gives the index tuple to the concrete test. The Lean
compiler's exact doubling family packs h = floor(k/q(m)) generator tapes in
a seed of length k, ignores the remaining bits, and exposes h compiled wirings.
Here m = ceil(k^(1−c')). At active k, every component produces the first 2k
outputs on one tape. The fallback at other k has empty wiring and zero outputs.

The XOR reuses cslib-frontier's independent-block generator combiner. The
component prefix and the packed wire words have the fixed widths of
`def:tape-form` and `def:compiled-wiring`. The compiler takes the member at
its exact seed length.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib

def generatorNativeSeed (compression : ℚ) (k : ℕ) : ℕ :=
  Nat.ceil ((k : ℝ) ^ (1 - (compression : ℝ)))

def generatorTapeCount (e : ℕ) (compression : ℚ) (k : ℕ) : ℕ :=
  k / SPRG.tapeLength (generatorNativeSeed compression k) e

def generatorIsActive (B : SPRG.Family) (e : ℕ) (compression : ℚ) (k : ℕ) : Prop :=
  0 < generatorTapeCount e compression k ∧
    2 * k ≤ SPRG.outputLength (generatorNativeSeed compression k) B.stretch

/-- The h indices have independent IdSamp laws at the same native length. -/
def independentIndices {m out : ℕ} (B : SPRG.AtLength m out) (h : ℕ) :
    PMF (Fin h → def_bits B.indexWidth) :=
  Probability.PMF.pi (fun _ => B.indexLaw)

/-- XOR an output prefix from each of the h independent tapes. -/
def xorPrefix {m out h q length : ℕ} (B : SPRG.AtLength m out)
    (hq : B.seedSampler.coins ≤ q) (hL : length ≤ out)
    (indices : Fin h → def_bits B.indexWidth) (tapes : def_bits (h * q)) :
    def_bits length :=
  BitString.ofList length
    (Crypto.GeneratorXor.generate h q length
      (fun i tape =>
        if hi : i < h then
          let y := B.tapeEval hq (indices ⟨i, hi⟩) (BitString.ofList q tape)
          List.ofFn (fun j : Fin length => y (Fin.castLE hL j))
        else [])
      (List.ofFn tapes))

def xorReal {m out h q length : ℕ} (B : SPRG.AtLength m out)
    (hq : B.seedSampler.coins ≤ q) (hL : length ≤ out) :
    BitLaw (h * B.indexWidth + length) :=
  (independentIndices B h).bind fun indices =>
    (uniformBits (h * q)).map fun tapes =>
      bitsAppend (BitString.blocksEquiv.symm indices) (xorPrefix B hq hL indices tapes)

def xorIdeal {m out : ℕ} (B : SPRG.AtLength m out) (h length : ℕ) :
    BitLaw (h * B.indexWidth + length) :=
  (independentIndices B h).bind fun indices =>
    (uniformBits length).map (bitsAppend (BitString.blocksEquiv.symm indices))

def compiledBundle {m out h length : ℕ} (B : SPRG.AtLength m out) (d e : ℕ)
    (hL : length ≤ out) (indices : Fin h → def_bits B.indexWidth) :
    def_bits (h * SPRG.tapeWiringLength m d e length) :=
  BitString.blocksEquiv.symm fun i => B.tapeWiring d e (indices i) hL

/-- Law and evaluation of the compiler generator at every active length. -/
def RealizesGenerator (B : SPRG.Family) (e : ℕ) (compression : ℚ) (G : GenFamily) : Prop :=
  ∀ k, 2 ≤ k →
    let m := generatorNativeSeed compression k
    let h := generatorTapeCount e compression k
    let q := SPRG.tapeLength m e
    let D := B.atLength m
    let g := G k
    (∀ active : generatorIsActive B e compression k,
      ∃ (hw : h * SPRG.tapeWiringLength m B.arity e (2 * k) = g.wiringWidth)
        (hq : D.seedSampler.coins ≤ q) (hUsed : h * q ≤ k),
        g.sampleWiring.coins = h * D.idSampler.coins ∧
        g.sampleWiring.law Fin.elim0 =
          (independentIndices D h).map (fun indices =>
            cast (congrArg def_bits hw) (compiledBundle D B.arity e active.2 indices)) ∧
        ∀ (indices : Fin h → def_bits D.indexWidth),
          (∀ v, indices v ∈ D.indexLaw.support) → ∀ seed,
          evalCircuit g.step (bitsAppend
            (cast (congrArg def_bits hw) (compiledBundle D B.arity e active.2 indices)) seed) =
            xorPrefix D hq active.2 indices (fun j => seed (Fin.castLE hUsed j))) ∧
    (¬generatorIsActive B e compression k →
      g.wiringWidth = 0 ∧ g.sampleWiring.coins = 0 ∧ ∀ x, evalCircuit g.step x = fun _ => false)

/-- One-time encryption under independently sampled indices and a uniform root.
The index bundle and seed are internal to the view. -/
def symmetricCiphertext {m out k length : ℕ} (B : SPRG.AtLength m out) (h : ℕ)
    (step : (Fin h → def_bits B.indexWidth) → def_prg k) (message : def_bits length) :
    BitLaw length :=
  (independentIndices B h).bind fun indices =>
    (uniformBits k).map fun root => message + treeExpand (step indices) root length

/-- The punctured key contains the indices, the hole and the siblings. The ideal view
uses the genuine punctured key with an independent uniform value at the hole. -/
def puncturedExpansionView {m out k depth length : ℕ} (B : SPRG.AtLength m out) (h : ℕ)
    (step : (Fin h → def_bits B.indexWidth) → def_prg k) (hole : def_bits depth)
    (real : Bool) : BitLaw ((h * B.indexWidth + (depth + depth * k)) + length) :=
  (independentIndices B h).bind fun indices =>
    (uniformBits k).bind fun root =>
      let g := step indices
      let key := bitsAppend (BitString.blocksEquiv.symm indices)
        (encodePuncturedKey (treePuncture g root hole))
      if real then PMF.pure (bitsAppend key (treeExpand g (def_tree g root hole) length))
      else (uniformBits length).map (bitsAppend key)

def expansionNodes (k length : ℕ) : ℕ :=
  2 ^ treeExpansionDepth k length - 1

end Obfuscation.Theorem

end
