module

public import Obfuscation.Defs.FE1.XorGenerator
public import Obfuscation.Defs.Compiler.Circuits

/-!
Provenance: new-here — `lem:sym-from-prg`, `lem:prf-from-prg` and `rem:prg-from-hypothesis`.
The tree is from [GGM86], punctured as in [BW13, BGI14, KPTZ13]. The uniform
symmetric key and single-width PRF syntax follow [BV15] Definitions 2.3 and 2.6.

The functions reuse the fixed-index expansion and puncture functions.
The circuit family supplies total evaluation on raw bit strings, and its
step agrees with the XOR generator on sampled indices. A symmetric key
supplies a padded coin block per index, then a root. A PRF key stores one
raw index tuple, one mode bit, a hole, a root and the siblings.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Obfuscation.Theorem

/-- Each raw-index step reads one index bundle and one seed. -/
abbrev XorDoublingFamily (B : SPRG.Family) (e : ℕ) :=
  (m h : ℕ) → def_circuit (h * (B.atLength m).indexWidth + h * SPRG.tapeLength m e)
    (2 * (h * SPRG.tapeLength m e))

/-- The paper's step is specified on the support of the index sampler. -/
def RealizesXorDoubling (B : SPRG.Family) (e : ℕ) (steps : XorDoublingFamily B e) : Prop :=
  ∀ (m h : ℕ), 0 < m → 0 < h →
    let D := B.atLength m
    let q := SPRG.tapeLength m e
    ∀ (hq : D.seedSampler.coins ≤ q) (fit : 2 * (h * q) ≤ SPRG.outputLength m B.stretch)
      (indices : Fin h → def_bits D.indexWidth),
      (∀ v, indices v ∈ D.indexLaw.support) → ∀ seed : def_bits (h * q),
        evalCircuit (steps m h) (bitsAppend (BitString.blocksEquiv.symm indices) seed) =
          xorPrefix D hq fit indices seed

/-- Prefix of a symmetric key. Here k = h q(m). -/
def symKeyWidth (qId h k : ℕ) : ℕ := h * qId + k

/-- Use each padded coin block for its own IdSamp draw, followed by the root. -/
def symKeyMaterial {m out qId h k width : ℕ} (D : SPRG.AtLength m out)
    (coinsFit : D.idSampler.coins ≤ qId) (keyFit : symKeyWidth qId h k ≤ width)
    (key : def_bits width) : def_bits (h * D.indexWidth) × def_bits k :=
  let useful : def_bits (symKeyWidth qId h k) := fun j => key (Fin.castLE keyFit j)
  let coins : def_bits (h * qId) := bitsLeft useful
  let indices := BitString.blocksEquiv.symm fun v =>
    D.idSampler.run Fin.elim0 (fun j => BitString.block coins v (Fin.castLE coinsFit j))
  (indices, bitsRight useful)

def symEncrypt {m out qId h k width length : ℕ} (D : SPRG.AtLength m out)
    (step : def_bits (h * D.indexWidth) → def_prg k)
    (coinsFit : D.idSampler.coins ≤ qId) (keyFit : symKeyWidth qId h k ≤ width)
    (key : def_bits width) (message : def_bits length) : def_bits length :=
  let (indices, root) := symKeyMaterial D coinsFit keyFit key
  message + treeExpand (step indices) root length

/-- Choose the leaf of the requested bit and evaluate only its path. The most
significant path bit is read first to match treeLeaves' left-to-right order. -/
def symDecryptBit {m out qId h k width length : ℕ} (D : SPRG.AtLength m out)
    (step : def_bits (h * D.indexWidth) → def_prg k) (seedPos : 0 < k)
    (coinsFit : D.idSampler.coins ≤ qId) (keyFit : symKeyWidth qId h k ≤ width)
    (key : def_bits width) (cipherBit : Bool) (j : Fin length) : Bool :=
  let (indices, root) := symKeyMaterial D coinsFit keyFit key
  let depth := treeExpansionDepth k length
  let path : def_bits depth := fun b => (j.val / k).testBit (depth - 1 - b.val)
  let leaf := def_tree (step indices) root path
  cipherBit ^^ leaf ⟨j.val % k, Nat.mod_lt _ seedPos⟩

def symView {m out qId h k width length : ℕ} (D : SPRG.AtLength m out)
    (step : def_bits (h * D.indexWidth) → def_prg k)
    (coinsFit : D.idSampler.coins ≤ qId) (keyFit : symKeyWidth qId h k ≤ width)
    (message : def_bits length) : BitLaw length :=
  (uniformBits width).map fun key => symEncrypt D step coinsFit keyFit key message

structure PRFKey (indicesWidth seedWidth depth : ℕ) where
  indices : def_bits indicesWidth
  punctured : Bool
  hole : def_bits depth
  root : def_bits seedWidth
  siblings : Fin depth → def_bits seedWidth

def prfKeyWidth (indicesWidth seedWidth depth : ℕ) : ℕ :=
  indicesWidth + (1 + (depth + (seedWidth + depth * seedWidth)))

def encodePRFKey {w k i : ℕ} (key : PRFKey w k i) : def_bits (prfKeyWidth w k i) :=
  bitsAppend key.indices
    (bitsAppend (fun _ : Fin 1 => key.punctured) (bitsAppend key.hole
      (bitsAppend key.root (BitString.blocksEquiv.symm key.siblings))))

def plainPRFKey {w k : ℕ} (i : ℕ) (indices : def_bits w) (root : def_bits k) : PRFKey w k i :=
  ⟨indices, false, fun _ => false, root, fun _ _ => false⟩

def prfKeyLaw {m out : ℕ} (D : SPRG.AtLength m out) (h k i : ℕ) :
    PMF (PRFKey (h * D.indexWidth) k i) :=
  (independentIndices D h).bind fun indices =>
    (uniformBits k).map (plainPRFKey i (BitString.blocksEquiv.symm indices))

def prfPuncture {w k i : ℕ} (step : def_bits w → def_prg k) (key : PRFKey w k i)
    (hole : def_bits i) : PRFKey w k i :=
  ⟨key.indices, true, hole, fun _ => false, (treePuncture (step key.indices) key.root hole).copath⟩

/-- After the first differing bit the path continues from its stored sibling.
At the hole itself the zero root of a generated punctured key is expanded
along the given path, as in the paper's total evaluator. -/
def prfEval {w k i : ℕ} (stepAt : def_bits w → def_prg k) (key : PRFKey w k i)
    (x : def_bits i) (length : ℕ) : def_bits length :=
  let step := stepAt key.indices
  let seed :=
    if key.punctured then
      match treeEvalPunc step ⟨key.hole, key.siblings⟩ x with
      | some siblingSeed => siblingSeed
      | none => def_tree step key.root x
    else def_tree step key.root x
  treeExpand step seed length

def prfView {m out h k i : ℕ} (D : SPRG.AtLength m out)
    (step : def_bits (h * D.indexWidth) → def_prg k) (hole : def_bits i) (length : ℕ)
    (real : Bool) : BitLaw (prfKeyWidth (h * D.indexWidth) k i + length) :=
  (prfKeyLaw D h k i).bind fun key =>
    let punctured := encodePRFKey (prfPuncture step key hole)
    if real then PMF.pure (bitsAppend punctured (prfEval step key hole length))
    else (uniformBits length).map (bitsAppend punctured)

end Obfuscation.FE1

end
