module

public import Obfuscation.Defs.Indist
public import CslibFrontier.Crypto.Computational.GGM.Circuit
public import CslibFrontier.Crypto.Primitives.PuncturablePRF
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Obfuscation

open Cslib Cslib.Crypto
open scoped NNReal

/-- `def:prg` is a length-doubling generator implemented by an explicit Boolean circuit. -/
abbrev def_prg (k : ℕ) := def_circuit k (2 * k)

/-- A generator circuit at each seed length. -/
abbrev PRGFamily := (k : ℕ) → def_prg k

/-- The cslib generator with the same single-seed evaluation. -/
def prgGenerator {k : ℕ} (G : def_prg k) : PRG.Generator (def_bits k) (def_bits (2 * k)) :=
  ⟨evalCircuit G⟩

/-- Concrete security of one generator circuit. -/
noncomputable def PRGSecure {k : ℕ} (G : def_prg k) (t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps ((uniformBits k).map (evalCircuit G)) (uniformBits (2 * k))

/-- `def:tree` evaluates the GGM tree by consuming the query bits in order. -/
abbrev def_tree {k n : ℕ} (G : def_prg k) (seed : def_bits k) (x : def_bits n) : def_bits k :=
  GGM.evalBits (prgGenerator G) seed x

/-- Leaves of a full GGM tree in lexicographic order, with each leaf's bits consecutive. -/
def treeLeaves {k : ℕ} (G : def_prg k) (seed : def_bits k) : ℕ → List Bool
  | 0 => List.ofFn seed
  | d + 1 =>
    let children := evalCircuit G seed
    treeLeaves G (BitString.block children 0) d ++ treeLeaves G (BitString.block children 1) d

theorem treeLeaves_length {k : ℕ} (G : def_prg k) (seed : def_bits k) (d : ℕ) :
    (treeLeaves G seed d).length = 2 ^ d * k := by
  induction d generalizing seed with
  | zero => simp [treeLeaves]
  | succ d ih =>
    simp only [treeLeaves, List.length_append, ih, pow_succ]
    ring

/-- Ceiling depth used to make at least the requested number of leaf bits. -/
def treeExpansionDepth (k a : ℕ) : ℕ := Nat.clog 2 ((a + k - 1) / k)

/-- Tree expansion uses the least depth with enough leaf bits for a positive seed width. -/
def treeExpand {k : ℕ} (G : def_prg k) (seed : def_bits k) (a : ℕ) : def_bits a :=
  BitString.ofList a (treeLeaves G seed (treeExpansionDepth k a))

/-- Record the off-path siblings and the punctured point. -/
abbrev treePuncture {k n : ℕ} (G : def_prg k) (seed : def_bits k) (x : def_bits n) :
    PuncturedKey k n :=
  ggmPuncture (prgGenerator G) seed x

/-- Read a GGM value by following the first differing path bit. -/
abbrev treeEvalPunc {k n : ℕ} (G : def_prg k) (key : PuncturedKey k n) (x : def_bits n) :
    Option (def_bits k) :=
  ggmEvalPunc (prgGenerator G) key x

/-- A punctured key is encoded by the hole followed by its sibling blocks. -/
def encodePuncturedKey {k n : ℕ} (key : PuncturedKey k n) : def_bits (n + n * k) :=
  bitsAppend key.puncturedPoint (BitString.blocksEquiv.symm key.copath)

theorem encodePuncturedKey_injective {k n : ℕ} :
    Function.Injective (encodePuncturedKey (k := k) (n := n)) := by
  intro a b h
  apply PuncturedKey.ext
  · funext i
    simpa only [encodePuncturedKey, bitsAppend, Fin.append_left] using
      congrFun h (Fin.castAdd (n * k) i)
  · apply BitString.blocksEquiv.symm.injective
    funext i
    simpa only [encodePuncturedKey, bitsAppend, Fin.append_right] using
      congrFun h (Fin.natAdd n i)

/-- The punctured test reads the hole, all siblings and the challenge label, in that order. -/
def puncturedView {k n : ℕ} (challenge : PuncturedKey k n × def_bits k) :
    def_bits (n + (n + 1) * k) :=
  bitsAppend challenge.1.puncturedPoint (packPPRF challenge.1.copath challenge.2)

theorem puncturedView_injective {k n : ℕ} :
    Function.Injective (puncturedView (k := k) (n := n)) := by
  intro a b h
  have hpack : packPPRF a.1.copath a.2 = packPPRF b.1.copath b.2 := by
    funext i
    simpa only [puncturedView, bitsAppend, Fin.append_right] using congrFun h (Fin.natAdd n i)
  have hblocks := (BitString.blocksEquiv (m := n + 1) (k := k)).symm.injective hpack
  apply Prod.ext
  · apply PuncturedKey.ext
    · funext i
      simpa only [puncturedView, bitsAppend, Fin.append_left] using
        congrFun h (Fin.castAdd ((n + 1) * k) i)
    · funext i
      simpa only [Fin.snoc_castSucc] using congrFun hblocks i.castSucc
  · simpa only [Fin.snoc_last] using congrFun hblocks (Fin.last n)

end Obfuscation

end
