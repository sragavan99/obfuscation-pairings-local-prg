module

public import Obfuscation.Defs.SPRG.CompiledWiring

/-!
Provenance: new-here — iteration of the tape generator in `def:tape-form`.

An r-ary tree of height t uses one public index I at every node. The root is a
uniform q(m)-bit tape. Each node's tape is passed through the tape generator and
its first r q(m) output bits are split into consecutively ordered child tapes.
The leaves occur in lexicographic order. At height zero the ordered leaves
consist of the root tape. A prefix has any length at most r^t q(m).

The circuit witnesses charge one compilation of the public wiring and one node
circuit per remaining generator evaluation. The single-tree processing
allowance is C_idx + (J−1)C_node + L + N when J > 0, for L the generator output
width and N the full leaf width. With b trees and the same index there are bJ
node positions and a total full leaf width bN. Height zero and the empty forest
cost zero. The allowance uses whatever sizes the two circuit witnesses supply,
including the least sizes when those witnesses are chosen.
-/

@[expose] public noncomputable section

namespace Obfuscation.Trees

open Cslib
open SPRG

def internalCount (r height : ℕ) : ℕ :=
  ∑ level : Fin height, r ^ level.val

def leafWidth (r height q : ℕ) : ℕ :=
  r ^ height * q

def takePrefix {a b : ℕ} (h : a ≤ b) (x : def_bits b) : def_bits a :=
  fun i => x (Fin.castLE h i)

/-- The first branch selects a consecutive block of leaves at every depth. -/
def expand {r q : ℕ} (step : def_bits q → Fin r → def_bits q) :
    (height : ℕ) → def_bits q → def_bits (leafWidth r height q)
  | 0, root => fun i => root (Fin.cast (by simp [leafWidth]) i)
  | height + 1, root => fun i =>
    let branchAndOffset := finProdFinEquiv.symm
      (Fin.cast (by simp [leafWidth, pow_succ', Nat.mul_assoc]) i :
        Fin (r * leafWidth r height q))
    expand step height (step root branchAndOffset.1) branchAndOffset.2

/-- The tape budget and capacity conditions for this tree's fixed branching and length. -/
structure TapeTree {m out : ℕ} (B : AtLength m out) (e r : ℕ) where
  tapeFits : B.TapeFits e
  branching : 2 ≤ r
  childrenFit : r * tapeLength m e ≤ out

namespace TapeTree

variable {m out e r : ℕ} {B : AtLength m out} (T : TapeTree B e r)

def nodeOutput (I : def_bits B.indexWidth) (tape : def_bits (tapeLength m e)) :
    def_bits (r * tapeLength m e) :=
  takePrefix T.childrenFit (B.tapeEval T.tapeFits.2.1 I tape)

def children (I : def_bits B.indexWidth) (tape : def_bits (tapeLength m e)) :
    Fin r → def_bits (tapeLength m e) :=
  BitString.block (T.nodeOutput I tape)

def leafStream (height : ℕ) (I : def_bits B.indexWidth) (root : def_bits (tapeLength m e)) :
    def_bits (leafWidth r height (tapeLength m e)) :=
  expand (T.children I) height root

end TapeTree

/-- Circuits implementing the two charged operations. Correctness uses every
supported public index and every tape. -/
structure NodeCircuits {m out e r : ℕ} {B : AtLength m out} (T : TapeTree B e r) (d : ℕ) where
  compile : def_circuit B.indexWidth (tapeWiringLength m d e (r * tapeLength m e))
  run : def_circuit (tapeWiringLength m d e (r * tapeLength m e) + tapeLength m e)
    (r * tapeLength m e)
  compileCorrect : ∀ I ∈ B.indexLaw.support,
    evalCircuit compile I = B.tapeWiring d e I T.childrenFit
  runCorrect : ∀ I ∈ B.indexLaw.support, ∀ tape,
    evalCircuit run (bitsAppend (B.tapeWiring d e I T.childrenFit) tape) = T.nodeOutput I tape

def processingCost (r height copies out q compileSize nodeSize : ℕ) : ℕ :=
  let steps := copies * internalCount r height
  if steps = 0 then 0 else
    compileSize + (steps - 1) * nodeSize + out + copies * leafWidth r height q

def NodeCircuits.processing {m out e r d : ℕ} {B : AtLength m out} {T : TapeTree B e r}
    (P : NodeCircuits T d) (height copies : ℕ) : ℕ :=
  processingCost r height copies out (tapeLength m e) (circuitSize P.compile) (circuitSize P.run)

/-- The signed conditional difference for this prefix, averaging the private root. -/
def TapeTree.conditionalGap {m out e r : ℕ} {B : AtLength m out} (T : TapeTree B e r)
    (height : ℕ) {a : ℕ} (ha : a ≤ leafWidth r height (tapeLength m e))
    (D : def_circuit (B.indexWidth + a) 1) (I : def_bits B.indexWidth) : ℝ :=
  let accept := fun y => BitString.bitVal ℝ (evalCircuit D (bitsAppend I y) 0)
  Cslib.Probability.PMF.expect (uniformBits (tapeLength m e))
    (fun root => accept (takePrefix ha (T.leafStream height I root))) -
    Cslib.Probability.PMF.expect (uniformBits a) accept

end Obfuscation.Trees

end
