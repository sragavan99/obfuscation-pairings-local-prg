module

public import Obfuscation.Lib.FE1.PublicWorkLevelProducts
public import Obfuscation.Lib.FE1.PublicWorkQuadLevel
public import Obfuscation.Lib.FE1.PublicWorkQuadBudget
public import Obfuscation.Lib.FE1.PublicWorkRegisters
public import Obfuscation.Lib.FE1.PublicWorkRows
public import Obfuscation.Lib.FE1.PublicWorkSelectorFold

/-!
Checks the typed encryption network for one level. It appends the row
scalars, the base products, the transmitted quadratic words and the selector
entries, with earlier registers retained throughout.
Outside Lean: Lean's `Fin.castLE`, finite products and list indexing.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits SelectorNetwork

variable {C : Configuration} {I : Instance}

/-- Circuit families shared by the levels of the encryption network. -/
structure LevelPrograms where
  reduce : ScalarFamily
  multiply : ScalarFamily
  products : ProductCircuits
  selectors : Primitives

/-- Input addresses, including selector entries emitted by the preceding level. -/
structure LevelInput (C : Configuration) (I : Instance) (n : ℕ) where
  tape : ℕ → Fin n
  product : ProductInput C I n
  first : List (ScalarRefs C I n)
  second : List (ScalarRefs C I n)

namespace ProductInput

/-- Pass the same addresses to a later batch which retains the current registers. -/
def widen {n k : ℕ} (A : ProductInput C I n) (h : n ≤ k) : ProductInput C I k where
  off := A.off.castLE h
  on := A.on.castLE h
  pointer p := ((A.pointer p).1.castLE h, (A.pointer p).2)
  share s i := (A.share s i).castLE h

theorem Reads.widen {n k : ℕ} {A : ProductInput C I n} {r : def_bits n} {s : def_bits k}
    {E : EncryptionState C I} (h : A.Reads r E) (fits : n ≤ k) (preserved : ∀ i : Fin n, s (i.castLE fits) = r i) :
    (A.widen fits).Reads s E where
  off := (preserved A.off).trans h.off
  on := (preserved A.on).trans h.on
  pointer p := (congrArg (fun b => b == (A.pointer p).2) (preserved (A.pointer p).1)).trans (h.pointer p)
  share share bit := (preserved (A.share share bit)).trans (h.share share bit)

end ProductInput

namespace LevelInput

variable {n input : ℕ} (A : LevelInput C I n) (P : LevelPrograms) (pk : PublicKey C I) (t : Fin C.levels)

abbrev rowWidth (C : Configuration) (I : Instance) (n : ℕ) :=
  Network.batchWidth n (C.pairing.scalarLength (C.groupIndex I)) 6

abbrev productWidth (pk : PublicKey C I) (t : Fin C.levels) (n : ℕ) :=
  Network.batchWidth (rowWidth C I n) (C.pairing.scalarLength (C.groupIndex I)) (baseJobCount pk t)

def rowNetwork (N : Network input n) : Network input (rowWidth C I n) :=
  rowBatch P.reduce (pk.quad t).group (C.scalarTapeWidth I) (pk.instructions.levels t).rowStart A.tape N

def afterRowProducts : ProductInput C I (rowWidth C I n) :=
  A.product.widen (Network.le_batchWidth _ _ _)

def afterRowExtras (extras : List (ScalarRefs C I n)) : List (ScalarRefs C I (rowWidth C I n)) :=
  extras.map fun r b => Network.batchInputWire (r b)

def productNetwork (N : Network input n) : Network input (productWidth pk t n) :=
  levelProducts P.products P.reduce pk t A.afterRowProducts (A.rowNetwork P pk t N)

def quadInput : Quadratic.Input C.pairing (C.groupIndex I)
    (pk.instructions.firstWidth (C := C) (I := I) t) (pk.instructions.secondWidth (C := C) (I := I) t)
    (productWidth pk t n) where
  key := pk.quad t
  omissions := pk.instructions.omitted t
  rows a i b := Network.batchInputWire (rowWire a i b)
  first := firstScalarRefs pk t A.afterRowProducts.off (afterRowExtras A.first)
  second := secondScalarRefs pk t A.afterRowProducts.off (afterRowExtras A.second)
  mul := P.multiply (quadMultiplyParameters (pk.quad t).group)

abbrev quadWidth := (A.quadInput P pk t).width

def quadNetwork (N : Network input n) : Network input (A.quadWidth P pk t) :=
  (A.quadInput P pk t).network (A.productNetwork P pk t N)

theorem rowNetwork_preserves (N : Network input n) : N.Preserves (A.rowNetwork P pk t N) :=
  Network.Preserves.batch N _

theorem productNetwork_preserves (N : Network input n) :
    (A.rowNetwork P pk t N).Preserves (A.productNetwork P pk t N) :=
  Network.Preserves.batch _ _

theorem quadNetwork_preserves (N : Network input n) :
    (A.productNetwork P pk t N).Preserves (A.quadNetwork P pk t N) := by
  let Q := A.quadInput P pk t
  let rowAndProducts := A.productNetwork P pk t N
  exact (Network.Preserves.batch rowAndProducts Q.y1Jobs).trans
    ((Network.Preserves.batch (Q.y1Network rowAndProducts) Q.oneJobs).trans
      (Network.Preserves.batch (Q.oneNetwork rowAndProducts) Q.twoJobs))

/-- The outgoing selector stage targets the next level when it exists. -/
def nextLevel (t : Fin C.levels) : Fin C.levels :=
  if h : t.val + 1 < C.levels then ⟨t.val + 1, h⟩ else t

def outgoing (pk : PublicKey C I) (t : Fin C.levels) : List SelectionInstructions :=
  if t.val + 1 < C.levels then (pk.instructions.levels t).selectors else []

def omittedRank? {u v : ℕ} (Q : Quadratic.Input C.pairing (C.groupIndex I) u v n) (j : ℕ) : Option (Fin Q.omitted.length) :=
  let rank := (Q.omitted.map Fin.val).idxOf j
  if h : rank < Q.omitted.length then some ⟨rank, h⟩ else none

/-- Refer to the original tape or off-register in the enlarged quadratic context. -/
def quadOriginalWire (i : Fin n) : Fin (A.quadWidth P pk t) :=
  (A.quadInput P pk t).fromInput (Network.batchInputWire (Network.batchInputWire i))

/-- Selectors consume the old r₁ row and the quadratic base words at their omitted coordinates. -/
def selectorInputs (S : SelectionInstructions) :
    ShareInputs C.pairing (C.groupIndex I) S (A.quadWidth P pk t) :=
  let Q := A.quadInput P pk t
  let off := A.quadOriginalWire P pk t A.product.off
  { tape := fun i => A.quadOriginalWire P pk t (A.tape i)
    row := fun i b => Q.fromInput (Q.rows 1 i b)
    baseTwo := fun pair b => ((omittedRank? Q (S.position pair.1 pair.2)).map fun j => Q.baseTwoOut j b).getD off
    baseOne := fun pair i b => ((omittedRank? Q (S.position pair.1 pair.2)).map fun j => Q.baseOneOut i j b).getD off }

abbrev width := selectorFoldWidth C.pairing (C.groupIndex I) (A.quadWidth P pk t) (outgoing pk t)

def network (N : Network input n) : Network input (A.width P pk t) :=
  selectorFold (C.scalarTapeWidth I) P.selectors (pk.quad t).group (pk.quad (nextLevel (C := C) t)).group
    (outgoing pk t) (A.quadNetwork P pk t N) (A.selectorInputs P pk t)

theorem network_preserves_quad (N : Network input n) :
    (A.quadNetwork P pk t N).Preserves (A.network P pk t N) :=
  ⟨le_selectorFoldWidth _ _, fun x i => selectorFold_registers_input _ _ _ _ _ _ _ x i⟩

theorem network_preserves (N : Network input n) : N.Preserves (A.network P pk t N) :=
  (A.rowNetwork_preserves P pk t N).trans ((A.productNetwork_preserves P pk t N).trans
    ((A.quadNetwork_preserves P pk t N).trans (A.network_preserves_quad P pk t N)))

def ciphertextWires : List (Fin (A.width P pk t)) :=
  (A.quadInput P pk t).wordWires.map (fun i => i.castLE (le_selectorFoldWidth _ _))

def outgoingFirst : List (ScalarRefs C I (A.width P pk t)) :=
  leftFoldWires C.pairing (C.groupIndex I) (A.quadWidth P pk t) (outgoing pk t)

def outgoingSecond : List (ScalarRefs C I (A.width P pk t)) :=
  rightFoldWires C.pairing (C.groupIndex I) (A.quadWidth P pk t) (outgoing pk t)

end LevelInput

end Obfuscation.FE1.PublicWorkNetwork

end
