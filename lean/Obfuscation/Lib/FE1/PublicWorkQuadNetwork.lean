module

public import Obfuscation.Lib.FE1.PublicWorkStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's `finProdFinEquiv`, `Fin.castAdd`, `Fin.natAdd`,
`Finset.sum_le_sum`, and Lean's `Fin.append` and list enumeration equations.
Checks the typed quadratic encryption jobs, sharing the y₁ registers and
retaining transmitted ciphertext fields and omitted selector bases.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.Quadratic

open Cslib.Circuits Network

variable {F : def_pairing} {κ u v n m : ℕ}

structure Input (F : def_pairing) (κ u v n : ℕ) where
  key : QuadEncodedPublicKey F κ u v
  omissions : Finset (Fin v)
  rows : Fin 3 → Fin 2 → Fin (F.scalarLength κ) → Fin n
  first : Fin u → Fin (F.scalarLength κ) → Fin n
  second : Fin v → Fin (F.scalarLength κ) → Fin n
  mul : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ)

namespace Input

variable (Q : Input F κ u v n)

abbrev one := F.elementLength .one κ
abbrev two := F.elementLength .two κ
abbrev scalar := F.scalarLength κ

abbrev easy := PartialQuadWords.easyOrder Q.omissions

def omitted : List (Fin v) := (List.finRange v).filter fun j => decide (j ∈ Q.omissions)

abbrev y1Width := batchWidth n (one (F := F) (κ := κ)) u
abbrev oneJobsCount := 3 + (2 * Q.easy.length + (u * 2 + 2 * Q.omitted.length))
abbrev twoJobsCount := Q.easy.length + Q.omitted.length
abbrev oneWidth := batchWidth (y1Width (F := F) (κ := κ) (n := n) (u := u)) (one (F := F) (κ := κ)) Q.oneJobsCount
abbrev width := batchWidth Q.oneWidth (two (F := F) (κ := κ)) Q.twoJobsCount

/-- Read two scalars of one row in the order expected by the row circuits. -/
def rowInput (r : Fin 3) : Fin (scalar (F := F) (κ := κ) + scalar (F := F) (κ := κ)) → Fin n :=
  Fin.append (Q.rows r 0) (Q.rows r 1)

def y1Jobs (j : Fin u) : Step n (one (F := F) (κ := κ)) :=
  ⟨_, Fin.append (Q.rowInput 1) (Q.first j), Q.key.y1Circuit j⟩

abbrev y1Out (j : Fin u) (b : Fin (one (F := F) (κ := κ))) : Fin (y1Width (F := F) (κ := κ) (n := n) (u := u)) :=
  batchOutputWire j b

def c0Job (j : Fin 3) : Step (y1Width (F := F) (κ := κ) (n := n) (u := u)) (one (F := F) (κ := κ)) :=
  Network.Step.widen (le_batchWidth _ _ _) ⟨_, Q.rowInput 0, Q.key.c0Circuit j⟩

def y0LeftJob (i : Fin 2) (j : Fin Q.easy.length) : Step (y1Width (F := F) (κ := κ) (n := n) (u := u)) (one (F := F) (κ := κ)) :=
  let j := Q.easy.get j
  Network.Step.widen (le_batchWidth _ _ _) ⟨_, Fin.append (Q.rowInput 0) (Fin.append (Q.rows 1 i) (Q.second j.val)),
    Q.key.y0LeftCircuit Q.mul i j.val⟩

def y0RightJob (j : Fin u) (i : Fin 2) : Step (y1Width (F := F) (κ := κ) (n := n) (u := u)) (one (F := F) (κ := κ)) :=
  let base := batchInputWire (o := one (F := F) (κ := κ)) (k := u)
  ⟨_, Fin.append (base ∘ Q.rowInput 0) (Fin.append (base ∘ Q.rows 2 i) (y1Out (n := n) j)),
    Q.key.y0RightCircuit j i⟩

def baseOneJob (i : Fin 2) (j : Fin Q.omitted.length) :
    Step (y1Width (F := F) (κ := κ) (n := n) (u := u)) (one (F := F) (κ := κ)) :=
  Network.Step.widen (le_batchWidth _ _ _) ⟨_, Q.rowInput 0,
    quadWordRowCircuit Q.key.group .one (fun a => Q.key.a₀w₀ a (.inl (i, Q.omitted.get j)))⟩

def oneJobs : Fin Q.oneJobsCount → Step (y1Width (F := F) (κ := κ) (n := n) (u := u)) (one (F := F) (κ := κ)) :=
  Fin.append Q.c0Job (Fin.append
    (fun j => Q.y0LeftJob (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (Fin.append (fun j => Q.y0RightJob (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
      (fun j => Q.baseOneJob (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)))

def y2Job (j : Fin Q.easy.length) : Step Q.oneWidth (two (F := F) (κ := κ)) :=
  let j := Q.easy.get j
  Network.Step.widen ((le_batchWidth n (one (F := F) (κ := κ)) u).trans (le_batchWidth _ _ _))
    ⟨_, Fin.append (Q.rowInput 2) (Q.second j.val), Q.key.y2Circuit j.val⟩

def baseTwoJob (j : Fin Q.omitted.length) : Step Q.oneWidth (two (F := F) (κ := κ)) :=
  Network.Step.widen ((le_batchWidth n (one (F := F) (κ := κ)) u).trans (le_batchWidth _ _ _))
    ⟨_, Q.rowInput 2, quadWordRowCircuit Q.key.group .two (fun a => Q.key.a₂ a (Q.omitted.get j))⟩

def twoJobs : Fin Q.twoJobsCount → Step Q.oneWidth (two (F := F) (κ := κ)) :=
  Fin.append Q.y2Job Q.baseTwoJob

def y1Network (N : Network m n) : Network m (y1Width (F := F) (κ := κ) (n := n) (u := u)) :=
  N.batch u Q.y1Jobs

def oneNetwork (N : Network m n) : Network m Q.oneWidth :=
  (Q.y1Network N).batch Q.oneJobsCount Q.oneJobs

def network (N : Network m n) : Network m Q.width :=
  (Q.oneNetwork N).batch Q.twoJobsCount Q.twoJobs

abbrev fromInput (i : Fin n) : Fin Q.width :=
  batchInputWire (batchInputWire (batchInputWire i))

abbrev c0Index (j : Fin 3) : Fin Q.oneJobsCount := Fin.castAdd _ j
abbrev y0LeftIndex (i : Fin 2) (j : Fin Q.easy.length) : Fin Q.oneJobsCount :=
  Fin.natAdd 3 (Fin.castAdd _ (finProdFinEquiv (i, j)))
abbrev y0RightIndex (j : Fin u) (i : Fin 2) : Fin Q.oneJobsCount :=
  Fin.natAdd 3 (Fin.natAdd (2 * Q.easy.length) (Fin.castAdd _ (finProdFinEquiv (j, i))))
abbrev baseOneIndex (i : Fin 2) (j : Fin Q.omitted.length) : Fin Q.oneJobsCount :=
  Fin.natAdd 3 (Fin.natAdd (2 * Q.easy.length) (Fin.natAdd (u * 2) (finProdFinEquiv (i, j))))

abbrev c0Out (j : Fin 3) (b : Fin (one (F := F) (κ := κ))) : Fin Q.width :=
  batchInputWire (batchOutputWire (Q.c0Index j) b)
abbrev firstOut (j : Fin u) (b : Fin (one (F := F) (κ := κ))) : Fin Q.width :=
  batchInputWire (batchInputWire (y1Out j b))
abbrev y0LeftOut (i : Fin 2) (j : Fin Q.easy.length) (b : Fin (one (F := F) (κ := κ))) : Fin Q.width :=
  batchInputWire (batchOutputWire (Q.y0LeftIndex i j) b)
abbrev y0RightOut (j : Fin u) (i : Fin 2) (b : Fin (one (F := F) (κ := κ))) : Fin Q.width :=
  batchInputWire (batchOutputWire (Q.y0RightIndex j i) b)
abbrev y2Out (j : Fin Q.easy.length) (b : Fin (two (F := F) (κ := κ))) : Fin Q.width :=
  batchOutputWire (Fin.castAdd Q.omitted.length j) b
abbrev baseOneOut (i : Fin 2) (j : Fin Q.omitted.length) (b : Fin (one (F := F) (κ := κ))) : Fin Q.width :=
  batchInputWire (batchOutputWire (Q.baseOneIndex i j) b)
abbrev baseTwoOut (j : Fin Q.omitted.length) (b : Fin (two (F := F) (κ := κ))) : Fin Q.width :=
  batchOutputWire (Fin.natAdd Q.easy.length j) b

def wordWires : List (Fin Q.width) :=
  (List.finRange 3).flatMap (List.ofFn ∘ Q.c0Out) ++
    (List.finRange u).flatMap (List.ofFn ∘ Q.firstOut) ++
    (List.finRange 2).flatMap (fun i => (List.finRange Q.easy.length).flatMap (List.ofFn ∘ Q.y0LeftOut i)) ++
    (List.finRange u).flatMap (fun j => (List.finRange 2).flatMap (List.ofFn ∘ Q.y0RightOut j)) ++
    (List.finRange Q.easy.length).flatMap (List.ofFn ∘ Q.y2Out)

theorem rawSteps_network (N : Network m n) :
    (Q.network N).rawSteps = N.rawSteps ++
      (List.ofFn fun j => (Q.y1Jobs j).raw) ++
      (List.ofFn fun i => (Q.oneJobs i).raw) ++
      (List.ofFn fun i => (Q.twoJobs i).raw) := by
  unfold network oneNetwork y1Network
  rw [rawSteps_batch, rawSteps_batch, rawSteps_batch]

theorem registers_fromInput (N : Network m n) (x : def_bits m) (i : Fin n) :
    (Q.network N).registers x (Q.fromInput i) = N.registers x i := by
  unfold network oneNetwork y1Network
  simp only [registers_batchInput]

end Input

end Obfuscation.FE1.PublicWorkNetwork.Quadratic

end
