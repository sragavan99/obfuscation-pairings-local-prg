module

public import Obfuscation.Defs.FE1.PublicChoices
public import Obfuscation.Defs.FE1.SchemeWords
public import Obfuscation.Defs.FE1.Groups
public import Obfuscation.Lib.Univ.ProgramCode

/-!
Provenance: new-here — `def:fe-scheme`, `def:instruction-list`, `lem:lengths` and `lem:pattern-forms`.

Setup reads one tape for each index and one for each group before assigning
the bounded field words for the quadratic instances. The compiled index
wirings fix the public shape. The selected routing layout uses the fixed
dummy normal form at requested arity zero. It fixes the cell formulas,
connector sharing and root columns. Joint issuance uses the project's
bounded circuit input encoding, the quadratic setup and key
generation, and the native public and functional key words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits

def Configuration.groupTapeWidth (C : Configuration) (I : Instance) : ℕ :=
  (C.implementation.setupCircuit (C.groupIndex I)).coins

def Configuration.setupPrefixWidth (C : Configuration) (I : Instance) : ℕ :=
  C.indexTapeWidth I + C.levels * C.groupTapeWidth I

structure SetupPlan (C : Configuration) (I : Instance) (o : ℕ) where
  hk : 0 < C.levels
  wirings : C.CompiledWirings I
  plan : PublicPlan C I
  layout : Routing.Layout (C.gridLog I) I.messageWidth (routedArity o)
  sharing : PublicPlan.SharingData (C := C) (I := I)
  groups : Fin C.levels → C.pairing.Desc (C.groupIndex I)

def prepareSetupFromPublic (C : Configuration) (I : Instance) (o : ℕ)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (hk : 0 < C.levels)
    (wirings : C.CompiledWirings I) (groups : Fin C.levels → C.pairing.Desc (C.groupIndex I)) :
    Option (SetupPlan C I o) := do
  let layout ← selectedLayout (C.gridLog I) f.val
  let sharing ← sharingForLayout (C.formulaBound I) layout
  pure ⟨hk, wirings, publicPlan C I (C.rows I wirings) hk, layout, sharing, groups⟩

def prepareSetup (C : Configuration) (I : Instance) (o : ℕ) (functionWord tape : List Bool) :
    Option (SetupPlan C I o) := do
  let code ← Universal.readProgramCode functionWord
  let f : def_circuit I.messageWidth o ← Circuit.ofCode I.messageWidth o code
  if fits : circuitSize f ≤ I.functionCap then
    if hk : 0 < C.levels then
      let wirings ← C.wiringsFromIndexTape I (tapeWord (C.indexTapeWidth I) 0 tape)
      let groups := groupsOnTape C.implementation C.levels (C.groupIndex I) fun t =>
        tapeWord (C.groupTapeWidth I) (C.indexTapeWidth I + t.val * C.groupTapeWidth I) tape
      prepareSetupFromPublic C I o ⟨f, fits⟩ hk wirings groups
    else none
  else none

def PublicPlan.quadScalarCount {C : Configuration} {I : Instance} (P : PublicPlan C I)
    (t : Fin C.levels) : ℕ :=
  let u := P.firstWidth t
  let v := P.secondWidth t
  6 + 2 * u + 2 * v + 3 * (2 * v + 2 * u)

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

abbrev quadScalarCount := S.plan.quadScalarCount

def levelTapeWidth (t : Fin C.levels) : ℕ := S.quadScalarCount t * C.scalarTapeWidth I

def tailWidth : ℕ := ∑ t : Fin C.levels, S.levelTapeWidth t

def levelTapeStart (t : Fin C.levels) : ℕ :=
  ∑ s : Fin C.levels, if s < t then S.levelTapeWidth s else 0

def setupTape (t : Fin C.levels) (tail : List Bool) :
    QuadSetupTape (C.pairing.Scalar (C.groupIndex I) (S.groups t))
      (S.plan.firstWidth t) (S.plan.secondWidth t) :=
  let u := S.plan.firstWidth t
  let v := S.plan.secondWidth t
  let ellP := C.scalarTapeWidth I
  let start := S.levelTapeStart t
  let draw := fun n => modPDraw (tapeWord ellP (start + n * ellP) tail)
  { a₀ := fun i j => draw (i.val * 3 + j.val)
    a₁ := fun i j => draw (6 + i.val * u + j.val)
    a₂ := fun i j => draw (6 + 2 * u + i.val * v + j.val)
    w₀ := fun i j => draw (6 + 2 * u + 2 * v + i.val * (2 * v + 2 * u) +
      (quadStackIndexEquiv u v j).val) }

def quadMaster (t : Fin C.levels) (tail : List Bool) :
    QuadMasterKey C.pairing (C.groupIndex I) (S.groups t) (S.plan.firstWidth t) (S.plan.secondWidth t) :=
  (def_quad_scheme C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t))
    |>.setupOnTape (S.groups t) (S.setupTape t tail)

def issue (tail : List Bool) : FunctionalKey C I o :=
  let F := C.pairing
  let κ := C.groupIndex I
  let master := fun (t : Fin C.levels) => S.quadMaster t tail
  { publicKey := ⟨S.wirings, S.plan.instructions, fun t => quadEncodePublicKey (master t).publicKey⟩
    layout := S.layout
    keys := fun t =>
      let quad := def_quad_scheme F κ (S.plan.firstWidth t) (S.plan.secondWidth t)
      encodeGroupMatrix F κ .two (S.groups t) fun col =>
        quad.key (master t) fun ij => S.plan.coefficient (C.rows I S.wirings) S.sharing t col ij }

end SetupPlan

def setup (C : Configuration) (I : Instance) (o : ℕ) (functionWord tape : List Bool) :
    List Bool × List Bool :=
  ((prepareSetup C I o functionWord tape).map fun P =>
    let key := P.issue (tape.drop (C.setupPrefixWidth I))
    (key.publicKey.word, key.word)).getD ([], [])

end Obfuscation.FE1

end
