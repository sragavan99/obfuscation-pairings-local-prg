module

public import Obfuscation.Defs.FE1.OrderTerminal
public import Obfuscation.Defs.FE1.Encrypt

/-!
Provenance: new-here — `lem:order` and `def:fe-scheme`.

The exact endpoint runs the native routines with the exact-field tape law.
Only the security analysis computes dense private sums. It uses the
publicly indexed forest and the same seed and weight pointers as Enc.
The honest complete instance adds those sums at the omitted positions.
The current forms, complete inputs and earlier public fields are then
available for the quadratic switch, whose current key and ciphertext
are generated together.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

structure OrderHonestState (S : SetupPlan C I o) where
  setupTail : List Bool
  encryption : EncryptionState C I
  publicKey_eq : encryption.pk = (S.issue setupTail).publicKey

namespace OrderHonestState

variable {S : SetupPlan C I o} (H : OrderHonestState S)

def fieldRows (t : Fin C.levels) : QuadEncTape (C.pairing.Scalar (C.groupIndex I) (S.groups t)) :=
  let r := H.encryption.rows t
  ⟨fun i => (r.r₀ i).val, fun i => (r.r₁ i).val, fun i => (r.r₂ i).val⟩

/-- Dense values supply the omitted coordinates of the second list for the security games. -/
def privateSums (t : Fin C.levels) : Fin (S.plan.secondWidth t) → ℤ :=
  let D := S.plan.descent
  let arrays := rootArrays H.encryption.seeds
  let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
  let sums := D.numericalSecond arrays forest t.val true
  fun j => if h : j.val < D.rawSecondCount t.val then sums ⟨j.val, h⟩ else 0

def quadData (t : Fin C.levels) :
    QuadAuxData (C.pairing.Scalar (C.groupIndex I) (S.groups t))
      (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t) 0 :=
  have same : H.encryption.pk.instructions = S.plan.instructions :=
    congrArg PublicKey.instructions H.publicKey_eq
  let left := H.encryption.firstList t
  let right := H.encryption.secondList t
  let sums := H.privateSums t
  { data := Fin.elim0
    z₁ := fun i => (left (Fin.cast (by rw [same]) i)).val
    z₂ := fun j =>
      match right (Fin.cast (by rw [same]) j) with
      | some z => z.val
      | none => sums j
    forms := S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t }

def completeLevel (t : Fin C.levels) : S.plan.CompleteLevelWord t :=
  let quad := def_quad_scheme C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t)
  let master := S.quadMaster t H.setupTail
  let inputs := H.quadData t
  let ct := quad.encryptOnTape master.publicKey inputs.z₁ inputs.z₂ (H.fieldRows t)
  quadEncodeView master.publicKey (quad.key master ∘ inputs.forms) ct

def selectorTape (old next : Fin C.levels) (node : SelectionInstructions) :
    SelectorCoins C.pairing (C.groupIndex I) (S.groups old) (S.groups next) node.matchingCap
      (Fin node.grids) (Fin node.matchings) :=
  (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape).toCoins
    (S.groups old) (S.groups next)

def selectorData (old next : Fin C.levels) (node : SelectionInstructions) :
    SelectorData C.pairing (C.groupIndex I) node.matchingCap (Fin node.grids) (Fin node.matchings) Unit :=
  let row := H.fieldRows old
  let pk := (S.quadMaster old H.setupTail).publicKey
  let sums := H.privateSums old
  let position := fun pair : node.Omission => node.position pair.1 pair.2
  { old := S.groups old
    earlier := ()
    row := row.r₁
    base := fun pair =>
      if h : position pair < S.plan.secondWidth old then quadOmittedBase pk row ⟨position pair, h⟩
      else ⟨0, fun _ => 0⟩
    sum := fun pair =>
      let sum := if h : position pair < S.plan.secondWidth old then (sums ⟨position pair, h⟩).toNat else 0
      ⟨sum % node.digitBase ^ 2, Nat.mod_lt _ (pow_pos (pow_pos (by decide) _) _)⟩
    masks := (H.selectorTape old next node).masks }

/-- The actual view before using a complete ciphertext in the analysis. -/
def sentView : def_bits n :=
  let key := S.issue H.setupTail
  let ct := H.encryption.ciphertext
  Cslib.BitString.ofList n (viewWord key ct.1 fun t => (ct.2 t).word)

end OrderHonestState

namespace SetupPlan

variable (S : SetupPlan C I o)

def orderState (x : def_bits I.messageWidth) (exact : Bool) : PMF (Option (OrderHonestState S)) :=
  (if exact then S.exactSetupTail else (uniformBits S.tailWidth).map List.ofFn).bind fun tail =>
    let pk := (S.issue tail).publicKey
    let width := S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    (if exact then S.exactEncryptionTape else (uniformBits width).map List.ofFn).map fun tape =>
      (encryptionState pk x tape).map fun enc => ⟨tail, { enc with pk }, rfl⟩

end SetupPlan

def orderWithHonestState (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (exact : Bool) (run : (S : SetupPlan C I o) → OrderHonestState S → BitLaw n) : BitLaw n :=
  (orderSetupGivenIndices f hasRoot indices).bind fun ready =>
    ready.elim (PMF.pure fun _ => false) fun S =>
      (S.orderState x exact).bind fun honesty =>
        honesty.elim (PMF.pure fun _ => false) (run S)

def orderBoundedViewGiven (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) : BitLaw n :=
  orderWithHonestState f x hasRoot indices false fun _ H => PMF.pure H.sentView

def orderExactViewGiven (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) : BitLaw n :=
  orderWithHonestState f x hasRoot indices true fun _ H => PMF.pure H.sentView

end Obfuscation.FE1

end
