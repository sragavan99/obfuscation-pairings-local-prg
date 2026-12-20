module

public import Obfuscation.Defs.FE1.OrderSampling

/-!
Provenance: new-here — `lem:order` and `lem:share-switch`.

The same setup compilation is used with the public index tuple fixed. All
group descriptions retain their ordinary joint law. The terminal kernel
starts from the level-zero powers, then uses the simulated levels and the
scheme's view encoder. An explicit coin law independent of the indices and
slot arrays represents this kernel for the share switch.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}

def orderSetupGivenIndices (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) :
    PMF (Option (SetupPlan C I o)) :=
  (orderDescriptionLaw C I).map fun descriptions =>
    (C.wiringsFromIndices I indices).bind fun wirings =>
      prepareSetupFromPublic C I o f hasRoot wirings descriptions

namespace SetupPlan

variable (S : SetupPlan C I o)

/-- Transmit exactly the native key and surviving ciphertext fields. -/
def orderViewWord (powerB : MatrixBWord C I) (words : S.plan.CompleteLevelWords) : List Bool :=
  let quad := fun t => S.plan.splitCompleteLevel t (words t)
  let publicKey : PublicKey C I := ⟨S.wirings, S.plan.instructions, fun t => (quad t).publicKey⟩
  let key : FunctionalKey C I o := ⟨publicKey, S.layout, fun t => (quad t).keys⟩
  viewWord key powerB fun t =>
    let level := quad t
    let omitted := S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
    (PartialQuadWords.erase (quadSplitCiphertext level.ciphertext) omitted).word

def packOrderView (powerB : MatrixBWord C I) (words : Option S.plan.CompleteLevelWords) : def_bits n :=
  words.elim (fun _ => false) fun complete => Cslib.BitString.ofList n (S.orderViewWord powerB complete)

/-- Run the terminal processing with the root powers provided by either sharing law. -/
def orderTerminalFromPowers (powers : RootPowerView C I (S.groups ⟨0, S.hk⟩)) : BitLaw n :=
  let group := S.groups ⟨0, S.hk⟩
  let powerB := encodeGroupMatrix C.pairing (C.groupIndex I) .two group powers.matrixPower
  (S.plan.simulateOrderFromRoot S.groups (C.rows I S.wirings) S.sharing S.hk powers).map
    (S.packOrderView powerB)

end SetupPlan

/-- Before the share switch the only seed information read here is the public output matrix. -/
def orderTerminalKernel (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (hasRoot : 0 < C.levels) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) : BitLaw n :=
  (orderSetupGivenIndices f hasRoot indices).bind fun ready =>
    ready.elim (PMF.pure fun _ => false) fun S =>
      (orderRootPowerLaw S.sharing (S.groups ⟨0, S.hk⟩) x slots).bind S.orderTerminalFromPowers

def orderTerminalViewGiven (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) : BitLaw n :=
  if fits : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch then
    if tapeFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I then
      (matrixSlotLawGiven (C.nativeGenerator I) fits tapeFits indices none).bind
        (orderTerminalKernel f x hasRoot indices)
    else PMF.pure fun _ => false
  else PMF.pure fun _ => false

/-- A terminal evaluation on fixed public indices and full slot columns, with independent coins. -/
structure OrderTerminal (indexWidth shares types grid viewWidth : ℕ) where
  Coin : Type
  coinLaw : PMF Coin
  view : MatrixIndices shares indexWidth → MatrixSlots shares types grid → Coin → def_bits viewWidth

namespace OrderTerminal

variable {indexWidth shares types grid viewWidth : ℕ}
  (A : OrderTerminal indexWidth shares types grid viewWidth)

def law (indices : MatrixIndices shares indexWidth) (slots : MatrixSlots shares types grid) :
    BitLaw viewWidth :=
  A.coinLaw.map (A.view indices slots)

def afterTest (test : def_circuit viewWidth 1) : ShareTerminal indexWidth shares types grid :=
  ⟨A.Coin, A.coinLaw, fun indices slots coin => evalCircuit test (A.view indices slots coin) 0⟩

end OrderTerminal

end Obfuscation.FE1

end
