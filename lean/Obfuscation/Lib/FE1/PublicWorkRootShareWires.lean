module

public import Obfuscation.Lib.FE1.PublicWorkLevelProductUniform
public import Obfuscation.Lib.FE1.PublicWorkInputShares
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: Lean and Mathlib's finite product equivalence and list indexing
laws, and cslib-frontier's polynomial-time list map and natural arithmetic.
Checks the uniform list of root share wire addresses, including the last share
computed by the parity batch.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

def rawInputShareWires (C : Configuration) (I : Instance) (completedStart : ℕ) : List ℕ :=
  (List.range (C.shares I * C.extendedWidth I)).map fun j =>
    let s := j / C.extendedWidth I
    let i := j % C.extendedWidth I
    if s < C.sharingIndex I then I.messageWidth + (C.padBits I + s * C.extendedWidth I + i)
    else completedStart + i

theorem rawInputShareWires_eq {n m tapeWidth : ℕ} (A : ProductInput C I m)
    (fit : C.encryptionPrefixWidth I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) (hBase : ∀ i, (base i).val = i.val)
    (hShare : ∀ s i, (A.share s i).val = (inputShareWire fit base s i).val) :
    rawInputShareWires C I n = A.rawShareWires := by
  unfold rawInputShareWires ProductInput.rawShareWires
  have hRange (k : ℕ) : List.range k = List.ofFn (fun j : Fin k => j.val) := by
    apply List.ext_getElem <;> simp
  rw [hRange, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  rw [hShare, inputShareWire_val fit base hBase]
  rfl

theorem computable_rawInputShareWires {α : Type} {enc : α ↪ List Bool}
    {shape : α → Shape} {start : α → ℕ} (C : Configuration)
    (hShape : ComputableInPolyTime shape enc shapeEncoding)
    (hStart : ComputableInPolyTime start enc encNat) :
    ComputableInPolyTime (fun a => rawInputShareWires C (instanceOfShape (shape a)) (start a))
      enc (encList encNat) := by
  let outer := fst enc encUnary
  let j := snd enc encUnary
  have hS := (computable_shares C).comp hShape
  have hW := (computable_extendedWidth C).comp hShape
  have hDiv := unary_div' j (hW.comp outer)
  have hMod := unary_mod' j (hW.comp outer)
  have hPad := (computable_padBits C).comp (hShape.comp outer)
  have hLimit := (computable_sharingIndex C).comp (hShape.comp outer)
  have hMessage := (hShape.comp outer).snd'.fst'
  have hF := unary_to_binary.comp (unary_add' hMessage
    (unary_add' (unary_add' hPad (unary_mul' hDiv (hW.comp outer))) hMod))
  have hL := binary_add' (hStart.comp outer) (unary_to_binary.comp hMod)
  exact mapWithInput (range.comp (unary_mul' hS hW)) (ite_decide (unary_lt' hDiv hLimit) hF hL)

end Obfuscation.FE1.PublicWorkNetwork

end
