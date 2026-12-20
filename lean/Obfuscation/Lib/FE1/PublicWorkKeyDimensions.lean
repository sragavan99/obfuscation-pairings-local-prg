module

public import Obfuscation.Lib.FE1.PublicWorkMachine
public import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import Obfuscation.Lib.FE1.PairingCircuitSpecialization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
Checks the uniform group field widths, root block count, and selector
contributions used when reading the quadratic public key.
Outside Lean: cslib-frontier's unary list encoding, clamped binary conversion,
polynomial-time unary powers and ceiling logarithms, and composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime Bilinear ExpGarbling

/-- The ordered group widths supplied by the uniform pairing implementation. -/
def pairingPublicWidths {F : def_pairing} (_P : Theorem.PairingImplementation F) (κ : ℕ) : List ℕ :=
  [F.descriptionLength κ, F.scalarLength κ, F.elementLength .one κ,
    F.elementLength .two κ, F.elementLength .target κ]

theorem pairingPublicWidths_eq {F : def_pairing} (P : Theorem.PairingImplementation F) (κ : ℕ) :
    pairingPublicWidths P κ = [F.descriptionLength κ, F.scalarLength κ, F.elementLength .one κ,
      F.elementLength .two κ, F.elementLength .target κ] := rfl

theorem computable_pairingPublicWidths {F : def_pairing} (P : Theorem.PairingImplementation F)
    (valid : P.Valid) :
    ComputableInPolyTime (pairingPublicWidths P) encUnary (encList encUnary) := by
  obtain ⟨description, scalar, element⟩ := computable_pairingWidths valid
  exact cons' description (cons' scalar (cons' (element .one)
    (cons' (element .two) (cons' (element .target) (const [])))))

theorem computable_rootBlocks (C : Configuration) :
    ComputableInPolyTime (fun p : Shape => C.rootBlocks (instanceOfShape p)) shapeEncoding encUnary := by
  have hShare := computable_shares C
  have hDraw := computable_drawBits C
  change ComputableInPolyTime (fun p : Shape => C.shares (instanceOfShape p) *
    (p.2.1 + 2 * (6 * 32 * (2 * C.scalarTapeWidth (instanceOfShape p) + 1)) *
      C.scalarTapeWidth (instanceOfShape p)) + 1) shapeEncoding encUnary
  polytime

/-- The selector's digit-weighted enumeration size as read from its public record. -/
def rawSelectorMass (M : ℕ) (S : RawSelector) : ℕ :=
  let count := S.2.length
  min count (S.1.getD 2 0) * min count (S.1.getD 3 0) *
    digitBase (min M (S.1.getD 1 0))

theorem computable_rawSelectorMass :
    ComputableInPolyTime (fun p : ℕ × RawSelector => rawSelectorMass p.1 p.2)
      (encProd encUnary rawSelectorEncoding) encUnary := by
  let out := encProd encUnary rawSelectorEncoding
  have raw := (snd encUnary rawSelectorEncoding).fst'
  have count := (length_list encNat).comp (snd encUnary rawSelectorEncoding).snd'
  have g := binary_min_unary' count (listGetD_binary (encA := encNat) 0 raw (const 2))
  have m := binary_min_unary' count (listGetD_binary (encA := encNat) 0 raw (const 3))
  have r := binary_min_unary' (fst encUnary rawSelectorEncoding) (listGetD_binary (encA := encNat) 0 raw (const 1))
  have d := unary_pow_clog_const (unary_add' r (const 1)) 2 4
  exact unary_mul' (unary_mul' g m) d

theorem rawSelectorMass_eq (M : ℕ) (S : SelectionInstructions)
    (hCap : S.matchingCap ≤ M) (hSize : S.omissions.size = S.triples) (hActive : 0 < S.triples) :
    rawSelectorMass M S.raw = S.triples * S.digitBase := by
  have hg : 1 ≤ S.grids := Nat.pos_of_mul_pos_right hActive
  have hm : 1 ≤ S.matchings := Nat.pos_of_mul_pos_left hActive
  have hGrid : S.grids ≤ S.triples := by
    simpa only [SelectionInstructions.triples, mul_one] using Nat.mul_le_mul_left S.grids hm
  have hMatch : S.matchings ≤ S.triples := by
    simpa only [SelectionInstructions.triples, one_mul] using Nat.mul_le_mul_right S.matchings hg
  simp only [rawSelectorMass, SelectionInstructions.raw, Array.length_toList, hSize,
    List.getD_cons_zero, List.getD_cons_succ, Nat.min_eq_right hCap, Nat.min_eq_right hGrid,
    Nat.min_eq_right hMatch]
  rfl

def rawSelectorCount (factor : ℕ) (M : ℕ) (S : RawSelector) : ℕ :=
  1 + rawSelectorMass M S * factor

theorem computable_rawSelectorCount :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × RawSelector => rawSelectorCount p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) rawSelectorEncoding) encUnary := by
  have input := fst (encProd encUnary encUnary) rawSelectorEncoding
  have mass := computable_rawSelectorMass.comp (input.snd'.prod (snd _ _))
  exact unary_add' (const 1) (unary_mul' mass input.fst')

def rawGroupMatrixLength (elementWidth rows columns : ℕ) : ℕ :=
  rows * columns * elementWidth

def rawQuadPublicKeyLength (description one two u v : ℕ) : ℕ :=
  description + (rawGroupMatrixLength one 2 3 +
    (rawGroupMatrixLength one 2 (2 * v + 2 * u) +
      (rawGroupMatrixLength one 2 u +
        (rawGroupMatrixLength two 2 u + rawGroupMatrixLength two 2 v))))

theorem rawQuadPublicKeyLength_eq (F : def_pairing) (κ u v : ℕ) :
    rawQuadPublicKeyLength (F.descriptionLength κ) (F.elementLength .one κ) (F.elementLength .two κ) u v =
      quadPublicKeyLength F κ u v := rfl

end Obfuscation.FE1.PublicWorkNetwork

end
