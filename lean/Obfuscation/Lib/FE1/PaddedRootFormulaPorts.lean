module

public import Obfuscation.Lib.FE1.PaddedRootAdviceDimensions
public import Obfuscation.Lib.Routing.NetworkTimeEdges
public import Obfuscation.Defs.OpenPower.Formula
import Obfuscation.Lib.OpenPower.FormulaPrinterRequest
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Checks the word machine that prints an OpenPower gate operand from its
numbered predecessor, the scalar row, and the selected port.
Outside Lean: cslib-frontier's binary and unary arithmetic, list search and
bit-list conversion, including `BitString.lsbValue_ofFn`. Mathlib supplies
the numbering equation `finProdFinEquiv_apply_val`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Routing Routing.NetworkTime ExpGarbling OpenPower Turing.MultiTapeTM ComputableInPolyTime

/-- Address bit count, address-space size, and the current address. -/
abbrev RootFormulaAddress := ℕ × ℕ × ℕ

abbrev rootFormulaAddressEncoding : RootFormulaAddress ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

/-- Track number, colour row, label bit, and label width. -/
abbrev RootFormulaBand := ℕ × ℕ × ℕ × ℕ

abbrev rootFormulaBandEncoding : RootFormulaBand ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

abbrev RootFormulaContext := RootFormulaAddress × RootFormulaBand

abbrev rootFormulaContextEncoding : RootFormulaContext ↪ List Bool :=
  encProd rootFormulaAddressEncoding rootFormulaBandEncoding

def rawPredecessorOffset (p : ℕ × ℕ × ℕ) : ℕ :=
  if p.2.1 = p.2.2 then 0
  else ((List.range p.1).find? (fun i => flipAddress i p.2.1 == p.2.2)).elim 0 (· + 1)

private theorem rawPredecessorOffset_polyTime :
    ComputableInPolyTime rawPredecessorOffset (encProd encUnary (encProd encUnary encNat)) encNat := by
  let input := encProd encUnary (encProd encUnary encNat)
  let p := id' (encIn := input)
  let pos := fst input encUnary
  let index := snd input encUnary
  have flipped : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => flipAddress p.2 p.1.2.1)
      (encProd input encUnary) encNat :=
    flipAddress_polyTime.comp (index.prod (unary_to_binary.comp pos.snd'.fst'))
  have found := findWithInput (test := fun p i => flipAddress i p.2.1 == p.2.2)
    (range.comp p.fst') (beq flipped pos.snd'.snd')
  have result := optionElimWithInput (body := fun _ i => i + 1) found (const 0)
    (binary_add' (unary_to_binary.comp index) (const 1))
  refine ((beq (unary_to_binary.comp p.snd'.fst') p.snd'.snd').ite
    (const 0) result).of_enc_eq ?_
  intro p
  simp [rawPredecessorOffset]

private theorem rawPredecessorOffset_eq {q : ℕ} (site target : Site q) :
    rawPredecessorOffset (bM q, site.val, target.val) = (offsetCode (predecessorOffset site target)).val := by
  have enum : List.range (bM q) = (List.finRange (bM q)).map Fin.val := by
    rw [← List.ofFn_eq_map, ofFn_val_eq_range]
  unfold rawPredecessorOffset predecessorOffset
  rw [enum, List.find?_map]
  simp only [Fin.val_inj]
  by_cases equal : site = target
  · simp [equal, offsetCode]
  · have matchBits (i : Fin (bM q)) :
        (flipAddress i.val site.val == target.val) = decide (flipSite i site = target) := by
      simp only [beq_eq_decide, flipAddress, ← Fin.val_inj]
      rfl
    simp only [equal, ite_false, Function.comp_def, matchBits, ← Fin.val_inj]
    cases (List.finRange (bM q)).find? (fun i => decide ((flipSite i site).val = target.val)) <;> rfl

def rawOtherColours (p : ℕ × ℕ × ℕ) : ℕ :=
  ofBits ((List.range 5).map fun i =>
    let port := if i < p.2.2 then i else i + 1
    if port < p.1 then p.2.1.testBit port else false)

private theorem rawOtherColours_polyTime :
    ComputableInPolyTime rawOtherColours (encProd encUnary (encProd encUnary encUnary)) encNat := by
  let input := encProd encUnary (encProd encUnary encUnary)
  let p := fst input encUnary
  let i := snd input encUnary
  have port := (unary_lt' i p.snd'.snd').ite i (unary_add' i (const 1))
  have bit := (unary_lt' port p.fst').ite (binary_testBit (unary_to_binary.comp p.snd'.fst') port) (const false)
  let score (a : ℕ × ℕ × ℕ) (i : ℕ) :=
    let port := if i < a.2.2 then i else i + 1
    if port < a.1 then a.2.1.testBit port else false
  have hScore : ComputableInPolyTime (fun p => score p.1 p.2) (encProd input encUnary) encBool :=
    bit.of_enc_eq (fun p => by simp [score])
  refine (bitsToNat.comp (mapToBitsWithInput (f := score) (const (List.range 5)) hScore)).of_enc_eq ?_
  intro p
  simp [rawOtherColours, score]

private theorem rawOtherColours_eq (arity row : ℕ) (i : Fin arity) :
    rawOtherColours (arity, row, i.val) = (otherColourCode (colourWord arity row) i).val := by
  unfold rawOtherColours otherColourCode colourCode wordVector
  rw [← ofFn_val_eq_range 5, List.map_ofFn]
  simp only [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn]
  change ((BitString.equivFin 5) _).val = (BitString.equivBitVec _).toNat
  rw [BitString.toNat_equivBitVec_eq_equivFin]
  rfl

abbrev RootFormulaPortInput := RootFormulaContext × (ℕ × ℕ) × IncidentData

abbrev rootFormulaPortInputEncoding : RootFormulaPortInput ↪ List Bool :=
  encProd rootFormulaContextEncoding (encProd (encProd encUnary encUnary) encIncident)

def rawRootFormulaPort (p : RootFormulaPortInput) : List ℕ :=
  let address := p.1.1
  let (_, row, bit, labelWidth) := p.1.2
  let (arity, port) := p.2.1
  let edge := p.2.2
  let offset := rawPredecessorOffset (address.1, address.2.2, edge.1 % address.2.1)
  [offset, edge.1 / address.2.1, (row.testBit port).toNat,
    (edge.2 * 32 + rawOtherColours (arity, row, port)) * labelWidth + bit]

theorem computable_rawRootFormulaPort :
    ComputableInPolyTime rawRootFormulaPort rootFormulaPortInputEncoding (encList encNat) := by
  let p := id' (encIn := rootFormulaPortInputEncoding)
  let address := p.fst'.fst'
  let row := p.fst'.snd'.snd'.fst'
  let bit := p.fst'.snd'.snd'.snd'.fst'
  let labelWidth := p.fst'.snd'.snd'.snd'.snd'
  let arity := p.snd'.fst'.fst'
  let port := p.snd'.fst'.snd'
  let edge := p.snd'.snd'
  have sites := unary_to_binary.comp address.snd'.fst'
  have offset := rawPredecessorOffset_polyTime.comp (address.fst'.prod
    (address.snd'.snd'.prod (binary_mod' edge.fst' sites)))
  have inputTrack := binary_div' edge.fst' sites
  have colour := unary_to_binary.comp (bool_toUnary.comp (binary_testBit (unary_to_binary.comp row) port))
  have others := rawOtherColours_polyTime.comp (arity.prod (row.prod port))
  have column := binary_add' (binary_mul' (binary_add' (binary_mul' edge.snd' (const 32)) others)
    (unary_to_binary.comp labelWidth)) (unary_to_binary.comp bit)
  exact cons' offset (cons' inputTrack (cons' colour (cons' column (const []))))

theorem rawRootFormulaPort_eq {q ellP : ℕ} {v : Position q} (g : Gate v)
    (row track : ℕ) (bit : Fin (ellM ellP)) (port : Fin g.arity) :
    rawRootFormulaPort (((bM q, siteCount q, v.site.val), track, row, bit.val, ellM ellP),
      (g.arity, port.val), incidentData (g.input port)) =
      [(offsetCode (predecessorOffset v.site (g.input port).position.site)).val,
        (g.input port).position.track.number.val, (colourWord g.arity row port).toNat,
        (padColumn (g.input port).useIndex (otherColourCode (colourWord g.arity row) port) bit).val] := by
  have sitePos : 0 < siteCount q := Nat.two_pow_pos _
  have hDiv (u : Position q) : u.number.val / siteCount q = u.track.number.val := by
    change (u.track.number.val * siteCount q + u.site.val) / siteCount q = _
    rw [Nat.mul_comm u.track.number.val, Nat.add_comm, Nat.add_mul_div_left _ _ sitePos,
      Nat.div_eq_of_lt u.site.isLt, Nat.zero_add]
  have hMod (u : Position q) : u.number.val % siteCount q = u.site.val := by
    change (u.track.number.val * siteCount q + u.site.val) % siteCount q = _
    rw [Nat.mul_comm u.track.number.val, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.site.isLt]
  simp only [rawRootFormulaPort, incidentData, hDiv, hMod, rawPredecessorOffset_eq, rawOtherColours_eq,
    colourWord, pairingNatWord, padColumn, finProdFinEquiv_apply_val, List.cons.injEq, true_and, and_true]
  change ((g.input port).useIndex.val * 32 + (otherColourCode (colourWord g.arity row) port).val) *
      ellM ellP + bit.val =
    bit.val + ellM ellP * ((otherColourCode (colourWord g.arity row) port).val +
      32 * (g.input port).useIndex.val)
  ring

end Obfuscation.FE1.PublicWorkNetwork

end
