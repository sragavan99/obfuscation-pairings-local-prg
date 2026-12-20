module

public import Obfuscation.Lib.FE1.TerminalMonomialWords
public import Obfuscation.Lib.FE1.TerminalSymbolicForest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `ComputableInPolyTime.listGetDWithInput`,
`mapWithInput`, `filterWithInput`, `optionElimWithInput`, and unary arithmetic.
Checks extraction of each first- and second-list bit product from its live
symbolic state and emits factors in the frozen candidate order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalLiteralQuery (A : Type) := A × ℕ × ℕ × ℕ × ℕ
abbrev TerminalLiteralQueryEncoding {A : Type} (enc : A ↪ List Bool) := encProd enc
  (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

/-- The root and round of a level member, with its live symbolic state. -/
abbrev TerminalProductMember := (ℕ × ℕ) × TerminalRawState
abbrev TerminalProductMemberEncoding := encProd (encProd encUnary encUnary) TerminalRawStateEncoding

def TerminalSymbolicNode.rawProductMember {k M m roots n : ℕ} {D : DescentPlan k M m roots n}
    (S : TerminalSymbolicNode D) : TerminalProductMember :=
  ((S.address.root.val, S.round.val), terminalRawState S.state)

abbrev TerminalFactorsInput (A : Type) := (A × TerminalAddressTable) × ℕ × ℕ × ℕ × ℕ
abbrev TerminalFactorsInputEncoding {A : Type} (enc : A ↪ List Bool) :=
  TerminalLiteralQueryEncoding (encProd enc TerminalAddressTableEncoding)

/-- A virtual array address looked up by root, round and row. -/
def terminalProductAddress (addr : TerminalAddressTable) (root round row : ℕ) : ℕ :=
  ((addr.getD root []).getD round []).getD row 0

private theorem terminalProductAddress_polyTime :
    ComputableInPolyTime (fun p : TerminalAddressTable × ℕ × ℕ × ℕ => terminalProductAddress p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd TerminalAddressTableEncoding (encProd encUnary (encProd encUnary encUnary))) encUnary := by
  let h := id' (encIn := encProd TerminalAddressTableEncoding (encProd encUnary (encProd encUnary encUnary)))
  have root := listGetDWithInput h.fst' h.snd'.fst' []
  have round := listGetDWithInput root h.snd'.snd'.fst' []
  exact listGetDWithInput round h.snd'.snd'.snd' 0

/-- The literal factors of a column from its current round through the last round. -/
def terminalRowFactors {A : Type} (levels : ℕ) (literal : TerminalLiteralQuery A → RawPointer)
    (p : TerminalFactorsInput A) : List RawPointer :=
  (List.range (levels - p.2.2.1)).map fun i =>
    let round := p.2.2.1 + i
    literal (p.1.1, p.2.1, round, terminalProductAddress p.1.2 p.2.1 round p.2.2.2.1, p.2.2.2.2)

theorem terminalRowFactors_polyTime {A : Type} {enc : A ↪ List Bool} (levels : ℕ)
    {literal : TerminalLiteralQuery A → RawPointer}
    (hLiteral : ComputableInPolyTime literal (TerminalLiteralQueryEncoding enc) rawPointerEncoding) :
    ComputableInPolyTime (terminalRowFactors levels literal) (TerminalFactorsInputEncoding enc) (encList rawPointerEncoding) := by
  let input := TerminalFactorsInputEncoding enc
  let p := id' (encIn := input)
  let old := fst input encUnary
  let round := unary_add' old.snd'.snd'.fst' (snd input encUnary)
  let addr := terminalProductAddress_polyTime.comp
    (old.fst'.snd'.prod (old.snd'.fst'.prod (round.prod old.snd'.snd'.snd'.fst')))
  let query := old.fst'.fst'.prod (old.snd'.fst'.prod (round.prod (addr.prod old.snd'.snd'.snd'.snd')))
  let indexes := range.comp (unary_sub.comp ((const levels).prod p.snd'.snd'.fst'))
  exact mapWithInput indexes (hLiteral.comp query)

abbrev TerminalProductInput (A : Type) := A × TerminalAddressTable × List TerminalProductMember × TerminalKey
abbrev TerminalProductInputEncoding {A : Type} (enc : A ↪ List Bool) := encProd enc
  (encProd TerminalAddressTableEncoding (encProd (encList TerminalProductMemberEncoding) TerminalKeyEncoding))

def terminalProductMember {A : Type} (p : TerminalProductInput A) : TerminalProductMember :=
  p.2.2.1.getD (p.2.2.2.getD 0 0) ((0, 0), [])

private theorem terminalProductMember_polyTime {A : Type} {enc : A ↪ List Bool} :
    ComputableInPolyTime terminalProductMember (TerminalProductInputEncoding enc) TerminalProductMemberEncoding := by
  let h := id' (encIn := TerminalProductInputEncoding enc)
  exact listGetDWithInput h.snd'.snd'.fst' (listGetDWithInput h.snd'.snd'.snd' (const 0) 0) ((0, 0), [])

def terminalFirstTerm {A : Type} (literal : TerminalLiteralQuery A → RawPointer)
    (p : TerminalProductInput A) : TerminalRawMonomial :=
  let key := p.2.2.2
  let member := terminalProductMember p
  if key.getD 1 0 = 0 then some [] else
    let col := terminalRawColumn (member.2, key.getD 2 0, key.getD 3 0, key.getD 4 0)
    terminalRawMonomialMul (some [literal (p.1, member.1.1, member.1.2, key.getD 5 0, col.1)]) col.2

theorem terminalFirstTerm_polyTime {A : Type} {enc : A ↪ List Bool} {literal : TerminalLiteralQuery A → RawPointer}
    (hLiteral : ComputableInPolyTime literal (TerminalLiteralQueryEncoding enc) rawPointerEncoding) :
    ComputableInPolyTime (terminalFirstTerm literal) (TerminalProductInputEncoding enc) TerminalRawMonomialEncoding := by
  let h := id' (encIn := TerminalProductInputEncoding enc)
  let member := terminalProductMember_polyTime (enc := enc)
  let key (i : ℕ) := listGetDWithInput h.snd'.snd'.snd' (const i) 0
  let col := terminalRawColumn_polyTime.comp (member.snd'.prod ((key 2).prod ((key 3).prod (key 4))))
  let lit := hLiteral.comp (h.fst'.prod (member.fst'.fst'.prod (member.fst'.snd'.prod ((key 5).prod col.fst'))))
  let single := (optionSome (encList rawPointerEncoding)).comp (cons' lit (const []))
  let prod := terminalRawMonomialMul_polyTime.comp (single.prod col.snd')
  apply ((decide_eq' (key 1) (const 0)).ite (const (some [])) prod).of_enc_eq
  intro p
  simp only [terminalFirstTerm, decide_eq_true_eq, Function.comp_def]

def terminalSecondEasyTerm {A : Type} (levels : ℕ) (literal : TerminalLiteralQuery A → RawPointer)
    (p : TerminalProductInput A) : TerminalRawMonomial :=
  let key := p.2.2.2
  let member := terminalProductMember p
  let history := key.getD 2 0
  let bucket := key.getD 3 0
  let row := key.getD 4 0
  let mult := terminalRawMultiplier (member.2, history, bucket, row)
  if key.getD 1 0 = 0 then
    if key.length ≤ 2 then some [] else mult
  else
    let col := terminalRawColumn (member.2, history, bucket, key.getD 5 0)
    let rest := terminalRowFactors levels literal ((p.1, p.2.1), member.1.1, member.1.2, row, col.1)
    terminalRawMonomialMul mult (terminalRawMonomialMul col.2 (some rest))

theorem terminalSecondEasyTerm_polyTime {A : Type} {enc : A ↪ List Bool} (levels : ℕ)
    {literal : TerminalLiteralQuery A → RawPointer}
    (hLiteral : ComputableInPolyTime literal (TerminalLiteralQueryEncoding enc) rawPointerEncoding) :
    ComputableInPolyTime (terminalSecondEasyTerm levels literal) (TerminalProductInputEncoding enc) TerminalRawMonomialEncoding := by
  let h := id' (encIn := TerminalProductInputEncoding enc)
  let member := terminalProductMember_polyTime (enc := enc)
  let key (i : ℕ) := listGetDWithInput h.snd'.snd'.snd' (const i) 0
  let sub := (key 2).prod ((key 3).prod (key 4))
  let mult := terminalRawMultiplier_polyTime.comp (member.snd'.prod sub)
  let col := terminalRawColumn_polyTime.comp (member.snd'.prod ((key 2).prod ((key 3).prod (key 5))))
  let factors := (terminalRowFactors_polyTime levels hLiteral).comp
    ((h.fst'.prod h.snd'.fst').prod (member.fst'.fst'.prod (member.fst'.snd'.prod ((key 4).prod col.fst'))))
  let rest := (optionSome (encList rawPointerEncoding)).comp factors
  let second := terminalRawMonomialMul_polyTime.comp (mult.prod (terminalRawMonomialMul_polyTime.comp (col.snd'.prod rest)))
  let length := (length_list encUnary).comp h.snd'.snd'.snd'
  let constant := (unary_le.comp (length.prod (const 2))).ite (const (some [])) mult
  apply ((decide_eq' (key 1) (const 0)).ite constant second).of_enc_eq
  intro p
  simp only [terminalSecondEasyTerm, decide_eq_true_eq, Function.comp_def]

def terminalCanonicalProduct (candidates : List RawPointer) (term : TerminalRawMonomial) : RawProduct :=
  term.elim (false, []) (fun factors => (true, candidates.filter (fun bit => decide (bit ∈ factors))))

theorem terminalCanonicalProduct_polyTime :
    ComputableInPolyTime (fun p : List RawPointer × TerminalRawMonomial => terminalCanonicalProduct p.1 p.2)
      (encProd (encList rawPointerEncoding) TerminalRawMonomialEncoding) rawProductEncoding := by
  let input := encProd (encList rawPointerEncoding) TerminalRawMonomialEncoding
  let terms := encList rawPointerEncoding
  let h := fst input terms
  let env := encProd input terms
  let p := fst env rawPointerEncoding
  let bit := snd env rawPointerEncoding
  have idx : ComputableInPolyTime (fun x : ((List RawPointer × TerminalRawMonomial) × List RawPointer) × RawPointer =>
      terminalIndexOf x.1.2 x.2) (encProd env rawPointerEncoding) encUnary := idxOfWithInput p.snd' bit
  have len := (length_list rawPointerEncoding).comp p.snd'
  have has : ComputableInPolyTime (fun x : ((List RawPointer × TerminalRawMonomial) × List RawPointer) × RawPointer =>
      decide (x.2 ∈ x.1.2)) (encProd env rawPointerEncoding) encBool := by
    apply (unary_lt' idx len).of_enc_eq
    intro x
    simp only [Function.comp_def, terminalIndexOf_eq, List.idxOf_lt_length_iff]
  have select := filterWithInput (test := fun (x : (List RawPointer × TerminalRawMonomial) × List RawPointer) bit =>
    decide (bit ∈ x.2)) h.fst' has
  exact optionElimWithInput (snd (encList rawPointerEncoding) TerminalRawMonomialEncoding)
    (const (false, [])) ((const true).prod select)

abbrev TerminalProductBatch (A : Type) :=
  (A × TerminalAddressTable × List TerminalProductMember × List RawPointer) × List TerminalKey × List TerminalKey
abbrev TerminalProductBatchEncoding {A : Type} (enc : A ↪ List Bool) :=
  encProd (encProd enc (encProd TerminalAddressTableEncoding
    (encProd (encList TerminalProductMemberEncoding) (encList rawPointerEncoding))))
    (encProd (encList TerminalKeyEncoding) (encList TerminalKeyEncoding))
abbrev TerminalProductListsEncoding := encProd (encList rawProductEncoding)
  (encList (encSilentOption rawProductEncoding))

def terminalExtractProducts {A : Type} (levels : ℕ) (literal : TerminalLiteralQuery A → RawPointer)
    (p : TerminalProductBatch A) : List RawProduct × List (Option RawProduct) :=
  let (literals, addr, members, candidates) := p.1
  (p.2.1.map fun key => terminalCanonicalProduct candidates (terminalFirstTerm literal (literals, addr, members, key)),
    p.2.2.map fun key => if key.getD 1 0 = 2 then none
      else some (terminalCanonicalProduct candidates (terminalSecondEasyTerm levels literal (literals, addr, members, key))))

theorem terminalExtractProducts_polyTime {A : Type} {enc : A ↪ List Bool} (levels : ℕ)
    {literal : TerminalLiteralQuery A → RawPointer}
    (hLiteral : ComputableInPolyTime literal (TerminalLiteralQueryEncoding enc) rawPointerEncoding) :
    ComputableInPolyTime (terminalExtractProducts levels literal) (TerminalProductBatchEncoding enc)
      TerminalProductListsEncoding := by
  let input := TerminalProductBatchEncoding enc
  let p := id' (encIn := input)
  let key := snd input TerminalKeyEncoding
  let h := fst input TerminalKeyEncoding
  let fields := h.fst'
  let query := fields.fst'.prod (fields.snd'.fst'.prod (fields.snd'.snd'.fst'.prod key))
  let candidates := fields.snd'.snd'.snd'
  let first := terminalCanonicalProduct_polyTime.comp (candidates.prod ((terminalFirstTerm_polyTime hLiteral).comp query))
  let second := terminalCanonicalProduct_polyTime.comp (candidates.prod ((terminalSecondEasyTerm_polyTime levels hLiteral).comp query))
  let omitted := decide_eq' (listGetDWithInput key (const 1) 0) (const 2)
  have choose : ComputableInPolyTime (fun p : TerminalProductBatch A × TerminalKey =>
      if p.2.getD 1 0 = 2 then none else some (terminalCanonicalProduct p.1.1.2.2.2
        (terminalSecondEasyTerm levels literal (p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.2))))
      (encProd input TerminalKeyEncoding) (encSilentOption rawProductEncoding) := by
    apply (omitted.ite (const none) ((optionSome rawProductEncoding).comp second)).of_enc_eq
    intro q
    simp only [decide_eq_true_eq, Function.comp_def]
  exact (mapWithInput p.snd'.fst' first).prod (mapWithInput p.snd'.snd' choose)

end Obfuscation.FE1

end
