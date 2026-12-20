module

public import Obfuscation.Defs.FE1.PublicPlan

/-!
Provenance: new-here — `def:instruction-list`.

Instructions give bounded products for each base entry other than a private
sum. The bit of the global split in a root block is specified by its public
block index. The positions of extras, columns, omissions and draws are
serialized using public ordinals. At each level the omissions are distinct,
and each selector uses its forest node's matching cap, grid and matching
counts and omission order. The selector draws tile the range after
the six row words through the next row start, or the end of the tape at
the last level. The offsets for appended first-list entries, second-list
entries and columns are prefix sums in the same selector order. The compiler
uses the root-specific addresses fixed by six padded reads. The instructions
allocate draws for the written masked shares.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

def PublicPlan.InstructionsCorrect {C : Configuration} {I : Instance} (P : PublicPlan C I) : Prop :=
  let D := P.descent
  let ins := P.instructions
  let F := C.pairing
  let κ := C.groupIndex I
  let ellP := C.scalarTapeWidth I
  let literals := rootLiterals (C.gridLog I) ellP (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  let limit := 4 * (C.levels + 1) ^ 2
  ins.prefixWidth = C.encryptionPrefixWidth I ∧
  (∀ t : Fin C.levels,
    let level := ins.levels t
    let drawStart := level.rowStart + 6 * ellP
    let drawEnd := if ht : t.val + 1 < C.levels then (ins.levels ⟨t.val + 1, ht⟩).rowStart
      else ins.tapeWidth F κ ellP
    level.first.size = D.rawFirstCount t.val ∧ level.second.size = D.rawSecondCount t.val ∧
    (∀ product ∈ level.first.toList, product.pointers.length ≤ limit) ∧
    (∀ product, some product ∈ level.second.toList → product.pointers.length ≤ limit) ∧
    (∀ j : Fin (D.rawSecondCount t.val),
      ins.isOmitted t j.val = DescentPlan.omissionKey (D.secondKey t.val j)) ∧
    (∀ j, ins.isOmitted t j =
      level.selectors.any (fun S => S.omissions.contains j)) ∧
    (∀ S ∈ level.selectors,
      S.omissions.size = S.triples ∧ drawStart ≤ S.tapeStart ∧
      S.tapeStart + S.drawWidth F κ ellP ≤ ins.tapeWidth F κ ellP) ∧
    (∀ i : Fin level.selectors.length,
      let S := level.selectors.get i
      let before := level.selectors.take i.val
      S.tapeStart = drawStart + (before.map fun p => p.drawWidth F κ ellP).sum ∧
      S.firstStart = D.rawFirstCount (t.val + 1) + (before.map fun p => p.leftCount F κ).sum ∧
      S.secondStart = D.rawSecondCount (t.val + 1) + (before.map fun p => p.rightCount F κ).sum ∧
      S.columnStart = (before.map fun p => p.outputCount F κ).sum) ∧
    drawStart + (level.selectors.map fun p => p.drawWidth F κ ellP).sum = drawEnd ∧
    (level.selectors.flatMap fun S => S.omissions.toList).Nodup ∧
    (∀ S ∈ level.selectors, ∃ node ∈ D.selectionNodes t.val,
      S.node = node.1.val ∧
      S.matchingCap = D.schedule.r (C.matrixSide I) node.2 ∧
      S.grids = (D.grids node).length ∧ S.matchings = (D.matchings node).length ∧
      S.omissions = D.nodeOmissions t.val node)) ∧
  (∀ read : BitPointer → Bool,
    let arrays := DescentPlan.probeArrays literals read
    let forest := D.numericalForest (D.probeWeights read) arrays
    ∀ t : Fin C.levels,
      let level := ins.levels t
      (∀ j : Fin (D.rawFirstCount t.val),
        D.numericalFirst forest t.val j =
          if (level.first[j.val]?.getD ⟨false, []⟩).value read then 1 else 0) ∧
      (∀ j : Fin (D.rawSecondCount t.val), ins.isOmitted t j.val = false →
        D.numericalSecond arrays forest t.val false j =
          if ((level.second[j.val]?.join).getD ⟨false, []⟩).value read then 1 else 0)) ∧
  (∀ t : Fin C.levels,
    let start := (ins.levels t).rowStart
    start = ins.prefixWidth + ∑ s : Fin C.levels,
      if s < t then 6 * ellP + (((ins.levels s).selectors.map fun S => S.drawWidth F κ ellP).sum)
      else 0)

end Obfuscation.FE1

namespace Obfuscation.Statements

open FE1

/-- `def:instruction-list` specifies the public products, slots and tape offsets. -/
def def_instruction_list : Prop :=
  ∀ (C : Configuration) (I : Instance), C.Valid → C.ValidInstance I →
    ∀ (hk : 0 < C.levels) (wirings : C.CompiledWirings I),
      let plan := publicPlan C I (C.rows I wirings) hk
      plan.InstructionsCorrect ∧
        ∀ block : Fin (C.rootBlocks I),
          if block.val = 0 then rootInputPointer (C.shares I) (C.extendedWidth I) block.val = none
          else ∃ p : Fin (C.shares I) × Fin (C.extendedWidth I),
            rootInputPointer (C.shares I) (C.extendedWidth I) block.val = some p ∧
            block.val = 1 + p.1.val * C.extendedWidth I + p.2.val

end Obfuscation.Statements

end
