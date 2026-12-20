module

public import Obfuscation.Statements.def_fe_scheme
public import Obfuscation.Statements.def_instruction_list
public import Obfuscation.Statements.thm_fe_correct
public import Obfuscation.Statements.lem_dims

/-!
Provenance: new-here — `def:instruction-list`, `def:fe-scheme`, `thm:fe-correct` and `lem:dims`.

The instruction check distinguishes a zero entry, an omission, and an
out-of-range index. The root pointer fixture checks the constant block and
the endpoints of two successive shares. The correctness and dimensions
checks project the dimensions, successful typed stages and correctness from
the statements, with one output in the scheme fixture.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

private def checkedLevels : InstructionList 2 :=
  ⟨fun t => if t.val = 0 then
    ⟨#[⟨true, []⟩], #[some ⟨false, []⟩, none, some ⟨true, []⟩], 9, []⟩
  else ⟨#[], #[], 27, []⟩, 9⟩

example :
    let decoded := (InstructionList.read 2 checkedLevels.word).map Prod.fst
    (decoded.map fun ins =>
      ((ins.isOmitted 0 0, ins.isOmitted 0 1, ins.isOmitted 0 2, ins.isOmitted 0 3),
        (ins.levels 1).rowStart)) = some ((false, true, false, false), 27) := by
  decide

example :
    rootInputPointer 2 3 0 = none ∧ rootInputPointer 2 3 3 = some (0, 2) ∧
    rootInputPointer 2 3 4 = some (1, 0) ∧ rootInputPointer 2 3 7 = none := by
  decide

private def requiredSeed : BitPointer := .seed 0 0 1 2 false
private def requiredWeight : BitPointer := .gridWeight 0 3 2 1
private def unusedSeed : BitPointer := .seed 0 1 0 3 true

example :
    let probed := DescentPlan.listProducts (n := 1) [requiredSeed, unusedSeed, requiredWeight]
      (fun read _ => if read requiredSeed && read requiredWeight then 1 else 0)
    let instruction := probed[0]?.getD ⟨false, []⟩
    instruction.pointers = [requiredSeed, requiredWeight] ∧
    instruction.value (fun p => decide (p ≠ requiredWeight)) = false := by
  decide

example (h : Statements.def_instruction_list) (C : Configuration) (I : Instance)
    (hC : C.Valid) (hI : C.ValidInstance I) (hk : 0 < C.levels) (w : C.CompiledWirings I)
    (t : Fin C.levels) :
    let ins := (publicPlan C I (C.rows I w) hk).instructions
    ∀ product, some product ∈ (ins.levels t).second.toList →
      product.pointers.length ≤ 4 * (C.levels + 1) ^ 2 := by
  exact ((h C I hC hI hk w).1.2.1 t).2.2.2.1

/-- The selector offsets and the empty or nonempty tape endpoint at each level. -/
example (h : Statements.def_instruction_list) (C : Configuration) (I : Instance)
    (hC : C.Valid) (hI : C.ValidInstance I) (hk : 0 < C.levels) (w : C.CompiledWirings I)
    (t : Fin C.levels) :
    let plan := publicPlan C I (C.rows I w) hk
    let ins := plan.instructions
    let F := C.pairing
    let κ := C.groupIndex I
    let ellP := C.scalarTapeWidth I
    let level := ins.levels t
    let start := level.rowStart + 6 * ellP
    let ending := if next : t.val + 1 < C.levels then (ins.levels ⟨t.val + 1, next⟩).rowStart
      else ins.tapeWidth F κ ellP
    (∀ i : Fin level.selectors.length,
      let node := level.selectors.get i
      let preceding := level.selectors.take i.val
      node.tapeStart = start + (preceding.map fun p => p.drawWidth F κ ellP).sum ∧
      node.firstStart = plan.descent.rawFirstCount (t.val + 1) + (preceding.map fun p => p.leftCount F κ).sum ∧
      node.secondStart = plan.descent.rawSecondCount (t.val + 1) + (preceding.map fun p => p.rightCount F κ).sum ∧
      node.columnStart = (preceding.map fun p => p.outputCount F κ).sum) ∧
    start + (level.selectors.map fun p => p.drawWidth F κ ellP).sum = ending := by
  obtain ⟨_, _, _, _, _, _, _, offsets, endpoint, _, _⟩ := (h C I hC hI hk w).1.2.1 t
  exact ⟨offsets, endpoint⟩

/-- The ciphertext coordinates of a level are assigned uniquely, in forest order. -/
example (h : Statements.def_instruction_list) (C : Configuration) (I : Instance)
    (hC : C.Valid) (hI : C.ValidInstance I) (hk : 0 < C.levels) (w : C.CompiledWirings I)
    (t : Fin C.levels) :
    let plan := publicPlan C I (C.rows I w) hk
    let D := plan.descent
    let selectors := (plan.instructions.levels t).selectors
    (selectors.flatMap fun S => S.omissions.toList).Nodup ∧
    ∀ S ∈ selectors, ∃ node ∈ D.selectionNodes t.val,
      S.node = node.1.val ∧ S.matchingCap = D.schedule.r (C.matrixSide I) node.2 ∧
      S.grids = (D.grids node).length ∧ S.matchings = (D.matchings node).length ∧
      S.omissions = D.nodeOmissions t.val node := by
  obtain ⟨_, _, _, _, _, _, _, _, _, omissions⟩ := (h C I hC hI hk w).1.2.1 t
  exact omissions

example (h : Statements.thm_fe_correct) (C : Configuration) (I : Instance)
    (hC : C.Valid) (hI : C.ValidInstance I) {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (j r : List Bool) :
    let (pk, sk) := setup C I o (List.ofFn (def_code f)) j
    decrypt C I o sk (encrypt C I pk x r) = evalCircuit f.val x :=
  h C I hC hI o f x j r

example (dims : Statements.lem_dims) (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance)
    (hI : I.Valid B c C) :
    let Y := I.innerY B c C
    let M := I.matrixWidth B c C
    let nG := I.nativeLength B c C
    let b := stretchDenominator B
    let j := powerDenominator c
    let cap : ℝ := I.functionCap
    let J₀ := 2 / gamma B
    4 * Real.sqrt cap ≤ (M : ℝ) ∧
    (M : ℝ) ≤ (2 : ℝ) ^ (b + 3) * (Y : ℝ) ^ (4 * j * (b + 1)) * Real.sqrt cap ∧
    M ≤ Y ^ C.functionRootDegree ∧
    (nG : ℝ) = (M : ℝ) ^ (1 - alpha B) ∧
    M ≤ SPRG.outputLength nG B.stretch ∧
    (M : ℝ) * nG ≤ (M : ℝ) ^ (2 - gamma B) ∧
    (M : ℝ) ^ (2 - gamma B) ≤
      (2 : ℝ) ^ (2 * b + 6) * (Y : ℝ) ^ (8 * j * (b + 1)) * cap ^ (1 - 1 / J₀) :=
  dims B c C I hI

example (h : Statements.def_fe_scheme) (C : Configuration) (I : Instance)
    (hC : C.Valid) (hI : C.ValidInstance I) (f : BoundedCircuit I.functionCap I.messageWidth 1)
    (j : def_bits (C.setupPrefixWidth I)) :
    C.shares I = I.innerY C.generator C.compression C.constants ^ 5 ∧
    C.matrixSide I = I.matrixWidth C.generator C.compression C.constants ∧
    ∃ S : SetupPlan C I 1,
      prepareSetup C I 1 (List.ofFn (def_code f)) (List.ofFn j) = some S ∧
      selectedLayout (C.gridLog I) f.val = some S.layout ∧
      ∀ tail : def_bits S.tailWidth,
        let key := S.issue (List.ofFn tail)
        let pk := key.publicKey
        setup C I 1 (List.ofFn (def_code f)) (List.ofFn j ++ List.ofFn tail) =
          (pk.word, key.word) ∧
        ∀ (x : def_bits I.messageWidth)
            (r : def_bits (pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I))),
          ∃ E : EncryptionState C I, ∃ same : E.pk = pk,
            encryptionState pk x (List.ofFn r) = some E ∧
            encrypt C I pk.word x (List.ofFn r) = E.ciphertext.word ∧
            ∃ output : def_bits 1,
              decryptKey key (cast (congrArg (fun p : PublicKey C I => Ciphertext C I p.instructions)
                same) E.ciphertext) = some output ∧
              decrypt C I 1 key.word E.ciphertext.word = output := by
  obtain ⟨shares, side, setupWorks⟩ := h C I hC hI
  exact ⟨shares, side, setupWorks 1 f j⟩

example (B : SPRG.Family) : levelCount B = 6 * B.arity := rfl

example (C : Configuration) (I : Instance) :
    C.shares I = I.innerY C.generator C.compression C.constants ^ 5 :=
  I.sharingIndex_succ C.generator C.compression C.constants

end Obfuscation.FE1

end
