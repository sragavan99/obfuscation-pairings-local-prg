module

public import Obfuscation.Lib.CompilerProof.UniformCompilerWords
public import Obfuscation.Lib.CompilerProof.BuildCorrectness
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

private theorem levelOutput_le_max (a : CompilerScale) (p : PublicShape) (i : ℕ) :
    (dimensionsFor a p).levelOutput p.2.2.1 p.2.2.2 i ≤ maxLevelOutput a p := by
  unfold CompilerDimensions.levelOutput maxLevelOutput
  split <;> omega

private theorem sourceWordLimit_level (a : CompilerScale) (p : PublicShape) {i : ℕ}
    (hi : i ≤ p.2.2.1) :
    rawCodeLimit (dimensionsFor a p).S i
      ((dimensionsFor a p).levelOutput p.2.2.1 p.2.2.2 i) ≤ sourceWordLimit a p := by
  unfold sourceWordLimit rawCodeLimit
  have hOut := levelOutput_le_max a p i
  gcongr

private theorem evaluatorWordLimit_level (a : CompilerScale) (p : PublicShape) {i : ℕ}
    (hi : i ≤ p.2.2.1) :
    rawCodeLimit (dimensionsFor a p).outputSize i
      ((dimensionsFor a p).levelOutput p.2.2.1 p.2.2.2 i) ≤ evaluatorWordLimit a p := by
  unfold evaluatorWordLimit rawCodeLimit
  have hOut := levelOutput_le_max a p i
  gcongr

private theorem build_next_eq {d : CompilerDimensions} {n o j : ℕ} (I : Input d n o)
    (hi : j + 2 ≤ n) (C : BoundedCircuit d.S (j + 2) (d.levelOutput n o (j + 2)))
    (r : def_bits (I.coinWidth (j + 2))) (ek : EncryptionKey d I.generator.wiringWidth (j + 2))
    (padded : def_bits d.secretWidth)
    (hIssue : issueLevel I (j + 2) (fun _ => (I.universal (j + 2)).program C) (bitsLeft r) =
      some (ek, padded))
    (hChild : circuitSize ((childCircuit I (j + 1) ek).comapOutputs
      (Fin.cast (lowerOutput_eq d (o := o) (show j + 1 < n by omega)))) ≤ d.S)
    {lower : Chain d n o (j + 1)}
    (hLower : I.build (j + 1) ⟨(childCircuit I (j + 1) ek).comapOutputs
      (Fin.cast (lowerOutput_eq d (o := o) (show j + 1 < n by omega))), hChild⟩ (bitsRight r) =
      some lower) :
    I.build (j + 2) C r = some (.next hi lower padded) := by
  simp only [Input.build, dite_eq_left hi]
  erw [hIssue]
  let child := (childCircuit I (j + 1) ek).comapOutputs
    (Fin.cast (lowerOutput_eq d (o := o) (show j + 1 < n by omega)))
  change (if hk : circuitSize child ≤ d.S then
    (I.build (j + 1) ⟨child, hk⟩ (bitsRight r)).bind (fun c => some (Chain.next hi c padded))
    else none) = some (.next hi lower padded)
  rw [dite_eq_left hChild, hLower]
  rfl

/-- The named compiler uses the same FE descriptions on every non-base level. -/
private theorem feWordsAt_eq (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (res : Statements.CompilerResources a delta E G)
    (printFE : FEParameters → List Bool)
    (hFE : ∀ mu N tau o, 0 < mu → 0 < tau →
      printFE (mu, N, tau, o) = FECircuitDescriptions (E mu N tau o))
    (lambda s n o i : ℕ) (hbase : 2 ≤ i) (hi : i ≤ n) :
    feWordsAt a printFE ((lambda, s, n, o), i) =
      defFEWords ((compilerInput a lambda s n o E G).feAt i) := by
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  have hres := compiler_level_resources a delta E G res lambda s n o i hbase hi
  have hT := (compilerDimensions_circuitCaps a lambda n s o).2.1
  have hmu : 0 < d.mu := Nat.pow_pos (show 0 < d.w from lt_of_lt_of_le (by decide)
    (compiler_width_bounds a lambda s n o).1)
  have hp := hFE d.mu (d.messageWidth i) d.T (d.levelOutput n o i) hmu hT
  change readFEWords d.R d.secretKeyCap
    (printFE (d.mu, d.messageWidth i, d.T, d.levelOutput n o i)) = _
  rw [hp]
  exact readFEWords_eq (I.feAt i) hres.fits.1 hres.fits.2.2.2.1 hres.fits.2.1 hres.jointCoins
    hres.fits.2.2.1

section Agreement

variable (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
  (res : Statements.CompilerResources a delta E G)
  (printFE : FEParameters → List Bool) (printU : UnivParameters → List Bool)
  (printProgram : UnivProgramPrinter)
  (hFE : ∀ mu N tau o, 0 < mu → 0 < tau →
    printFE (mu, N, tau, o) = FECircuitDescriptions (E mu N tau o))
  (hU : ∀ S n o (hS : 0 < S), n + o ≤ S →
    printU (S, n, o) = circuitWord (paddedUniversal S n o hS).evaluator)
  (hProg : ∀ S n o (hS : 0 < S) (C : BoundedCircuit S n o),
    printProgram ((S, n, o), List.ofFn (def_code C)) =
      List.ofFn ((paddedUniversal S n o hS).program C))

include res hFE hU hProg in
set_option maxHeartbeats 900000 in
/-- With only valid words and tapes, the two scans construct exactly the named chain's evaluator. -/
private theorem descent_ascent_eq (lambda s n o : ℕ) {i : ℕ} (hi : i ≤ n)
    (hbase : min i 1 = min n 1) :
    let p : PublicShape := (lambda, s, n, o)
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ (C : BoundedCircuit d.S i (d.levelOutput n o i)) (r : def_bits (I.coinWidth i))
      (tail : List IssuedWord), tail.length + (i - 1) ≤ n →
    ∃ chain, I.build i C r = some chain ∧
      ascent a printFE p
        ((descendingLevels i).foldl
          (descentStep a printFE printU printProgram (p, defGenWords I.generator))
          (circuitWord C.val, List.ofFn r, tail)) =
        tail.foldl (fun prev key => clipCode (evaluatorWordLimit a p)
          (ascentStep a printFE p prev key)) (I.evaluator chain).code := by
  let p : PublicShape := (lambda, s, n, o)
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  dsimp only
  intro C r tail htail
  induction i generalizing tail with
  | zero =>
    let chain : Chain d n o 0 := .zero (evalCircuit C.val Fin.elim0)
    refine ⟨chain, rfl, ?_⟩
    have hLimit : rawCodeLimit d.outputSize 0 (d.levelOutput n o 0) ≤ evaluatorWordLimit a p :=
      evaluatorWordLimit_level a p hi
    have hSize := compiler_evaluator_size a delta E G res lambda s n o hi chain
    change List.foldl _ (clipCode (evaluatorWordLimit a p)
      (baseEvaluatorCode (baseLevel p) (d.levelOutput n o (baseLevel p))
        (projectCodeDecoder.decode (circuitWord C.val)))) tail = _
    have hbase' : baseLevel p = 0 := hbase.symm
    have hCode : baseEvaluatorCode 0 (d.levelOutput n o 0) C.val.code = (I.evaluator chain).code := by
      rw [baseEvaluatorCode, ite_eq_left rfl, Input.evaluator, literal_code]
      rw [show ([] : List Bool) = List.ofFn (Fin.elim0 : def_bits 0) from rfl, evalCircuitOutputs_code]
    erw [hbase', circuitWord, projectCodeDecoder.decode_enc, hCode,
      clipCode_eq ⟨I.evaluator chain, hSize⟩ hLimit]
  | succ i ih =>
    cases i with
    | zero =>
      let chain : Chain d n o 1 := .table
        (evalCircuit C.val fun _ => false) (evalCircuit C.val fun _ => true)
      refine ⟨chain, rfl, ?_⟩
      have hLimit : rawCodeLimit d.outputSize 1 (d.levelOutput n o 1) ≤ evaluatorWordLimit a p :=
        evaluatorWordLimit_level a p hi
      have hSize := compiler_evaluator_size a delta E G res lambda s n o hi chain
      change List.foldl _ (clipCode (evaluatorWordLimit a p)
        (baseEvaluatorCode (baseLevel p) (d.levelOutput n o (baseLevel p))
          (projectCodeDecoder.decode (circuitWord C.val)))) tail = _
      have hbase' : baseLevel p = 1 := hbase.symm
      have hCode : baseEvaluatorCode 1 (d.levelOutput n o 1) C.val.code = (I.evaluator chain).code := by
        rw [baseEvaluatorCode, ite_eq_right (by decide), Input.evaluator, select_code,
          literal_code, literal_code, inputs_code]
        rw [show ([false] : List Bool) = List.ofFn (fun _ : Fin 1 => false) from rfl,
          show ([true] : List Bool) = List.ofFn (fun _ : Fin 1 => true) from rfl,
          evalCircuitOutputs_code, evalCircuitOutputs_code]
      erw [hbase', circuitWord, projectCodeDecoder.decode_enc, hCode,
        clipCode_eq ⟨I.evaluator chain, hSize⟩ hLimit]
    | succ j =>
      have hmin : min (j + 1) 1 = min n 1 := by omega
      let F := I.feAt (j + 2)
      have hFEWords : feWordsAt a printFE (p, j + 2) = defFEWords F :=
        feWordsAt_eq a delta E G res printFE hFE lambda s n o (j + 2) (by omega) hi
      let word := bitsLeft (n := LevelCoins.width d.d I.generator.sampleWiring.coins (j + 2) F.joint.coins)
        (m := I.coinWidth (j + 1)) r
      let rest := bitsRight (n := LevelCoins.width d.d I.generator.sampleWiring.coins (j + 2) F.joint.coins)
        (m := I.coinWidth (j + 1)) r
      let coins := LevelCoins.parse word
      let program := (I.universal (j + 2)).program C
      let slots := coins.programSlots I.generator (fun _ => program)
      have hwrap := compiler_wrapper_size_bound a delta E G res lambda s n o (j + 2)
        (by omega) hi
      let f : BoundedCircuit d.T (d.messageWidth (j + 2)) (d.levelOutput n o (j + 2)) :=
        ⟨wrapper I.generator (I.universal (j + 2)).evaluator slots, hwrap slots⟩
      let issued := FEJoint F f coins.jointTape
      let ek : EncryptionKey d I.generator.wiringWidth (j + 2) :=
        ⟨resize issued.1, TapeKey.regular coins.root
          (fun k => I.generator.sampleWiring.run Fin.elim0 (coins.treeWirings k)),
          coins.slotSecret coins.selectedSlot, coins.selectedSlot⟩
      let padded := paddedSecret ek.publicKey issued.2
      have hres := compiler_level_resources a delta E G res lambda s n o (j + 2) (by omega) hi
      have hIssue : issueLevel I (j + 2) (fun _ => program) word = some (ek, padded) :=
        issueLevel_eq_some I _ _ hwrap hres.fits
      let child := (childCircuit I (j + 1) ek).comapOutputs (Fin.cast
        (lowerOutput_eq d (o := o) (show j + 1 < n by omega)))
      have hChild : circuitSize child ≤ d.S := by
        rw [compiler_circuitSize_comapOutputs_cast]
        exact (compiler_child_size_bound a delta E G res lambda s n o (j + 1) (by omega) hi
          f coins.jointTape ek (resize_resize_of_le hres.fits.1 issued.1)).2
      have hOut : j + 2 + d.levelOutput n o (j + 2) ≤ d.S :=
        compiler_level_shape a lambda s n o (j + 2) hi
      have hS : 0 < d.S := compilerDimensions_sourceCap_pos a lambda n s o
      let params : UnivParameters := (d.S, j + 2, d.levelOutput n o (j + 2))
      have hPrinted : printU params = circuitWord (I.universal (j + 2)).evaluator :=
        hU d.S (j + 2) (d.levelOutput n o (j + 2)) hS hOut
      have hDecodedU : projectCodeDecoder.decode (printU params) = (I.universal (j + 2)).evaluator.code := by
        rw [hPrinted]
        exact projectCodeDecoder.decode_enc _
      have hProgram : printProgram (params, List.ofFn (def_code C)) = List.ofFn program :=
        hProg d.S (j + 2) (d.levelOutput n o (j + 2)) hS C
      have hSlices := list_split_bits (n := LevelCoins.width d.d I.generator.sampleWiring.coins
        (j + 2) F.joint.coins) (m := I.coinWidth (j + 1)) r
      have hWord : issueChildWords d.d d.P d.T d.R (j + 2) (d.levelOutput n o (j + 2))
          (defGenWords I.generator) (defFEWords F) (I.universal (j + 2)).evaluator.code
          (List.ofFn program) (List.ofFn word) = ((childCircuit I (j + 1) ek).code, List.ofFn issued.2) :=
        issueChildWords_eq I (j + 1) a.efficiencyExponent program word hwrap hres.efficient hres.fits.1
      have hkeyLt : (List.ofFn issued.2).length ≤ d.secretKeyCap := by
        simpa only [List.length_ofFn] using hres.fits.2.2.2.1
      have htake : ((j + 2, List.ofFn issued.2) :: tail).length ≤ n := by
        simp only [List.length_cons] at *
        omega
      have hChildCode : child.code = (childCircuit I (j + 1) ek).code := comapOutputs_cast_code _ _
      have hLeft : (List.ofFn r).take (LevelCoins.width d.d I.generator.sampleWiring.coins
          (j + 2) F.joint.coins) = List.ofFn word := congrArg Prod.fst hSlices
      have hRight : (List.ofFn r).drop (LevelCoins.width d.d I.generator.sampleWiring.coins
          (j + 2) F.joint.coins) = List.ofFn rest := congrArg Prod.snd hSlices
      have hDecodedSource : projectCodeDecoder.decode (circuitWord C.val) = C.val.code :=
        projectCodeDecoder.decode_enc _
      have hSourcePadded : encodePadded d.S (j + 2) (d.levelOutput n o (j + 2))
          (projectCodeDecoder.decode (circuitWord C.val)) = List.ofFn (def_code C) := by
        rw [hDecodedSource]
        exact encodePadded_code C
      have hNamedProgram : printProgram
          (params, encodePadded d.S (j + 2) (d.levelOutput n o (j + 2))
            (projectCodeDecoder.decode (circuitWord C.val))) = List.ofFn program :=
        (congrArg (fun word => printProgram (params, word)) hSourcePadded).trans hProgram
      have hStep : descentStep a printFE printU printProgram (p, defGenWords I.generator)
          (circuitWord C.val, List.ofFn r, tail) (j + 2) =
        (circuitWord child, List.ofFn rest, (j + 2, List.ofFn issued.2) :: tail) := by
        let finish (fe : FEWords) (u : RawCode) (prog : List Bool) : DescentState :=
          let width := LevelCoins.width d.d I.generator.sampleWiring.coins (j + 2) fe.2.2.2.1
          let child' := issueChildWords d.d d.P d.T d.R (j + 2) (d.levelOutput n o (j + 2))
            (defGenWords I.generator) fe u prog ((List.ofFn r).take width)
          (Circuit.encCode circuitGateEncoding (clipCode (sourceWordLimit a p) child'.1),
            (List.ofFn r).drop width, ((j + 2, child'.2.take d.secretKeyCap) :: tail).take n)
        change finish (feWordsAt a printFE (p, j + 2)) (projectCodeDecoder.decode (printU params))
          (printProgram (params, encodePadded d.S (j + 2) (d.levelOutput n o (j + 2))
            (projectCodeDecoder.decode (circuitWord C.val)))) = _
        rw [hFEWords, hDecodedU, hNamedProgram]
        have hWidth : (defFEWords F).2.2.2.1 = F.joint.coins := rfl
        simp only [finish, hWidth, hLeft, hRight, hWord, List.take_of_length_le hkeyLt,
          List.take_of_length_le htake, ← hChildCode]
        have hChildLevel : j + 1 ≤ p.2.2.1 := Nat.le_trans (by omega) hi
        rw [clipCode_eq ⟨child, hChild⟩ (sourceWordLimit_level a p hChildLevel)]
        rfl
      have hTailLength : (((j + 2, List.ofFn issued.2) :: tail) : List IssuedWord).length +
          (j + 1 - 1) ≤ n := by
        simp only [List.length_cons]
        omega
      obtain ⟨lower, hLower, hAscend⟩ := ih (by omega) hmin ⟨child, hChild⟩ rest
        ((j + 2, List.ofFn issued.2) :: tail) hTailLength
      let chain : Chain d n o (j + 2) := .next hi lower padded
      refine ⟨chain, ?_, ?_⟩
      · exact build_next_eq I hi C r ek padded hIssue hChild hLower
      · rw [descendingLevels_succ_succ, List.foldl_cons, hStep, hAscend, List.foldl_cons]
        have hRead : readSecret F.keyLen padded = some issued.2 :=
          readSecret_paddedSecret ek.publicKey issued.2 hres.fits.2.2.2.1 hres.fits.2.2.2.2
        have hAscendStep : ascentStep a printFE p (I.evaluator lower).code
            (j + 2, List.ofFn issued.2) = (I.evaluator chain).code := by
          unfold ascentStep
          dsimp only
          rw [hFEWords]
          exact (evaluator_next_code I hi lower padded issued.2 hRead).symm
        rw [hAscendStep]
        have hSize := compiler_evaluator_size a delta E G res lambda s n o hi chain
        exact congrArg (fun start => tail.foldl _ start)
          (clipCode_eq ⟨I.evaluator chain, hSize⟩ (evaluatorWordLimit_level a p hi))

include res hFE hU hProg in
private theorem compilerWord_eq (printG : ℕ → List Bool)
    (hG : ∀ k ≥ 2, printG k = GenCircuitDescriptions (G k))
    (lambda s n o : ℕ) (C : BoundedCircuit s n o)
    (r : def_bits ((def_compiler_io a E G lambda s n o).coins)) :
    compilerWord a printFE printG printU printProgram
      ((lambda, s, n, o), List.ofFn (def_code C), List.ofFn r) =
      List.ofFn (def_code ((def_compiler_io a E G lambda s n o).obfuscate C r)) := by
  let p : PublicShape := (lambda, s, n, o)
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let hOut : d.levelOutput n o n = o := by simp [CompilerDimensions.levelOutput]
  let source := C.val.comapOutputs (Fin.cast hOut)
  have hSource : circuitSize source ≤ d.S := compiler_source_size a lambda s n o C
  let boundedSource : BoundedCircuit d.S n (d.levelOutput n o n) := ⟨source, hSource⟩
  have hSourceCode : source.code = C.val.code := comapOutputs_cast_code _ _
  have hTape : (List.ofFn r).length ≤ d.outputSize := by
    rw [List.length_ofFn]
    exact compiler_coins_size a delta E G res lambda s n o
  have hInit : initialDescentState a (p, List.ofFn (def_code C), List.ofFn r) =
      (circuitWord source, List.ofFn r, []) := by
    unfold initialDescentState
    dsimp only
    erw [decodePadded_code C, List.take_of_length_le hTape, ← hSourceCode]
    rw [clipCode_eq boundedSource (sourceWordLimit_level a p le_rfl)]
    rfl
  have hDescend : descent a printFE printG printU printProgram
      (p, List.ofFn (def_code C), List.ofFn r) =
      (descendingLevels n).foldl
        (descentStep a printFE printU printProgram (p, defGenWords I.generator))
        (circuitWord source, List.ofFn r, []) := by
    unfold descent
    dsimp only
    rw [hInit]
    by_cases hn : 2 ≤ n
    · have hSeed : 2 ≤ d.d := by
        change 2 ≤ d.w ^ a.seedExponent
        exact (show 2 ≤ d.w from (by decide : 2 ≤ 32).trans
          (compiler_width_bounds a lambda s n o).1).trans (Nat.le_pow (by have := res.2.1; omega))
      have hGen := compiler_generator_bounds a delta E G res lambda s n o hn
      have hWords : generatorWordsAt a printG p = defGenWords I.generator := by
        unfold generatorWordsAt
        change readGeneratorWords (d.w ^ a.gateExponent) (printG d.d) = _
        rw [hG _ hSeed]
        exact readGeneratorWords_eq I.generator hGen.2.2.1 hGen.2.2.2.1
      rw [hWords]
    · have hlevels : descendingLevels n = [] := by
        unfold descendingLevels
        rw [show n - 1 = 0 by omega]
        rfl
      change (descendingLevels n).foldl _ _ = (descendingLevels n).foldl _ _
      simp only [hlevels, List.foldl_nil]
  obtain ⟨chain, hBuild, hAsm⟩ := descent_ascent_eq a delta E G res printFE printU printProgram
    hFE hU hProg lambda s n o le_rfl rfl boundedSource r [] (by simp)
  have hEval : ascent a printFE p
      (descent a printFE printG printU printProgram (p, List.ofFn (def_code C), List.ofFn r)) =
      (I.evaluator chain).code := by
    rw [hDescend]
    exact hAsm
  let emitted := (I.evaluator chain).comapOutputs (Fin.cast hOut.symm)
  have hSize : circuitSize emitted ≤ d.outputSize := by
    rw [compiler_circuitSize_comapOutputs_cast]
    exact compiler_evaluator_size a delta E G res lambda s n o le_rfl chain
  let output : BoundedCircuit d.outputSize n o := ⟨emitted, hSize⟩
  have hCompile : def_compiler a lambda s n o E G C r = some output := by
    unfold def_compiler Input.compile
    change (if h : circuitSize source ≤ d.S then
      (I.build n ⟨source, h⟩ r).bind (fun chain =>
        let result := (I.evaluator chain).comapOutputs (Fin.cast hOut.symm)
        if hr : circuitSize result ≤ d.outputSize then
          some (⟨result, hr⟩ : BoundedCircuit d.outputSize n o) else none) else none) = some output
    rw [dite_eq_left hSource, hBuild]
    change (if hr : circuitSize emitted ≤ d.outputSize then
      some (⟨emitted, hr⟩ : BoundedCircuit d.outputSize n o) else none) = some output
    rw [dite_eq_left hSize]
  have hCode : output.val.code = (I.evaluator chain).code := comapOutputs_cast_code _ _
  change encodePadded d.outputSize n o
      (ascent a printFE p (descent a printFE printG printU printProgram
        (p, List.ofFn (def_code C), List.ofFn r))) =
    List.ofFn (def_code ((def_compiler a lambda s n o E G C r).getD _))
  rw [hEval, ← hCode, encodePadded_code output, hCompile]
  rfl

end Agreement

/-- The uniform sampler prints the exact padded code returned by the named obfuscator. -/
theorem computable_compiler_output (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (res : Statements.CompilerResources a delta E G) (hFE : FEUniform E) (hG : GenUniform G)
    (hUniv : UnivUniform paddedUniversal) :
    ∃ machineOutput : IOMachineInput → List Bool,
      ComputableInPolyTime machineOutput ioMachineInputEncoding encBits ∧
      ∀ lambda s n o (C : BoundedCircuit s n o)
        (r : def_bits ((def_compiler_io a E G lambda s n o).coins)),
        machineOutput (lambda, s, n, o, List.ofFn (def_code C), List.ofFn r) =
          List.ofFn (def_code ((def_compiler_io a E G lambda s n o).obfuscate C r)) := by
  obtain ⟨printFE, hFE, hFEeq⟩ := hFE
  obtain ⟨printG, hG, hGeq⟩ := hG
  obtain ⟨⟨printU, hU, hUeq⟩, ⟨printProgram, hProg, hProgeq⟩⟩ := hUniv
  let request (p : IOMachineInput) : CompilerRequest :=
    ((p.1, p.2.1, p.2.2.1, p.2.2.2.1), p.2.2.2.2)
  have hRequest : ComputableInPolyTime request ioMachineInputEncoding compilerRequestEncoding := by
    open ComputableInPolyTime in
    have hp : ComputableInPolyTime (fun p : IOMachineInput => p) ioMachineInputEncoding
        (encProd encUnary (encProd encUnary (encProd encUnary
          (encProd encUnary (encProd encBits encBits))))) := id'
    exact (hp.fst'.prod (hp.snd'.fst'.prod (hp.snd'.snd'.fst'.prod hp.snd'.snd'.snd'.fst'))).prod
      hp.snd'.snd'.snd'.snd'
  refine ⟨compilerWord a printFE printG printU printProgram ∘ request,
    (computable_compilerWord a hFE hG hU hProg).comp hRequest, ?_⟩
  exact compilerWord_eq a delta E G res printFE printU printProgram hFEeq hUeq hProgeq printG hGeq

end Obfuscation.Compiler
