module

public import Obfuscation.Lib.Univ.RouterPrint
public import Obfuscation.Lib.Univ.AssemblyLoopTime
public import Obfuscation.Lib.Univ.EvaluatorSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)

def evaluatorTableData (p : UnivParameters) (site : ℕ) : BlockData :=
  let pos := (rootRouterNode p).1
  (2, routerControlWidth (bridgeDepth p.1) + 4 * site, pos.output (2 * site),
    pos.output (2 * site + 1))

private theorem controlWidth_polyTime :
    ComputableInPolyTime (fun p : UnivParameters => routerControlWidth (bridgeDepth p.1))
      univParameterEncoding encUnary := by
  have h := unary_mul'
    (unary_add' (unary_mul' (const 3) univParameters_depth_polyTime) (const 2))
    univParameters_sites_polyTime
  exact h.of_enc_eq fun p => by rw [routerControlWidth_eq]; rfl

private theorem evaluatorTableData_polyTime :
    ComputableInPolyTime (fun p : UnivParameters × ℕ => evaluatorTableData p.1 p.2)
      (encProd univParameterEncoding encUnary) encBlockData := by
  let hp := fst univParameterEncoding encUnary
  let hi := snd univParameterEncoding encUnary
  let hPos := (rootRouterNode_polyTime.comp hp).fst'
  let hCtrl := controlWidth_polyTime.comp hp
  let hEven := unary_mul' (const 2) hi
  exact (const 2).prod ((unary_add' hCtrl (unary_mul' (const 4) hi)).prod
    ((position_output_polyTime.comp (hPos.prod hEven)).prod
      (position_output_polyTime.comp (hPos.prod (unary_add' hEven (const 1))))))

private theorem unaryRangeFrom {α : Type} {enc : α ↪ List Bool} {start count : α → ℕ}
    (hStart : ComputableInPolyTime start enc encUnary)
    (hCount : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun p => List.range' (start p) (count p)) enc (encList encUnary) := by
  have h := mapWith
    (unary_add' (fst encUnary encUnary) (snd encUnary encUnary)) hStart (range.comp hCount)
  exact h.of_enc_eq fun p => by simp [List.range'_eq_map_range]

def evaluatorBlockData (p : UnivParameters) : List BlockData :=
  rootRouterBlocks p ++
    (List.range' p.2.1 (bridgeSiteCount p.1 - p.2.1)).map (evaluatorTableData p)

private theorem evaluatorBlockData_polyTime : ComputableInPolyTime evaluatorBlockData
    univParameterEncoding (encList encBlockData) :=
  let hN := (snd encUnary (encProd encUnary encUnary)).fst'
  listAppend' rootRouterBlocks_polyTime
    (mapWith evaluatorTableData_polyTime id'
      (unaryRangeFrom hN (unary_sub' univParameters_sites_polyTime hN)))

private theorem evaluatorBlockData_spec (p : UnivParameters) :
    evaluatorBlockData p = (evaluatorBlocks (bridgeDepth p.1) p.2.1).map Block.data := by
  rw [evaluatorBlockData, rootRouterBlocks_spec]
  simp only [evaluatorBlocks, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro site _
  simp only [evaluatorTableData, rootRouterNode_position, RouterPosition.output_spec, Function.comp_apply,
    Block.data]

private theorem assemblyStartData_polyTime :
    ComputableInPolyTime (fun p : UnivParameters => (Assembly.start (bridgeProgramWidth p.1) p.2.1).data)
      univParameterEncoding encAssemblyData := by
  let hP := univParameters_rawProgramWidth_polyTime
  let hN := (snd encUnary (encProd encUnary encUnary)).fst'
  let hList := replicate (unary_mul' (const 2) hP) (const (none : Option ℕ))
    (encA := encSilentOption encUnary)
  have h := hP.prod (hN.prod ((const (encOut := encList encAssemblyGate)
    [(Boolean.Op.const false, [])]).prod hList))
  exact h.of_enc_eq fun p => by simp [Assembly.data, Assembly.start]

def printAssembly (p : UnivParameters) : AssemblyData :=
  let pw := bridgeProgramWidth p.1
  let blocks := evaluatorBlockData p
  let cap := assemblyStorageBound pw p.2.1 (1 + 24 * blocks.length)
  (assemblyPasses cap ((Assembly.start pw p.2.1).data, blocks)).1

private theorem printAssembly_polyTime : ComputableInPolyTime printAssembly
    univParameterEncoding encAssemblyData := by
  let hProgram := univParameters_rawProgramWidth_polyTime
  let hN := (snd encUnary (encProd encUnary encUnary)).fst'
  let hBlocks := evaluatorBlockData_polyTime
  let hG := unary_add' (const 1) (unary_mul' (const 24) ((length_list encBlockData).comp hBlocks))
  let hTotal := unary_add' (unary_add' (unary_add' hProgram hN) hG) (const 1)
  let hCap := unary_mul' (const 128) (unary_mul' hTotal hTotal)
  have h := (assemblyPasses_polyTime.comp (hCap.prod (assemblyStartData_polyTime.prod hBlocks))).fst'
  exact h.of_enc_eq fun p => by simp [printAssembly, assemblyStorageBound, pow_two]

private theorem printAssembly_spec (p : UnivParameters) {final : Assembly}
    (hEmit : let bs := evaluatorBlocks (bridgeDepth p.1) p.2.1
      emitBlocks bs.length bs (Assembly.start (bridgeProgramWidth p.1) p.2.1) = some final) :
    printAssembly p = final.data := by
  let depth := bridgeDepth p.1
  let n := p.2.1
  let pw := bridgeProgramWidth p.1
  let a := Assembly.start pw n
  let bs := evaluatorBlocks depth n
  have hInit := Assembly.Consistent.start pw n (fun _ => false) (fun _ => false)
  obtain ⟨_, _, hFit⟩ := evaluatorBlocks_schedulable depth n
  have h := assemblyPass_iterate_of_emitBlocks hInit (1 + 24 * bs.length) bs.length bs
    (by exact le_rfl) hFit (fun b _ => block_equations_zero _ b) hEmit
  simp only [printAssembly, evaluatorBlockData_spec, assemblyPasses, List.length_map]
  change ((assemblyPass (assemblyStorageBound a.programWidth a.dataWidth (1 + 24 * bs.length)))^[bs.length]
    (a.data, bs.map Block.data)).1 = _
  rw [h]

abbrev encUnaryCircuitCode : CircuitCode ↪ List Bool :=
  encProd (encList encAssemblyGate) (encList encUnary)

private theorem unaryCircuitCode_polyTime :
    ComputableInPolyTime id encUnaryCircuitCode (Circuit.encCode circuitGateEncoding) := by
  let encGate := Circuit.encGate circuitGateEncoding
  have hWire := unary_to_binary.comp (snd encBool encUnary)
  have hGate : ComputableInPolyTime id encAssemblyGate encGate :=
    (fst circuitGateEncoding (encList encUnary)).prod
      (mapWith hWire (const false) (snd circuitGateEncoding (encList encUnary)))
      |>.of_enc_eq (fun g => by simp [encGate, Circuit.encGate])
  exact ((mapWith (hGate.comp (snd encBool encAssemblyGate)) (const false)
    (fst (encList encAssemblyGate) (encList encUnary))).prod
      (mapWith hWire (const false) (snd (encList encAssemblyGate) (encList encUnary))))
      |>.of_enc_eq (fun code => by simp [encGate])

def printOutputs (p : UnivParameters) (a : AssemblyData) : List ℕ :=
  (List.range' (bridgeSiteCount p.1 - p.2.2) p.2.2).map fun site =>
    (a.lookup (siteNumber p.2.1 (routerControlWidth (bridgeDepth p.1)) site)).getD 0

private theorem printOutputs_polyTime : ComputableInPolyTime
    (fun p : UnivParameters × AssemblyData => printOutputs p.1 p.2)
    (encProd univParameterEncoding encAssemblyData) (encList encUnary) := by
  let hp := fst univParameterEncoding encAssemblyData
  let ho := hp.snd'.snd'
  let hSites := univParameters_sites_polyTime.comp hp
  let hIndices := unaryRangeFrom (unary_sub' hSites ho) ho
  let ei := encProd univParameterEncoding encAssemblyData
  let hInput := fst ei encUnary
  let hShape := hInput.fst'
  let hNumber := siteNumber_polyTime hShape.snd'.fst' (controlWidth_polyTime.comp hShape)
    (snd ei encUnary)
  let hLookup := assemblyData_lookup_polyTime.comp (hInput.snd'.prod hNumber)
  have hOut : ComputableInPolyTime (fun q : (UnivParameters × AssemblyData) × ℕ =>
      (q.1.2.lookup (siteNumber q.1.1.2.1 (routerControlWidth (bridgeDepth q.1.1.1)) q.2)).getD 0)
      (encProd ei encUnary) encUnary := (optionGetDWithInput hLookup (const 0))
  exact mapWith hOut id' hIndices

private theorem of_mapM_lookup {α β : Type} (f : α → Option β) (xs : List α) (fallback : β)
    {ys : List β} (h : xs.mapM f = some ys) : xs.map (fun x => (f x).getD fallback) = ys := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, rest, hRest, rfl⟩ := h
    simp only [List.map_cons, hy, Option.getD_some, ih hRest]

private theorem printOutputs_spec (p : UnivParameters) (final : Assembly) {outputs : List ℕ}
    (h : (List.range' (bridgeSiteCount p.1 - p.2.2) p.2.2).mapM
      (fun site => final.lookup (evaluatorSource (bridgeDepth p.1) p.2.1 site)) = some outputs) :
    printOutputs p final.data = outputs := by
  have hNumber (site : ℕ) :
      siteNumber p.2.1 (routerControlWidth (bridgeDepth p.1)) site =
        (evaluatorSource (bridgeDepth p.1) p.2.1 site).number := by
    simp only [siteNumber, evaluatorSource]
    split <;> rfl
  simp only [printOutputs, hNumber, final.data_lookup]
  exact of_mapM_lookup _ _ 0 h

def printEvaluatorCode (p : UnivParameters) : CircuitCode :=
  if p.2.1 + p.2.2 ≤ bridgeSiteCount p.1 then
    let a := printAssembly p
    (a.2.2.1, printOutputs p a)
  else ([(.const false, [])], List.replicate p.2.2 (bridgeProgramWidth p.1 + p.2.1))

theorem printEvaluatorCode_polyTime : ComputableInPolyTime printEvaluatorCode
    univParameterEncoding (Circuit.encCode circuitGateEncoding) := by
  let hN := (snd encUnary (encProd encUnary encUnary)).fst'
  let hO := (snd encUnary (encProd encUnary encUnary)).snd'
  let hTest := unary_le.comp ((unary_add' hN hO).prod univParameters_sites_polyTime)
  let hAssembly := printAssembly_polyTime
  let hSome := hAssembly.snd'.snd'.fst'.prod (printOutputs_polyTime.comp (id'.prod hAssembly))
  let hZero := (const (encOut := encList encAssemblyGate) [(Boolean.Op.const false, [])]).prod
    (replicate hO (unary_add' univParameters_rawProgramWidth_polyTime hN) (encA := encUnary))
  exact unaryCircuitCode_polyTime.comp (ite_decide hTest hSome hZero)

private theorem zeroCircuit_code (n o : ℕ) :
    (zeroCircuit n o).code = ([(.const false, [])], List.replicate o n) := by
  simp [zeroCircuit, constBitCircuit, Circuit.code, Circuit.comapOutputs, Line.code]

theorem printEvaluatorCode_spec (p : UnivParameters) :
    printEvaluatorCode p = (def_univ_construction p.1 p.2.1 p.2.2).evaluator.code := by
  by_cases hShape : p.2.1 + p.2.2 ≤ bridgeSiteCount p.1
  · let depth := bridgeDepth p.1
    let n := p.2.1
    let o := p.2.2
    let pw := bridgeProgramWidth p.1
    let bs := evaluatorBlocks depth n
    let a := Assembly.start pw n
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (evaluatorAtDepth_isSome hShape)
    have hFold := hC
    unfold evaluatorAtDepth at hFold
    change (if n + o > bridgeSiteCount p.1 then none else
      (emitBlocks bs.length bs a).bind fun final =>
        ((List.range' (bridgeSiteCount p.1 - o) o).mapM
          (fun site => final.lookup (evaluatorSource depth n site))).bind fun outputs =>
          Circuit.ofCode (pw + n) o (final.gates.toList, outputs)) = some C at hFold
    have hGuard : ¬ n + o > bridgeSiteCount p.1 := Nat.not_lt.mpr hShape
    rw [ite_eq_right hGuard] at hFold
    cases hEmit : emitBlocks bs.length bs a with
    | none => simp [hEmit] at hFold
    | some final =>
      rw [hEmit, Option.bind_some] at hFold
      cases hLookup : (List.range' (bridgeSiteCount p.1 - o) o).mapM
          (fun site => final.lookup (evaluatorSource depth n site)) with
      | none => simp [hLookup] at hFold
      | some outputs =>
        rw [hLookup, Option.bind_some] at hFold
        have ha := printAssembly_spec p hEmit
        have hOutputs := printOutputs_spec p final hLookup
        change printEvaluatorCode p = ((evaluatorAtDepth depth n o).getD (zeroCircuit _ _)).code
        rw [printEvaluatorCode, ite_eq_left hShape, hC]
        change ((printAssembly p).2.2.1, printOutputs p (printAssembly p)) = C.code
        rw [ha, hOutputs]
        exact (Circuit.code_of_ofCode_eq_some hFold).symm
  · have hFail : evaluatorAtDepth (bridgeDepth p.1) p.2.1 p.2.2 = none := by
      unfold evaluatorAtDepth
      have hLt : bridgeSiteCount p.1 < p.2.1 + p.2.2 := Nat.lt_of_not_ge hShape
      change (if bridgeSiteCount p.1 < p.2.1 + p.2.2 then none else _) = none
      rw [ite_eq_left hLt]
    change printEvaluatorCode p = ((evaluatorAtDepth (bridgeDepth p.1) p.2.1 p.2.2).getD
      (zeroCircuit (bridgeProgramWidth p.1 + p.2.1) p.2.2)).code
    rw [printEvaluatorCode, ite_eq_right hShape, hFail]
    exact (zeroCircuit_code _ _).symm

/-- The frozen padded evaluator has a polynomial-time circuit-word printer. -/
theorem universalEvaluatorUniform :
    ∃ buildEvaluator : UnivParameters → List Bool,
      ComputableInPolyTime buildEvaluator univParameterEncoding encBits ∧
      ∀ S n o (hS : 0 < S), n + o ≤ S →
        buildEvaluator (S, n, o) = circuitWord (paddedUniversal S n o hS).evaluator :=
  paddedEvaluator_uniform_of_rawCode (printEvaluatorCode_polyTime.of_enc_eq fun p => by
    rw [printEvaluatorCode_spec])

end Obfuscation.Universal

end
