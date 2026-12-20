module

public import Obfuscation.Defs.Univ
public import Obfuscation.Defs.UnivBenes
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

@[expose] public section

namespace Obfuscation

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount_succ)
open Universal

/-- Circuits at the size cap of the universal evaluator. -/
abbrev BridgeCircuit := BoundedCircuit

/-- The recursion depth of the padded site array. -/
def bridgeDepth (S : ℕ) : ℕ := Nat.clog 2 (16 * S)

/-- The number of sites is a power of two for the Beneš recursion. -/
def bridgeSiteCount (S : ℕ) : ℕ := 2 ^ bridgeDepth S

/-- The allowance for gates, ports, incidences and used program bits. -/
def bridgeSizeBound (S : ℕ) : ℕ :=
  let u := bridgeSiteCount S
  256 * (4 * u * bridgeDepth S + 3 * u)

/-- Fixed length of the routing controls and site tables, before trailing zero padding. -/
def bridgeProgramWidth (S : ℕ) : ℕ := programWidthAtDepth (bridgeDepth S)

/-- The padded program length. -/
def bridgePaddedProgramWidth (S : ℕ) : ℕ := 2 ^ 20 * S * Nat.clog 2 (S + 2)

namespace Universal

/-- For each circuit wire, its source site and the consecutive copy sites placed after it.
The copies of input wires are placed after all data input sites. -/
structure SourceSites where
  root : ℕ
  firstCopy : ℕ
  copyCount : ℕ

/-- Place a source with more than two uses at the head of a binary copy tree. Each
source drives one demand directly, with its other slot feeding the next copy, until
the final copy serves the last two demands. -/
def SourceSites.slotForDemand (sites : SourceSites) (ordinal : ℕ) : ℕ :=
  if ordinal = 0 then 2 * sites.root
  else if ordinal ≤ sites.copyCount then 2 * (sites.firstCopy + (ordinal - 1))
  else if sites.copyCount = 0 then 2 * sites.root + 1
  else 2 * (sites.firstCopy + (sites.copyCount - 1)) + 1

def SourceSites.copyWires (sites : SourceSites) : Array WireDemand :=
  Array.ofFn (n := sites.copyCount) fun i =>
    let source := if i.val = 0 then sites.root else sites.firstCopy + (i.val - 1)
    ⟨2 * source + 1, 2 * (sites.firstCopy + i.val)⟩

/-- Data sources come first, then their copy sites, then gates and their own copies
in topological order. -/
def allocateSites (n : ℕ) (fanout : Array ℕ) : ℕ × Array SourceSites :=
  (List.finRange fanout.size).foldl (init := (n, #[])) fun (next, positions) source =>
    let copies := fanout[source] - 2
    let site := if source.val < n then ⟨source.val, next, copies⟩ else ⟨next, next + 1, copies⟩
    (site.firstCopy + copies, positions.push site)

/-- Gate uses and output uses both contribute to the copy tree's size. -/
def sourceFanout (sourceCount : ℕ) (gates : List (Boolean.Op × List ℕ)) (outputs : List ℕ) :
    Array ℕ :=
  let counts := gates.foldl (init := Array.replicate sourceCount 0) fun counts gate =>
    gate.2.foldl (fun counts source => counts.modify source (· + 1)) counts
  outputs.foldl (fun counts source => counts.modify source (· + 1)) counts

structure DemandAssignment where
  usedSlots : Array ℕ
  wires : Array WireDemand

/-- Assign each use a distinct source slot, following the copy tree in order. -/
def DemandAssignment.add (assignment : DemandAssignment) (sources : Array SourceSites)
    (source target : ℕ) : Option DemandAssignment := do
  let sites ← sources[source]?
  let ordinal ← assignment.usedSlots[source]?
  pure ⟨assignment.usedSlots.setIfInBounds source (ordinal + 1),
    assignment.wires.push ⟨sites.slotForDemand ordinal, target⟩⟩

/-- The two input slots address the four-entry table in little-endian order. -/
def gateTable (op : Boolean.Op) (index : Fin 4) : Bool :=
  match op with
  | .const bit => bit
  | .not => !index.val.testBit 0
  | .and => index.val.testBit 0 && index.val.testBit 1
  | .or => index.val.testBit 0 || index.val.testBit 1

def copyTable (index : Fin 4) : Bool :=
  index.val.testBit 0

def writeTable (tables : Array Bool) (site : ℕ) (table : Fin 4 → Bool) : Array Bool :=
  (List.finRange 4).foldl (fun tables i => tables.setIfInBounds (4 * site + i.val) (table i)) tables

structure NormalizedCircuit where
  wires : Array WireDemand
  tables : Array Bool

/-- Normalize De Morgan gates directly to two-input tables, add copies to limit fan-out,
then fill unused sites before the final output copies. -/
def normalizeCircuit {n o : ℕ} (siteCount : ℕ) (circuit : def_circuit n o) :
    Option NormalizedCircuit := do
  let (gates, outputs) := circuit.code
  let (usedSites, sources) := allocateSites n (sourceFanout (n + circuit.size) gates outputs)
  if usedSites + o > siteCount then none else do
    let copies := sources.flatMap SourceSites.copyWires
    let demands := DemandAssignment.mk (Array.replicate sources.size 0) copies
    let demands ← gates.toArray.zipIdx.foldlM (init := demands) fun demands (gate, i) => do
      let site ← sources[n + i]?
      gate.2.toArray.zipIdx.foldlM (init := demands) fun demands (source, slot) =>
        demands.add sources source (2 * site.root + slot)
    let demands ← outputs.toArray.zipIdx.foldlM (init := demands) fun demands (source, j) =>
      demands.add sources source (2 * (siteCount - o + j))
    let tables := sources.foldl (init := Array.replicate (4 * siteCount) false) fun tables sites =>
      (List.finRange sites.copyCount).foldl (init := tables) fun tables i =>
        writeTable tables (sites.firstCopy + i.val) copyTable
    let tables ← gates.toArray.zipIdx.foldlM (init := tables) fun tables (gate, i) => do
      let site ← sources[n + i]?
      pure (writeTable tables site.root (gateTable gate.1))
    let tables := (List.finRange o).foldl (init := tables) fun tables output =>
      writeTable tables (siteCount - o + output.val) copyTable
    pure ⟨demands.wires, tables⟩

/-- The program compiler consists of normalization, Beneš routing, and writing
the four-entry tables. The circuit remains fixed when the program is changed. -/
def programAtDepth {n o : ℕ} (depth : ℕ) (circuit : def_circuit n o) :
    Option (def_bits (programWidthAtDepth depth)) := do
  let normalized ← normalizeCircuit (2 ^ depth) circuit
  let controls ← routerProgram depth normalized.wires
  let bits := controls ++ normalized.tables
  if bits.size = programWidthAtDepth depth then
    some (fun index => bits[index.val]?.getD false)
  else none

/-- Constant-zero circuit for a shape with no admitted source circuit, or a compiler
check that fails when used outside its source domain. -/
def zeroCircuit (n o : ℕ) : def_circuit n o :=
  (constBitCircuit n false).comapOutputs (fun _ => 0)

end Universal

/-- The static evaluator and its separate program compiler, with the stated size cap. -/
structure BridgeUniversal (S n o : ℕ) where
  evaluator : def_circuit (bridgeProgramWidth S + n) o
  compile : BridgeCircuit S n o → def_bits (bridgeProgramWidth S)

/-- `def:univ-construction` Build the ordered-site evaluator and deterministic program compiler
with forward Beneš routing and the size cap that counts ports and wire incidences. -/
def def_univ_construction (S n o : ℕ) : BridgeUniversal S n o where
  evaluator := (evaluatorAtDepth (bridgeDepth S) n o).getD (zeroCircuit _ _)
  compile circuit := (programAtDepth (bridgeDepth S) circuit.val).getD (fun _ => false)

private theorem bypassWidth_succ (order : ℕ) :
    bypassWidth (order + 1) = (order + 1) * 2 ^ order := by
  induction order with
  | zero => rfl
  | succ order ih =>
    rw [bypassWidth, ih, pow_succ]
    ring

theorem bridgeProgramWidth_le_padded {S : ℕ} (positive : 0 < S) :
    bridgeProgramWidth S ≤ bridgePaddedProgramWidth S := by
  have hdepth : 0 < bridgeDepth S := Nat.clog_pos (by decide) (by omega)
  have hsites : bridgeSiteCount S ≤ 32 * S := by
    have smaller : 2 ^ (bridgeDepth S - 1) < 16 * S :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hstep : 2 ^ bridgeDepth S = 2 ^ (bridgeDepth S - 1) * 2 := by
      nth_rewrite 1 [← Nat.sub_add_cancel (show 1 ≤ bridgeDepth S by omega)]
      rw [pow_succ]
    unfold bridgeSiteCount
    omega
  let L := Nat.clog 2 (S + 2)
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hbound : bridgeDepth S ≤ 4 + L := by
    apply (Nat.clog_le_iff_le_pow (by decide)).2
    rw [pow_add]
    have h : S + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (S + 2)
    change 16 * S ≤ 16 * 2 ^ L
    omega
  calc
    bridgeProgramWidth S = (3 * bridgeDepth S + 6) * bridgeSiteCount S := by
      unfold bridgeProgramWidth programWidthAtDepth routerControlWidth bridgeSiteCount
      rw [benesSwitchCount_succ, bypassWidth_succ]
      ring
    _ ≤ (3 * (4 + L) + 6) * (32 * S) :=
      Nat.mul_le_mul (by omega) hsites
    _ = (96 * L + 576) * S := by ring
    _ ≤ (2 ^ 20 * L) * S := Nat.mul_le_mul_right S (by omega)
    _ = bridgePaddedProgramWidth S := by
      unfold bridgePaddedProgramWidth L
      ring

/-- The deployed shape reads the unpadded controls and ignores trailing padding bits. -/
def BridgeUniversal.paddedEvaluator {S n o : ℕ} (universal : BridgeUniversal S n o)
    (positive : 0 < S) : def_circuit (bridgePaddedProgramWidth S + n) o :=
  universal.evaluator.mapInputs (Fin.addCases
    (fun i => Fin.castAdd n (Fin.castLE (bridgeProgramWidth_le_padded positive) i))
    (Fin.natAdd (bridgePaddedProgramWidth S)))

/-- Encode the routing program in the padded format, setting every ignored bit to zero. -/
def BridgeUniversal.paddedProgram {S n o : ℕ} (universal : BridgeUniversal S n o)
    (circuit : BridgeCircuit S n o) : def_bits (bridgePaddedProgramWidth S) :=
  fun i => if h : i.val < bridgeProgramWidth S then universal.compile circuit ⟨i.val, h⟩ else false

/-- The padded evaluator reads exactly the original compiled program and data bits. -/
theorem BridgeUniversal.eval_paddedEvaluator {S n o : ℕ} (U : BridgeUniversal S n o)
    (hS : 0 < S) (C : BridgeCircuit S n o) (x : def_bits n) :
    evalCircuit (U.paddedEvaluator hS) (bitsAppend (U.paddedProgram C) x) =
      evalCircuit U.evaluator (bitsAppend (U.compile C) x) := by
  simp only [BridgeUniversal.paddedEvaluator, evalCircuit, Circuit.eval_mapInputs]
  congr 1
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp [BridgeUniversal.paddedProgram, j.isLt]
  | right j =>
    simp

/-- The padded construction uses the same universal interface as the obfuscation compiler. -/
def BridgeUniversal.padded {S n o : ℕ} (U : BridgeUniversal S n o) (hS : 0 < S) :
    def_univ S n o (bridgePaddedProgramWidth S) :=
  ⟨U.paddedEvaluator hS, U.paddedProgram⟩

/-- The named Beneš construction as a uniformity candidate in its padded format. -/
def paddedUniversal (S n o : ℕ) (hS : 0 < S) : def_univ S n o (bridgePaddedProgramWidth S) :=
  (def_univ_construction S n o).padded hS

end Obfuscation

end
