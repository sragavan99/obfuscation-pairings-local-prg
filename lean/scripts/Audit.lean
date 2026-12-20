import Obfuscation

/-!
# Audit of module coverage, labels and axioms

Run as `lake env lean scripts/Audit.lean`. The Python audit reads the output. Each imported project
module below `Obfuscation` produces a `MODULE <source path>` line from the environment's header.
For every label (a `def L : Prop` in `Obfuscation.Statements`) it prints one line

    LABEL <L> <status> axioms=<a,b,…> uses=<L',…>

* `status` is `proved` (only standard axioms), `open` (depends on `sorryAx`), `missing` (no
  `Obfuscation.L`), `mismatch` (`Obfuscation.L` is not a theorem of type exactly `Obfuscation.Statements.L`), or
  `bad` (depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`).
* `uses` lists the other labels whose proofs `Obfuscation.L` reaches through project declarations.

It also prints `CONST <name> <problem>` for project declarations that introduce an axiom,
depend on a non-standard axiom outside the label check, or depend on `sorryAx` outside the
modules `Obfuscation.Proofs.*`. The import loads private declarations as well. It prints
`END` after the last record.
-/

open Lean Meta Elab Command

namespace ObfuscationAudit

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def definingModule? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- Project constants are declared in modules under `Obfuscation`. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  (definingModule? env n).any fun mod => (`Obfuscation).isPrefixOf mod

def labelOf? (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str (.str (.str .anonymous "Obfuscation") "Statements") s =>
    match env.find? n with
    | some (.defnInfo d) => if d.type == .sort .zero then some (.str .anonymous s) else none
    | _ => none
  | _ => none

/-- The constants of the project reachable from `n` (including `n`). -/
partial def reach (env : Environment) (n : Name) (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  match env.find? n with
  | none => return seen
  | some ci =>
    for m in ci.getUsedConstantsAsSet do
      if isOurs env m then
        seen := reach env m seen
    return seen

/-- Proof modules contain label theorems and any named gaps of unfinished proofs. -/
def inProofsModule (env : Environment) (n : Name) : Bool :=
  (definingModule? env n).any fun mod =>
    mod != `Obfuscation.Proofs && (`Obfuscation.Proofs).isPrefixOf mod

def showNames (ns : List Name) : String :=
  ",".intercalate (ns.map toString)

#eval show CommandElabM Unit from do
  let env ← getEnv
  for mod in env.header.moduleNames do
    if mod != `Obfuscation && (`Obfuscation).isPrefixOf mod then
      let path := modToFilePath "." mod "lean"
      logInfo (.ofFormat (.text ("MODULE " ++ path.toString)))
  let projectConstants := env.constants.toList.filter fun (n, _) => isOurs env n
  let mut labels : Array Name := #[]
  for (n, _) in projectConstants do
    if let some l := labelOf? env n then labels := labels.push l
  labels := labels.qsort (·.toString < ·.toString)
  let proofOf (l : Name) : Name := `Obfuscation ++ l
  for l in labels do
    let p := proofOf l
    match env.find? p with
    | none => logInfo m!"LABEL {l} missing axioms= uses="
    | some ci =>
      let okType := isOurs env p && ci.type == mkConst (`Obfuscation.Statements ++ l)
      let isThm := ci matches .thmInfo _
      let axs ← liftCoreM <| collectAxioms p
      let axs := axs.toList
      let used := (reach env p).toList.filterMap fun m =>
        if m != p && labels.any (proofOf · == m) then some (m.replacePrefix `Obfuscation .anonymous)
        else none
      let status :=
        if !(okType && isThm) then "mismatch"
        else if axs.any (fun a => !(standard.contains a) && a != ``sorryAx) then "bad"
        else if axs.contains ``sorryAx then "open"
        else "proved"
      logInfo m!"LABEL {l} {status} axioms={showNames axs} uses={showNames used}"
  for (n, ci) in projectConstants do
    if ci matches .axiomInfo _ then
      logInfo m!"CONST {n} declares-axiom"
      continue
    let axs := (← liftCoreM <| collectAxioms n).toList
    if axs.contains ``sorryAx && !inProofsModule env n then
      logInfo m!"CONST {n} depends-on-sorry"
    if labels.any (proofOf · == n) then continue
    let bad := axs.filter fun a => !(standard.contains a) && a != ``sorryAx
    if !bad.isEmpty then
      logInfo m!"CONST {n} bad-axioms={showNames bad}"
  logInfo "END"

end ObfuscationAudit
