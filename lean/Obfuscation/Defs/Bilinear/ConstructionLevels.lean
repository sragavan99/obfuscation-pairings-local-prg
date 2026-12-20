module

public import Obfuscation.Defs.Bilinear.ConstructionDecoding
public import Obfuscation.Defs.Bilinear.Realisation

/-!
Provenance: new-here — `cor:descents` (b)(3)–(5).

The list layout at each level comes from the public forest. Each member has
its own range in each concatenated list, including a constant 1 on each side.
Subtraction links are located by node address and preserve the root number.
The member address maps come from the public tuple of template maps. The same
coefficient plan is used for all arrays and weights. The reader looks up the
node and cell of a root product or weighted term by their public codes.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- Assemble the public list layout from the ordered members of one forest level. -/
def RealisationLayout.ofLevelNodes {k M roots n : ℕ} (s : Schedule k)
    (nodes : List (ForestNodeShape k M roots n)) : RealisationLayout k M :=
  { count := nodes.length
    round := fun i => (nodes.get i).round
    width := fun i => s.B M (nodes.get i).round
    shape := fun i => (nodes.get i).shape
    subtraction := fun i =>
      (List.finRange nodes.length).find? fun j =>
        decide ((nodes.get j).address = (nodes.get i).address.child .subtraction) }

/-- Read the bilinear form at a node address and cell code in this level's layout. -/
def RealisationLayout.readCell {k M m roots n : ℕ} (L : RealisationLayout k M)
    (s : Schedule k) (a : Fin L.count → Addresses k M m)
    (address : Fin L.count → ForestAddress roots n)
    (plan : RealisationPlan L s a) (E : L.States m) (addr : ForestAddress roots n)
    (code : List ℕ) : ℤ :=
  let i? := (List.finRange L.count).find? fun i => decide (address i = addr)
  i?.elim 0 fun i =>
    (((L.shape i).cells (L.width i)).find? (fun cell => cell.code == code)).elim 0 fun cell =>
      bilinearValue (L.firstValue E) (plan.coeff i cell) (L.secondValue s a E)

namespace ConstructionInputs

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)

def levelShapes (hA : c.schedule.Admissible) (t : ℕ) :
    List (ForestNodeShape k M c.rootCount c.pBits) :=
  (c.forestShape hA).filter (fun node => decide (node.address.level = t))

def levelLayout (hA : c.schedule.Admissible) (t : ℕ) : RealisationLayout k M :=
  RealisationLayout.ofLevelNodes c.schedule (c.levelShapes hA t)

/-- The map for a level member follows its root number in the public layout. -/
def levelAddresses (hA : c.schedule.Admissible) (t : ℕ) :
    Fin (c.levelLayout hA t).count → Addresses k M m :=
  fun i => c.rootAddresses ((c.levelShapes hA t).get i).address.root

def levelFamily (hA : c.schedule.Admissible) (t : ℕ)
    (E : (c.levelLayout hA t).States m) : List c.Node :=
  let L := c.levelLayout hA t
  List.ofFn fun i : Fin L.count =>
    ⟨L.round i, ((c.levelShapes hA t).get i).address, (E i).val⟩

def levelReader (hA : c.schedule.Admissible)
    (plan : ∀ t, RealisationPlan (c.levelLayout hA t) c.schedule (c.levelAddresses hA t))
    (E : ∀ t, (c.levelLayout hA t).States m) : c.LevelReader :=
  fun t =>
    (c.levelLayout hA t).readCell c.schedule (c.levelAddresses hA t)
      (fun i => ((c.levelShapes hA t).get i).address) (plan t) (E t)

end ConstructionInputs

end Obfuscation.Bilinear

end
