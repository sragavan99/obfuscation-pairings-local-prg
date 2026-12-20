module

public import Obfuscation.Lib.FE1.OrderTerminalTape
public import Obfuscation.Lib.SPRG.TapeWiringLaw

/-!
Outside Lean: Mathlib's `Fin.appendEquiv`, `finProdFinEquiv`, `finSumFinEquiv`,
and PMF bind/map laws; cslib-frontier's bitstring block equivalence and
`PMF.uniformOfFintype_map_equiv`.
Checks that arbitrary supported terminal plans use prefixes of a single fair
bit tape and that the prefix decoder gives exactly the frozen plan's tape law.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Probability
open scoped Cslib.Probability.PMF

/-- A deterministic decoder for a finite fair tape and its exact output law. -/
structure TerminalTapeCodec {T : Type} (law : PMF T) where
  width : ℕ
  read : def_bits width → T
  correct : (uniformBits width).map read = law

namespace TerminalTapeCodec

variable {A B : Type} {p : PMF A} {q : PMF B}

def pure (a : A) : TerminalTapeCodec (PMF.pure a) where
  width := 0
  read := fun _ => a
  correct := PMF.map_const _ _

def map (c : TerminalTapeCodec p) (f : A → B) : TerminalTapeCodec (p.map f) where
  width := c.width
  read := f ∘ c.read
  correct := by rw [← PMF.map_comp, c.correct]

private theorem uniform_split (a b : ℕ) :
    (uniformBits (a + b)).map (Fin.appendEquiv (α := Bool) a b).symm =
      (uniformBits a).bind (fun x => (uniformBits b).map (Prod.mk x)) := by
  change (PMF.uniformOfFintype (def_bits (a + b))).map (Fin.appendEquiv (α := Bool) a b).symm = _
  rw [PMF.uniformOfFintype_map_equiv, ← PMF.uniformOfFintype_prod]
  rfl

def prod (a : TerminalTapeCodec p) (b : TerminalTapeCodec q) :
    TerminalTapeCodec (p.bind fun x => q.map (Prod.mk x)) where
  width := a.width + b.width
  read := (Prod.map a.read b.read) ∘ (Fin.appendEquiv (α := Bool) a.width b.width).symm
  correct := by
    rw [← PMF.map_comp, uniform_split, PMF.map_bind]
    calc
      _ = (uniformBits a.width).bind (fun x =>
          ((uniformBits b.width).map b.read).map (Prod.mk (a.read x))) := by
        apply congrArg ((uniformBits a.width).bind)
        funext x
        rw [PMF.map_comp, PMF.map_comp]
        rfl
      _ = ((uniformBits a.width).map a.read).bind (fun x =>
          ((uniformBits b.width).map b.read).map (Prod.mk x)) := by
        rw [PMF.bind_map]
        rfl
      _ = _ := congrArg₂ (fun (r : PMF A) (s : PMF B) => r.bind (fun x => s.map (Prod.mk x))) a.correct b.correct

def uniformBlocks {ι : Type} [Fintype ι] [DecidableEq ι] {count width : ℕ} (e : ι ≃ Fin count) :
    TerminalTapeCodec (PMF.uniformOfFintype (ι → def_bits width)) where
  width := count * width
  read := (BitString.blocksEquiv.trans (Equiv.arrowCongr e.symm (Equiv.refl _)))
  correct := PMF.uniformOfFintype_map_equiv _

/-- If every plan consumes at most `capacity` bits, draw the same fair word for every plan. -/
def readPrefix (c : TerminalTapeCodec p) {capacity : ℕ} (fits : c.width ≤ capacity)
    (bits : def_bits capacity) : A :=
  c.read (bits ∘ Fin.castLE fits)

theorem readPrefix_law (c : TerminalTapeCodec p) {capacity : ℕ} (fits : c.width ≤ capacity) :
    (uniformBits capacity).map (c.readPrefix fits) = p := by
  change (uniformBits capacity).map (c.read ∘ fun bits j => bits (Fin.castLE fits j)) = _
  rw [← PMF.map_comp, SPRG.uniformBits_map_prefix fits, c.correct]

end TerminalTapeCodec

def terminalSumOrdinal {A B : Type} {a b : ℕ} (α : A ≃ Fin a) (β : B ≃ Fin b) :
    A ⊕ B ≃ Fin (a + b) :=
  (α.sumCongr β).trans finSumFinEquiv

def terminalProductOrdinal {A B : Type} {a b : ℕ} (α : A ≃ Fin a) (β : B ≃ Fin b) :
    A × B ≃ Fin (a * b) :=
  (α.prodCongr β).trans finProdFinEquiv

/-- The finite ordinal used to lay out the quadratic simulation arrays in order. -/
def terminalQuadSlotOrdinal (u v : ℕ) : QuadSimulatorSlot u v ≃ Fin (9 + 9 * (u + v)) :=
  let i := fun (n : ℕ) => Equiv.refl (Fin n)
  let C := quadStackIndexEquiv u v
  let endPart := terminalSumOrdinal (terminalProductOrdinal (i 2) (i u))
    (terminalSumOrdinal (terminalProductOrdinal (i 2) (i v)) (terminalSumOrdinal (i u) (i v)))
  let midPart := terminalSumOrdinal (terminalProductOrdinal (i 2) C) (terminalSumOrdinal C endPart)
  let start := terminalSumOrdinal (terminalProductOrdinal (i 2) (i 3)) (terminalSumOrdinal (i 3) midPart)
  start.trans (finCongr (by omega))

def terminalGuessEquiv (node : SelectionInstructions) :
    def_bits ((node.triples * 2) * node.digitWidth) ≃ (node.Omission → SelectorGuess node.matchingCap) :=
  let digit := BitString.equivFin node.digitWidth
  let ordinal : node.Omission × Fin 2 ≃ Fin (node.triples * 2) := terminalProductOrdinal finProdFinEquiv (Equiv.refl _)
  BitString.blocksEquiv.trans ((Equiv.arrowCongr ordinal.symm (Equiv.refl _)).trans
    ((Equiv.curry node.Omission (Fin 2) (def_bits node.digitWidth)).trans
      (Equiv.piCongrRight fun _ => (finTwoArrowEquiv _).trans (digit.prodCongr digit))))

private theorem terminalUniformInstances (A : Type) (a b : Fintype A) (ha hb : Nonempty A) :
    @PMF.uniformOfFintype A a ha = @PMF.uniformOfFintype A b hb :=
  congrArg₂ (@PMF.uniformOfFintype A) (Subsingleton.elim a b) (Subsingleton.elim ha hb)

def terminalGuessCodec (node : SelectionInstructions) :
    TerminalTapeCodec (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)) where
  width := (node.triples * 2) * node.digitWidth
  read := terminalGuessEquiv node
  correct := by
    classical
    let T := node.Omission → SelectorGuess node.matchingCap
    let E : def_bits ((node.triples * 2) * node.digitWidth) ≃ T := terminalGuessEquiv node
    let : Nonempty T := ⟨E (fun _ => false)⟩
    have h : (uniformBits ((node.triples * 2) * node.digitWidth)).map E = PMF.uniformOfFintype T := by
      exact PMF.uniformOfFintype_map_equiv E
    calc
      _ = _ := h
      _ = _ := by
        unfold selectorShiftLaw
        exact terminalUniformInstances T _ _ _ _

def terminalPlacedOrdinal (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    SelectorPlacedSlot F κ node ≃
      Fin (node.triples * (node.digitBase * node.digitBase * (SelectorPayloadLength F κ * 2))) :=
  let guess : SelectorGuess node.matchingCap ≃ Fin (node.digitBase * node.digitBase) := finProdFinEquiv
  let tail : SelectorPayloadBit F κ × Fin 2 ≃ Fin (SelectorPayloadLength F κ * 2) := finProdFinEquiv
  terminalProductOrdinal finProdFinEquiv (terminalProductOrdinal guess tail)

def terminalSelectorCodec (F : def_pairing) (κ ellP : ℕ) (node : SelectionInstructions) :
    TerminalTapeCodec (selectorSuffixTapeLaw F κ ellP node) := by
  let masks : TerminalTapeCodec (PMF.uniformOfFintype (node.Omission × Fin 3 → def_bits ellP)) :=
    TerminalTapeCodec.uniformBlocks (terminalProductOrdinal finProdFinEquiv (Equiv.refl (Fin 3)))
  let fresh : TerminalTapeCodec (PMF.uniformOfFintype (SelectorPlacedSlot F κ node → def_bits ellP)) :=
    TerminalTapeCodec.uniformBlocks (terminalPlacedOrdinal F κ node)
  let codec := ((terminalGuessCodec node).prod (masks.prod fresh)).map fun (guesses, m, f) =>
    (⟨reshareWordEquiv node.Omission (def_bits ellP) m, guesses, f⟩ : SelectorSuffixTape F κ ellP node)
  exact (show TerminalTapeCodec (selectorSuffixTapeLaw F κ ellP node) from
    { width := codec.width
      read := codec.read
      correct := by
        rw [codec.correct]
        simp only [selectorSuffixTapeLaw, PMF.map_bind, PMF.map_comp]
        rfl })

def terminalSelectorsCodec (F : def_pairing) (κ ellP : ℕ) :
    (nodes : List SelectionInstructions) → TerminalTapeCodec (selectorSuffixTapesLaw F κ ellP nodes)
  | [] => TerminalTapeCodec.pure ()
  | node :: nodes => (terminalSelectorCodec F κ ellP node).prod (terminalSelectorsCodec F κ ellP nodes)

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

def terminalRootCodec : TerminalTapeCodec S.orderRootTapeLaw :=
  TerminalTapeCodec.uniformBlocks (terminalQuadSlotOrdinal (S.plan.firstWidth S.rootLevel) (S.plan.secondWidth S.rootLevel))

def terminalSuffixLevelCodec (level : Fin C.levels) : TerminalTapeCodec (S.orderSuffixLevelTapeLaw level) :=
  (terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (S.plan.instructions.incoming level)).prod
    (TerminalTapeCodec.uniformBlocks (terminalQuadSlotOrdinal (S.plan.firstWidth level) (S.plan.secondWidth level)))

def terminalSuffixCodec : (levels : List (Fin C.levels)) → TerminalTapeCodec (S.orderSuffixTapesLaw levels)
  | [] => TerminalTapeCodec.pure ()
  | level :: levels => (S.terminalSuffixLevelCodec level).prod (terminalSuffixCodec levels)

def terminalTapeCodec : TerminalTapeCodec S.orderTerminalTapeLaw :=
  S.terminalRootCodec.prod (S.terminalSuffixCodec S.orderLaterLevels)

end SetupPlan

end Obfuscation.FE1

end
