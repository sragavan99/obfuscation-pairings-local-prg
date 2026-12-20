module

public import Obfuscation.Defs.OpenPower.Formula
public import Obfuscation.Defs.Formula
import CslibFrontier.Computability.Complexity.Problems.FormulaValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's Boolean formula tokenization, word decoders,
and polynomial-time list and arithmetic composition laws.
Checks the numerical graph operations corresponding to the frozen formula encoding.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev RawRootFormulaAtom := Bool × List Bool
abbrev RawRootFormulaEdge := ℕ × ℕ × RawRootFormulaAtom
abbrev RawRootFormulaGraph := ℕ × List RawRootFormulaEdge

abbrev rawRootFormulaAtomEncoding : RawRootFormulaAtom ↪ List Bool := encProd encBool encBits
abbrev rawRootFormulaEdgeEncoding : RawRootFormulaEdge ↪ List Bool :=
  encProd encUnary (encProd encUnary rawRootFormulaAtomEncoding)
abbrev rawRootFormulaGraphEncoding : RawRootFormulaGraph ↪ List Bool :=
  encProd encUnary (encList rawRootFormulaEdgeEncoding)

def rawRootFormulaAtom {N : ℕ} : FormulaAtom N → RawRootFormulaAtom
  | .constant b => (false, [b == 1])
  | .variable i => (true, encNat i.val)

def rawRootFormulaEdge {N : ℕ} (e : FormulaEdge N) : RawRootFormulaEdge :=
  (e.source, e.target, rawRootFormulaAtom e.label)

def rawRootFormulaGraph {N : ℕ} (g : FormulaGraph N) : RawRootFormulaGraph :=
  (g.vertexCount, g.edges.map rawRootFormulaEdge)

def rootFormulaLeaf (a : RawRootFormulaAtom) : RawRootFormulaGraph := (2, [(0, 1, a)])

def rootFormulaEdgeShift (shift : ℕ) (e : RawRootFormulaEdge) : RawRootFormulaEdge :=
  (shift + e.1, shift + e.2.1, e.2.2)

def rootFormulaAnd (l r : RawRootFormulaGraph) : RawRootFormulaGraph :=
  (l.1 + r.1, l.2 ++ (l.1 - 1, l.1, false, [true]) :: r.2.map (rootFormulaEdgeShift l.1))

def rootFormulaNot (g : RawRootFormulaGraph) : RawRootFormulaGraph :=
  (g.1 + 2, (0, 1, false, [true]) :: g.2.map (rootFormulaEdgeShift 1) ++
    [(g.1, g.1 + 1, false, [true]), (0, g.1 + 1, false, [true])])

theorem rootFormulaAnd_eq {N : ℕ} (p q : def_formula N) :
    rootFormulaAnd (rawRootFormulaGraph (def_formula_graph p)) (rawRootFormulaGraph (def_formula_graph q)) =
      rawRootFormulaGraph (def_formula_graph (.and p q)) := by
  simp only [rootFormulaAnd, rawRootFormulaGraph, def_formula_graph, FormulaGraph.sink, List.map_append,
    List.map_cons, List.map_map]
  rfl

theorem rootFormulaNot_eq {N : ℕ} (p : def_formula N) :
    rootFormulaNot (rawRootFormulaGraph (def_formula_graph p)) = rawRootFormulaGraph (def_formula_graph (.not p)) := by
  simp only [rootFormulaNot, rawRootFormulaGraph, def_formula_graph, List.map_cons, List.map_append, List.map_map]
  rfl

theorem computable_rootFormulaLeaf :
    ComputableInPolyTime rootFormulaLeaf rawRootFormulaAtomEncoding rawRootFormulaGraphEncoding := by
  have e := (const (0 : ℕ) (encOut := encUnary)).prod ((const (1 : ℕ) (encOut := encUnary)).prod
    (id' (encIn := rawRootFormulaAtomEncoding)))
  exact (const 2).prod (cons' e (const []))

theorem computable_rootFormulaEdgeShift :
    ComputableInPolyTime (fun p : ℕ × RawRootFormulaEdge => rootFormulaEdgeShift p.1 p.2)
      (encProd encUnary rawRootFormulaEdgeEncoding) rawRootFormulaEdgeEncoding := by
  have shift := fst encUnary rawRootFormulaEdgeEncoding
  have edge := snd encUnary rawRootFormulaEdgeEncoding
  exact (unary_add' shift edge.fst').prod ((unary_add' shift edge.snd'.fst').prod edge.snd'.snd')

theorem computable_rootFormulaAnd :
    ComputableInPolyTime (fun p : RawRootFormulaGraph × RawRootFormulaGraph => rootFormulaAnd p.1 p.2)
      (encProd rawRootFormulaGraphEncoding rawRootFormulaGraphEncoding) rawRootFormulaGraphEncoding := by
  have left := fst rawRootFormulaGraphEncoding rawRootFormulaGraphEncoding
  have right := snd rawRootFormulaGraphEncoding rawRootFormulaGraphEncoding
  have join := (unary_sub' left.fst' (const 1)).prod
    (left.fst'.prod (const (false, [true]) (encOut := rawRootFormulaAtomEncoding)))
  have shifted := mapWith computable_rootFormulaEdgeShift left.fst' right.snd'
  exact (unary_add' left.fst' right.fst').prod (listAppend' left.snd' (cons' join shifted))

theorem computable_rootFormulaNot :
    ComputableInPolyTime rootFormulaNot rawRootFormulaGraphEncoding rawRootFormulaGraphEncoding := by
  have graph := id' (encIn := rawRootFormulaGraphEncoding)
  have count := graph.fst'
  have sink := unary_add' count (const 1)
  have atom := const (false, [true]) (encIn := rawRootFormulaGraphEncoding) (encOut := rawRootFormulaAtomEncoding)
  have leave := count.prod (sink.prod atom)
  have direct := (const (0 : ℕ) (encOut := encUnary)).prod (sink.prod atom)
  have shifted := mapWith computable_rootFormulaEdgeShift (const 1) graph.snd'
  have rest := listAppend' shifted (cons' leave (cons' direct (const [])))
  exact (unary_add' count (const 2)).prod (cons' (const (0, 1, false, [true])) rest)

abbrev RawRootFormulaStack := List RawRootFormulaGraph
abbrev rawRootFormulaStackEncoding : RawRootFormulaStack ↪ List Bool := encList rawRootFormulaGraphEncoding

def rootFormulaZero : RawRootFormulaGraph := (0, [])

def rootFormulaStep (stack : RawRootFormulaStack) (token : List Bool) : RawRootFormulaStack :=
  if token.getD 0 false then
    if token.getD 1 false then
      rootFormulaAnd (stack.getD 0 rootFormulaZero) (stack.getD 1 rootFormulaZero) :: stack.drop 2
    else rootFormulaNot (stack.getD 0 rootFormulaZero) :: stack.drop 1
  else
    let atom := if token.getD 1 false then (true, token.drop 2)
      else (false, [token.getD 2 false])
    rootFormulaLeaf atom :: stack

theorem computable_rootFormulaStep :
    ComputableInPolyTime (fun p : RawRootFormulaStack × List Bool => rootFormulaStep p.1 p.2)
      (encProd rawRootFormulaStackEncoding encBits) rawRootFormulaStackEncoding := by
  have stack := fst rawRootFormulaStackEncoding encBits
  have token := snd rawRootFormulaStackEncoding encBits
  have a := listGetDWithInput stack (const 0) rootFormulaZero
  have b := listGetDWithInput stack (const 1) rootFormulaZero
  have low := bitsGetDWithInput token (const 0) false
  have high := bitsGetDWithInput token (const 1) false
  have and := cons' (computable_rootFormulaAnd.comp (a.prod b)) (listDropWithInput stack (const 2))
  have not := cons' (computable_rootFormulaNot.comp a) (listDropWithInput stack (const 1))
  have atomVar := (const true (encOut := encBool)).prod (bitsDropWithInput token (const 2))
  have literal := (const false (encOut := encBool)).prod (bitsCons (bitsGetDWithInput token (const 2) false) (const []))
  exact low.ite (high.ite and not) (cons' (computable_rootFormulaLeaf.comp (high.ite atomVar literal)) stack)

theorem rootFormulaStack_of_formula {N : ℕ} (φ : def_formula N) (stack : RawRootFormulaStack) :
    ((OpenPower.formulaSyntax φ).tokens.map encFormulaToken).reverse.foldl rootFormulaStep stack =
      rawRootFormulaGraph (def_formula_graph φ) :: stack := by
  induction φ generalizing stack with
  | leaf atom => cases atom <;> rfl
  | and p q hp hq =>
    change ((FormulaToken.and :: ((OpenPower.formulaSyntax p).tokens ++ (OpenPower.formulaSyntax q).tokens)).map
      encFormulaToken).reverse.foldl rootFormulaStep stack = _
    simp only [List.map_cons, List.map_append, List.reverse_cons, List.reverse_append, List.foldl_append, hq, hp,
      List.foldl_cons, List.foldl_nil]
    change rootFormulaAnd (rawRootFormulaGraph (def_formula_graph p))
      (rawRootFormulaGraph (def_formula_graph q)) :: stack = _
    rw [rootFormulaAnd_eq]
  | not p hp =>
    change ((FormulaToken.not :: (OpenPower.formulaSyntax p).tokens).map encFormulaToken).reverse.foldl
      rootFormulaStep stack = _
    simp only [List.map_cons, List.reverse_cons, List.foldl_append, hp, List.foldl_cons, List.foldl_nil]
    change rootFormulaNot (rawRootFormulaGraph (def_formula_graph p)) :: stack = _
    rw [rootFormulaNot_eq]

private def rootFormulaGraphFits (b : ℕ) (g : RawRootFormulaGraph) : Prop :=
  ∀ e ∈ g.2, e.1 ≤ g.1 ∧ e.2.1 ≤ g.1 ∧ e.2.2.2.length ≤ b

private theorem rootFormulaAnd_fits {b : ℕ} {l r : RawRootFormulaGraph} (h : 1 ≤ b)
    (hl : rootFormulaGraphFits b l) (hr : rootFormulaGraphFits b r) : rootFormulaGraphFits b (rootFormulaAnd l r) := by
  intro e he
  simp only [rootFormulaAnd, List.mem_append, List.mem_cons, List.mem_map] at he
  rcases he with he | rfl | ⟨entry, hm, rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hl e he
    exact ⟨h₁.trans (Nat.le_add_right ..), h₂.trans (Nat.le_add_right ..), h₃⟩
  · simp only [rootFormulaAnd, List.length_cons, List.length_nil]
    omega
  · obtain ⟨h₁, h₂, h₃⟩ := hr entry hm
    exact ⟨Nat.add_le_add_left h₁ _, Nat.add_le_add_left h₂ _, h₃⟩

private theorem rootFormulaNot_fits {b : ℕ} {g : RawRootFormulaGraph} (h : 1 ≤ b)
    (hg : rootFormulaGraphFits b g) : rootFormulaGraphFits b (rootFormulaNot g) := by
  intro e he
  simp only [rootFormulaNot, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
  rcases he with (rfl | ⟨entry, hm, rfl⟩) | rfl | rfl
  · change 0 ≤ g.1 + 2 ∧ 1 ≤ g.1 + 2 ∧ 1 ≤ b
    exact ⟨by omega, by omega, h⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hg entry hm
    exact ⟨by simpa only [rootFormulaEdgeShift, rootFormulaNot] using (show 1 + entry.1 ≤ g.1 + 2 by omega),
      by simpa only [rootFormulaEdgeShift, rootFormulaNot] using (show 1 + entry.2.1 ≤ g.1 + 2 by omega), h₃⟩
  · change g.1 ≤ g.1 + 2 ∧ g.1 + 1 ≤ g.1 + 2 ∧ 1 ≤ b
    exact ⟨by omega, by omega, h⟩
  · change 0 ≤ g.1 + 2 ∧ g.1 + 1 ≤ g.1 + 2 ∧ 1 ≤ b
    exact ⟨by omega, by omega, h⟩

private theorem rootFormulaStep_fits (b : ℕ) (stack : RawRootFormulaStack) (token : List Bool)
    (h : 1 ≤ b) (hw : token.length ≤ b) (hs : ∀ g ∈ stack, rootFormulaGraphFits b g) :
    ∀ g ∈ rootFormulaStep stack token, rootFormulaGraphFits b g := by
  have lookup (i : ℕ) : rootFormulaGraphFits b (stack.getD i rootFormulaZero) := by
    rw [List.getD_eq_getElem?_getD]
    by_cases fit : i < stack.length
    · rw [List.getElem?_eq_getElem fit, Option.getD_some]
      exact hs _ (List.getElem_mem ..)
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt fit), Option.getD_none]
      simp [rootFormulaGraphFits, rootFormulaZero]
  intro g hg
  unfold rootFormulaStep at hg
  split at hg
  · split at hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact rootFormulaAnd_fits h (lookup 0) (lookup 1)
      · exact hs _ (List.mem_of_mem_drop hg)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact rootFormulaNot_fits h (lookup 0)
      · exact hs _ (List.mem_of_mem_drop hg)
  · rcases List.mem_cons.mp hg with rfl | hg
    · intro edge hm
      rw [rootFormulaLeaf, List.mem_singleton] at hm
      subst edge
      refine ⟨(show 0 ≤ 2 by decide), (show 1 ≤ 2 by decide), ?_⟩
      split
      · exact (List.length_drop ..).trans_le (Nat.sub_le ..) |>.trans hw
      · exact h
    · exact hs _ hg

private def rootFormulaStackMass (stack : RawRootFormulaStack) : ℕ :=
  (stack.map fun g => g.1 + g.2.length + 1).sum

private theorem rootFormulaStep_mass (stack : RawRootFormulaStack) (word : List Bool) :
    rootFormulaStackMass (rootFormulaStep stack word) ≤ rootFormulaStackMass stack + 6 := by
  unfold rootFormulaStep
  split
  · split
    · rcases stack with _ | ⟨g, _ | ⟨h, tail⟩⟩ <;>
        simp [rootFormulaStackMass, rootFormulaAnd, rootFormulaZero] <;> omega
    · rcases stack with _ | ⟨g, tail⟩
      · simp [rootFormulaStackMass, rootFormulaNot, rootFormulaZero]
      · simp [rootFormulaStackMass, rootFormulaNot] ; omega
  · simp [rootFormulaStackMass, rootFormulaLeaf]
    omega

private theorem rootFormulaStack_length (stack : RawRootFormulaStack) : stack.length ≤ rootFormulaStackMass stack := by
  induction stack with
  | nil => rfl
  | cons g tail ih =>
    simp only [rootFormulaStackMass, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem rootFormulaStack_graph_mass {g : RawRootFormulaGraph} {stack : RawRootFormulaStack} (h : g ∈ stack) :
    g.1 + g.2.length + 1 ≤ rootFormulaStackMass stack := by
  induction stack with
  | nil => cases h
  | cons a tail ih =>
    simp only [rootFormulaStackMass, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have hsmall := ih h
      unfold rootFormulaStackMass at hsmall
      omega

private def rootFormulaStackCap (mass tokenWidth : ℕ) : ℕ :=
  mass * (2 * (2 * mass + 1 + mass * (2 * (4 * mass + tokenWidth + 5) + 1)) + 1)

private theorem rootFormulaStack_bound (stack : RawRootFormulaStack) (mass tokenWidth : ℕ)
    (hMass : rootFormulaStackMass stack ≤ mass) (hFits : ∀ g ∈ stack, rootFormulaGraphFits tokenWidth g) :
    (rawRootFormulaStackEncoding stack).length ≤ rootFormulaStackCap mass tokenWidth := by
  unfold rootFormulaStackCap
  apply length_encList_le_mul rawRootFormulaGraphEncoding ((rootFormulaStack_length stack).trans hMass)
  intro g hg
  have hGraph := (rootFormulaStack_graph_mass hg).trans hMass
  have hCount : g.1 ≤ mass := by omega
  have hEdges : g.2.length ≤ mass := by omega
  have hEdgeEncoding := length_encList_le_mul rawRootFormulaEdgeEncoding hEdges (b := 4 * mass + tokenWidth + 5)
    (fun e he => by
      obtain ⟨source, target, payload⟩ := hFits g hg e he
      simp only [rawRootFormulaEdgeEncoding, rawRootFormulaAtomEncoding, Cslib.Encoding.length_encProd,
        encUnary_apply, List.length_replicate, encBool_apply, List.length_singleton, encBits_apply]
      omega)
  simp only [rawRootFormulaGraphEncoding, Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
  omega

def rootFormulaStack (tokens : List (List Bool)) : RawRootFormulaStack :=
  tokens.reverse.foldl rootFormulaStep []

theorem computable_rootFormulaStack :
    ComputableInPolyTime rootFormulaStack (encList encBits) rawRootFormulaStackEncoding := by
  let width (tokens : List (List Bool)) := (encList encBits tokens).length
  have bound : PolyBounded width (fun tokens => rootFormulaStackCap (6 * width tokens) (width tokens + 1)) := by
    have length : PolyBounded width width := .self
    have mass := (PolyBounded.const 6).mul length
    have token := length.add (.const 1)
    exact mass.mul (((PolyBounded.const 2).mul (((PolyBounded.const 2).mul mass).add (.const 1) |>.add
      (mass.mul (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul mass).add token |>.add (.const 5))).add
        (.const 1))))).add (.const 1))
  refine (foldl_spec (listReverse encBits) (const []) computable_rootFormulaStep
    (fun tokens consumed stack => rootFormulaStackMass stack ≤ 6 * consumed.length ∧
      ∀ g ∈ stack, rootFormulaGraphFits (width tokens + 1) g)
    (fun _ => by simp [rootFormulaStackMass]) ?_ bound ?_).1
  · intro tokens consumed stack token hprefix hstate
    have member : token ∈ tokens := List.mem_reverse.mp (hprefix.subset (by simp))
    have hToken := SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) tokens token member
    refine ⟨?_, rootFormulaStep_fits _ _ _ (by omega) (hToken.trans (Nat.le_add_right ..)) hstate.2⟩
    simp only [List.length_append, List.length_singleton]
    have step := rootFormulaStep_mass stack token
    have h := hstate.1
    omega
  · intro tokens consumed stack hprefix hstate
    have hLen : consumed.length ≤ width tokens := by
      apply hprefix.length_le.trans
      rw [List.length_reverse]
      exact SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) tokens
    exact rootFormulaStack_bound stack _ _ (hstate.1.trans (Nat.mul_le_mul_left 6 hLen)) hstate.2

def rootFormulaGraphFromWord (word : List Bool) : RawRootFormulaGraph :=
  (rootFormulaStack (frames word)).getD 0 rootFormulaZero

theorem computable_rootFormulaGraphFromWord :
    ComputableInPolyTime rootFormulaGraphFromWord encBits rawRootFormulaGraphEncoding :=
  listGetDWithInput (computable_rootFormulaStack.comp computableInPolyTime_frames) (const 0) rootFormulaZero

theorem rootFormulaGraphFromWord_eq {N : ℕ} (φ : def_formula N) :
    rootFormulaGraphFromWord (OpenPower.formulaWord φ) = rawRootFormulaGraph (def_formula_graph φ) := by
  unfold rootFormulaGraphFromWord OpenPower.formulaWord rootFormulaStack
  rw [encFormula_apply, frames_encList, rootFormulaStack_of_formula, List.getD_cons_zero]

abbrev RawRootDescriptorInput := RawRootFormulaGraph × ℕ × ℕ × ℕ
abbrev rawRootDescriptorInputEncoding : RawRootDescriptorInput ↪ List Bool :=
  encProd rawRootFormulaGraphEncoding (encProd encUnary (encProd encUnary encUnary))

def rootFormulaMoveSink (vertices width index : ℕ) : ℕ :=
  if index = vertices - 1 then width - 1 else index

theorem computable_rootFormulaMoveSink {α : Type} {enc : α ↪ List Bool} {vertices width index : α → ℕ}
    (hv : ComputableInPolyTime vertices enc encUnary) (hw : ComputableInPolyTime width enc encUnary)
    (hi : ComputableInPolyTime index enc encUnary) :
    ComputableInPolyTime (fun p => rootFormulaMoveSink (vertices p) (width p) (index p)) enc encUnary :=
  ite_decide (decide_eq' hi (unary_sub' hv (const 1))) (unary_sub' hw (const 1)) hi

def rootFormulaEdgeMatches (p : RawRootDescriptorInput) (e : RawRootFormulaEdge) : Bool :=
  rootFormulaMoveSink p.1.1 p.2.1 e.1 == p.2.2.1 &&
    rootFormulaMoveSink p.1.1 p.2.1 e.2.1 == p.2.2.2

theorem computable_rootFormulaEdgeMatches :
    ComputableInPolyTime (fun p : RawRootDescriptorInput × RawRootFormulaEdge => rootFormulaEdgeMatches p.1 p.2)
      (encProd rawRootDescriptorInputEncoding rawRootFormulaEdgeEncoding) encBool := by
  have pos := fst rawRootDescriptorInputEncoding rawRootFormulaEdgeEncoding
  have edge := snd rawRootDescriptorInputEncoding rawRootFormulaEdgeEncoding
  have move {index : RawRootDescriptorInput × RawRootFormulaEdge → ℕ}
      (h : ComputableInPolyTime index (encProd rawRootDescriptorInputEncoding rawRootFormulaEdgeEncoding) encUnary) :=
    computable_rootFormulaMoveSink pos.fst'.fst' pos.snd'.fst' h
  have first := unary_beq (move edge.fst') pos.snd'.snd'.fst'
  have second := unary_beq (move edge.snd'.fst') pos.snd'.snd'.snd'
  exact bool_and.comp (first.prod second)

def rootFormulaDescriptor (p : RawRootDescriptorInput) : RawRootFormulaAtom :=
  let row := p.2.2.1
  let col := p.2.2.2
  if row = col then (false, [true])
  else if row < col then ((p.1.2.find? (rootFormulaEdgeMatches p)).map (fun e => e.2.2)).getD (false, [false])
  else (false, [false])

theorem computable_rootFormulaDescriptor :
    ComputableInPolyTime rootFormulaDescriptor rawRootDescriptorInputEncoding rawRootFormulaAtomEncoding := by
  have p := id' (encIn := rawRootDescriptorInputEncoding)
  have row := p.snd'.snd'.fst'
  have col := p.snd'.snd'.snd'
  have edge := findWithInput p.fst'.snd' computable_rootFormulaEdgeMatches
  have read := (snd rawRootDescriptorInputEncoding rawRootFormulaEdgeEncoding).snd'.snd'
  have default := const (false, [false]) (encIn := rawRootDescriptorInputEncoding) (encOut := rawRootFormulaAtomEncoding)
  have found := optionElimWithInput (body := fun _ (e : RawRootFormulaEdge) => e.2.2) edge default read
  have value := (decide_eq' row col).ite' (const (false, [true])) ((unary_lt' row col).ite' found default)
  refine value.of_enc_eq fun p => congrArg rawRootFormulaAtomEncoding ?_
  simp only [rootFormulaDescriptor, decide_eq_true_eq]
  split
  · rfl
  · split
    · cases p.1.2.find? (rootFormulaEdgeMatches p) <;> rfl
    · rfl

theorem rootFormulaDescriptor_eq {N n : ℕ} (φ : def_formula N) (fits : φ.vertexCount ≤ n + 2)
    (row : Fin (n + 1)) (col : Fin (n + 2)) :
    rootFormulaDescriptor (rawRootFormulaGraph (def_formula_graph φ), n + 2, row.val, col.val) =
      rawRootFormulaAtom (formulaSystemDesc φ n fits row col) := by
  by_cases eq : row.val = col.val
  · simp [rootFormulaDescriptor, formulaSystemDesc, eq, rawRootFormulaAtom]
  · by_cases lt : row.val < col.val
    · simp only [rootFormulaDescriptor, formulaSystemDesc, FormulaGraph.pad, rawRootFormulaGraph, eq, lt,
        ite_true, ite_false, List.find?_map, Function.comp_def, rootFormulaEdgeMatches, rootFormulaMoveSink,
        FormulaGraph.sink, rawRootFormulaEdge]
      let move (i : ℕ) := if i = (def_formula_graph φ).vertexCount - 1 then n + 2 - 1 else i
      let accepts (e : FormulaEdge N) := move e.source == row.val && move e.target == col.val
      have compare (found : Option (FormulaEdge N)) :
          ((found.map rawRootFormulaEdge).map (fun e => e.2.2)).getD (false, [false]) =
            rawRootFormulaAtom (match found.map (fun e => FormulaEdge.mk (move e.source) (move e.target) e.label) with
              | some e => e.label
              | none => .constant 0) := by cases found <;> rfl
      exact compare ((def_formula_graph φ).edges.find? accepts)
    · simp [rootFormulaDescriptor, formulaSystemDesc, eq, lt, rawRootFormulaAtom]

end Obfuscation.FE1

end
