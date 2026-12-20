module

public import Obfuscation.Lib.FE1.TerminalInstructionMachine
public import Obfuscation.Lib.FE1.TerminalLayoutAdviceBounds
public import Obfuscation.Lib.FE1.TerminalMachineCircuits
import CslibFrontier.Foundations.Data.BitString.List

/-!
Outside Lean: cslib-frontier's `ComputableInPolyTime.polyBounded_length`,
`length_encNat_le_self`, and
`BitString.ofFn_ofList_eq_take`; Mathlib's polynomial evaluation laws.
Checks a polynomial width and gate reserve for the live padded instruction
word, uniformly over the instance and the wired input.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib Cslib.Encoding Turing.MultiTapeTM Polynomial

variable {C : Configuration} {I : Instance}

private def terminalSeedPointerCost {R : Type*} [Semiring R] (b : R) : R :=
  terminalAdvicePairCost (terminalAdviceListCost 5 b) 1

private def terminalLiteralsCost {R : Type*} [Semiring R] (b : R) : R :=
  terminalAdviceListCost b (terminalAdviceListCost b (terminalAdviceListCost b
    (terminalAdviceListCost b (terminalSeedPointerCost b))))

private def terminalSeedsCost {R : Type*} [Semiring R] (b : R) : R :=
  terminalAdviceListCost ((((2 * b) * b) * b) * b) (terminalSeedPointerCost b)

private def terminalInstructionAdviceCost {R : Type*} [Semiring R] (b layout forest : R) : R :=
  terminalAdvicePairCost (terminalAdvicePairCost forest layout)
    (terminalAdvicePairCost (terminalAdvicePairCost (terminalLiteralsCost b) (terminalSeedsCost b))
      (terminalAdvicePairCost b b))

private theorem terminalSeedPointer_length_le {q shares types m b : ℕ}
    (hShare : shares ≤ b) (hTypes : types ≤ b) (hM : Routing.M q ≤ b) (hm : m ≤ b)
    {p : BitPointer} (hp : p ∈ seedPointers q shares types m) :
    (rawPointerEncoding p.raw).length ≤ terminalSeedPointerCost b := by
  simp only [seedPointers, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  obtain ⟨u, hu, a, ha, j, hj, i, hi, hsign⟩ := hp
  rcases hsign with rfl | rfl <;>
    (unfold terminalSeedPointerCost rawPointerEncoding BitPointer.raw
     apply terminalAdvicePair_length_le
     · apply terminalAdviceList_length_le encNat (b := b) (by simp)
       intro field hf
       apply (length_encNat_le_self field).trans
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
       rcases hf with rfl | rfl | rfl | rfl | rfl <;> omega
     · simp only [Turing.MultiTapeTM.encBool_apply, List.length_singleton, le_refl])

private theorem seedPointers_length_eq (q shares types m : ℕ) :
    (seedPointers q shares types m).length = (((2 * m) * Routing.M q) * types) * shares := by
  unfold seedPointers
  have flatLength {f : ℕ → List BitPointer} {K : ℕ} (hf : ∀ i, (f i).length = K) (n : ℕ) :
      ((List.range n).flatMap f).length = K * n := by
    simp [List.length_flatMap, hf, Nat.mul_comm]
  have hBits (u a j : ℕ) : ((List.range m).flatMap fun i =>
      [BitPointer.seed u a j i false, BitPointer.seed u a j i true]).length = 2 * m :=
    flatLength (f := fun i => [BitPointer.seed u a j i false, BitPointer.seed u a j i true]) (fun _ => rfl) m
  have hCols (u a : ℕ) : ((List.range (Routing.M q)).flatMap fun j =>
      (List.range m).flatMap fun i => [BitPointer.seed u a j i false, BitPointer.seed u a j i true]).length =
        (2 * m) * Routing.M q := flatLength (hBits u a) _
  have hTypes (u : ℕ) : ((List.range types).flatMap fun a => (List.range (Routing.M q)).flatMap fun j =>
      (List.range m).flatMap fun i => [BitPointer.seed u a j i false, BitPointer.seed u a j i true]).length =
        ((2 * m) * Routing.M q) * types := flatLength (hCols u) _
  exact flatLength hTypes shares

private theorem terminalSeedTable_length_le {b : ℕ} (h : TerminalAdviceDimensions C I b) :
    (encList rawPointerEncoding ((seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)).map
      BitPointer.raw)).length ≤ terminalSeedsCost b := by
  have hShare : C.shares I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hTypes : C.matrixTypes I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hM : Routing.M (C.gridLog I) ≤ b := h.side
  unfold terminalSeedsCost
  apply terminalAdviceList_length_le rawPointerEncoding
  · rw [List.length_map, seedPointers_length_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h.native) hM) hTypes) hShare
  · intro p hp
    obtain ⟨seed, hs, rfl⟩ := List.mem_map.mp hp
    exact terminalSeedPointer_length_le hShare hTypes hM h.native hs

private theorem terminalLiteralTable_length_le {b : ℕ} (h : TerminalAdviceDimensions C I b) :
    (TerminalLiteralTableEncoding (terminalLiteralTable
      (rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
        (C.formulaBound I) C.generator.arity (C.nativeLength I)))).length ≤ terminalLiteralsCost b := by
  have hShare : C.shares I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hTypes : C.matrixTypes I ≤ b := (le_publicWorkUnit (C := C) (I := I) (by simp [publicWorkUnits])).trans h.unit
  have hM : Routing.M (C.gridLog I) ≤ b := h.side
  have hLevels : 6 * C.generator.arity ≤ b := h.levels
  unfold TerminalLiteralTableEncoding TerminalRootLiteralTableEncoding terminalLiteralTable terminalRootLiteralTable
    terminalLiteralsCost
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using h.roots)
  intro root hr
  obtain ⟨root, rfl⟩ := List.mem_ofFn.mp hr
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hLevels)
  intro round hround
  obtain ⟨round, rfl⟩ := List.mem_ofFn.mp hround
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using h.native)
  intro bit hb
  obtain ⟨bit, rfl⟩ := List.mem_ofFn.mp hb
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hM)
  intro col hc
  obtain ⟨col, rfl⟩ := List.mem_ofFn.mp hc
  exact terminalSeedPointer_length_le hShare hTypes hM h.native (rootLiterals_mem_seedPointers ..)

private theorem terminalInstructionAdvice_length_le {b layout forest : ℕ} (h : TerminalAdviceDimensions C I b)
    (hk : 0 < C.levels)
    (hl : (TerminalLayoutAdviceEncoding (terminalLayoutAdvice C I hk)).length ≤ layout)
    (hf : (TerminalLiveLevelAdviceEncoding (terminalLiveLevelAdvice C I hk)).length ≤ forest) :
    (TerminalInstructionAdviceEncoding (terminalInstructionAdvice C I hk)).length ≤
      terminalInstructionAdviceCost b layout forest := by
  let s := constructionSchedule hk C.alpha_pos
  have hw : s.B (C.matrixSide I) (firstRound hk) ≤ b :=
    (s.B_first_le (C.matrixSide I) (Nat.two_pow_pos _) (constructionAdmissible hk C.alpha_pos C.alpha_lt_one) hk).trans h.side
  unfold TerminalInstructionAdviceEncoding terminalInstructionAdviceCost terminalInstructionAdvice
  exact terminalAdvicePair_length_le _ _ (terminalAdvicePair_length_le _ _ hf hl)
    (terminalAdvicePair_length_le _ _
      (terminalAdvicePair_length_le _ _ (terminalLiteralTable_length_le h) (terminalSeedTable_length_le h))
      (terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le hw) (terminalAdviceUnary_length_le h.orderBits)))

private theorem exists_terminalInstructionAdviceBounds (C : Configuration) (valid : C.Valid) :
    ∃ advice wired : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ hk : 0 < C.levels,
      let Y := I.innerY C.generator C.compression C.constants
      (TerminalInstructionAdviceEncoding (terminalInstructionAdvice C I hk)).length ≤ advice.eval Y ∧
        C.terminalWiringInputWidth I ≤ wired.eval Y := by
  obtain ⟨base, hbase⟩ := exists_terminalAdviceDimensions C valid
  obtain ⟨layout, forest, hlayout⟩ := exists_terminalLayoutAdviceBounds C valid
  refine ⟨terminalInstructionAdviceCost base layout forest, base, fun I shape hk => ?_⟩
  obtain ⟨hl, hf⟩ := hlayout I shape hk
  have h := hbase I shape
  have ha := terminalInstructionAdvice_length_le h hk hl hf
  simpa only [terminalInstructionAdviceCost, terminalLiteralsCost, terminalSeedsCost, terminalSeedPointerCost,
    terminalAdviceListCost, terminalAdvicePairCost, eval_add, eval_mul, eval_one, eval_ofNat] using And.intro ha h.wired

private def terminalInstructionOutputBound {R : Type*} [Semiring R] (c d : ℕ) (advice wired : R) : R :=
  (c : R) * (2 * advice + wired + 2) ^ d

private def terminalInstructionGateBound {R : Type*} [Semiring R] (c d : ℕ) (advice wired output : R) : R :=
  output * ((c : R) * (4 * advice + 2 * output + wired + 4) ^ d + 2)

theorem exists_terminalInstructionCompiler (C : Configuration) (valid : C.Valid) :
    ∃ width reserve : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ hk : 0 < C.levels,
      let Y := I.innerY C.generator C.compression C.constants
      let word := fun data : TerminalWiringData C I => (publicPlan C I (C.rows I data.1) hk).instructions.word
      (∀ data, (word data).length ≤ width.eval Y) ∧
      QuadComputes terminalWiringSource (fun data => BitString.ofList (width.eval Y) (word data)) (reserve.eval Y) := by
  obtain ⟨advice, wired, bounds⟩ := exists_terminalInstructionAdviceBounds C valid
  obtain ⟨a, b, hl⟩ := (terminalLiveInstructionWord_polyTime C.levels).polyBounded_length.exists_le
  obtain ⟨c, d, compile⟩ := exists_terminalMachineCircuits (terminalLiveInstructionWord_polyTime C.levels)
  let width := terminalInstructionOutputBound a b advice wired
  refine ⟨width, terminalInstructionGateBound c d advice wired width, fun I shape hk => ?_⟩
  intro Y word
  obtain ⟨ha, hn⟩ := bounds I shape hk
  have hWidth (data : TerminalWiringData C I) : (word data).length ≤ width.eval Y := by
    have h := hl (terminalInstructionNativeInput hk data)
    let len := (TerminalInstructionAdviceEncoding (terminalInstructionAdvice C I hk)).length
    have hInput : (TerminalInstructionInputEncoding (terminalInstructionNativeInput hk data)).length =
        2 * len + 1 + C.terminalWiringInputWidth I := by
      change ((encProd TerminalInstructionAdviceEncoding Turing.MultiTapeTM.encBits)
        (terminalInstructionAdvice C I hk, List.ofFn (terminalWiringSource data))).length = _
      rw [length_encProd, Turing.MultiTapeTM.encBits_apply, List.length_ofFn]
    rw [hInput, terminalLiveInstructionWord_eq, Turing.MultiTapeTM.encBits_apply] at h
    refine h.trans ?_
    simp only [width, terminalInstructionOutputBound, eval_mul, eval_pow, eval_natCast, eval_add, eval_ofNat, Nat.cast_id]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    have hLen : len ≤ advice.eval Y := ha
    change C.terminalWiringInputWidth I ≤ wired.eval Y at hn
    omega
  refine ⟨hWidth, ?_⟩
  obtain ⟨D, hD, hEval⟩ := compile (terminalInstructionAdvice C I hk) (C.terminalWiringInputWidth I) (width.eval Y)
  have hid : QuadComputes (terminalWiringSource (C := C) (I := I)) terminalWiringSource 0 := QuadComputes.project id
  let cost := (terminalInstructionGateBound c d advice wired width).eval Y
  have hCost : D.size ≤ cost := by
    refine hD.trans ?_
    simp only [cost, terminalInstructionGateBound, eval_mul, eval_pow, eval_natCast, eval_add, eval_ofNat, Nat.cast_id]
    gcongr
  have hRun : ∀ data, evalCircuit D (terminalWiringSource data) = BitString.ofList (width.eval Y) (word data) := by
    intro data
    rw [hEval]
    exact congrArg (BitString.ofList (width.eval Y)) (terminalLiveInstructionWord_eq hk data)
  simpa only [Nat.zero_add] using hid.via_bounded D hCost hRun

theorem terminalInstruction_padding (width : ℕ) (word : List Bool) (h : word.length ≤ width) :
    List.ofFn (BitString.ofList width word) = word ++ List.replicate (width - word.length) false := by
  rw [BitString.ofFn_ofList_eq_take, List.take_append, List.take_of_length_le h,
    List.take_replicate, Nat.min_eq_left (Nat.sub_le _ _)]

end Obfuscation.FE1

end
