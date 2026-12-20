module

public import Obfuscation.Lib.CompilerProof.UniformExpansion
import Obfuscation.Lib.CircuitSize
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- Bit fields the tape circuit reads, in input, root, sibling and wiring order. -/
abbrev TapeWords := List Bool × List Bool × List (List Bool) × List (List Bool)

abbrev tapeWordsEncoding : TapeWords ↪ List Bool :=
  encProd encBits (encProd encBits (encProd (encList encBits) (encList encBits)))

def TapeKey.words {k w i : ℕ} (key : TapeKey k w i) : TapeWords :=
  (List.ofFn key.hole, List.ofFn key.root, List.ofFn fun j => List.ofFn (key.siblings j),
    List.ofFn fun j => List.ofFn (key.wirings j))

/-- Formula whose first input is the previous prefix flag and second input is the
bit at the current path coordinate. -/
def pathFlagTemplate (hole equal : Bool) : Formula Boolean.signature 2 :=
  let inputBit : Formula Boolean.signature 2 := .input 1
  let differs := if hole then inputBit.not else inputBit
  (Formula.input (σ := Boolean.signature) (0 : Fin 2)).and (if equal then differs.not else differs)

/-- Raw code for the first-difference or the still-equal flag at this coordinate. -/
def pathFlagCode (n flag j : ℕ) (hole equal : Bool) : RawCode :=
  Circuit.formulaCode n (pathFlagTemplate hole equal) (fun k => if k.val = 0 then flag else j)

theorem pathFlagCode_eq {n : ℕ} (flag j : Fin n) (hole equal : Bool) :
    pathFlagCode n flag.val j.val hole equal =
      ((Formula.input flag).and (if equal then (if hole then (Formula.input j).not else
        Formula.input j).not else if hole then (Formula.input j).not else Formula.input j)).toCircuit.code := by
  let f : Fin 2 → Fin n := fun q => if q.val = 0 then flag else j
  have hMap : (fun q : Fin 2 => if q.val = 0 then flag.val else j.val) =
      fun q => (f q).val := by
    funext q
    dsimp [f]
    split <;> rfl
  rw [pathFlagCode, hMap, Circuit.formulaCode_eq_code]
  cases hole <;> cases equal <;> rfl

@[fun_prop]
theorem computable_pathFlagCode {α : Type} {input : α ↪ List Bool}
    {n flag j : α → ℕ} {hole : α → Bool} (equal : Bool)
    (hn : ComputableInPolyTime n input encNat) (hf : ComputableInPolyTime flag input encNat)
    (hj : ComputableInPolyTime j input encNat) (hHole : ComputableInPolyTime hole input encBool) :
    ComputableInPolyTime (fun p => pathFlagCode (n p) (flag p) (j p) (hole p) equal)
      input Boolean.encCode := by
  have hFixed (b : Bool) :
      ComputableInPolyTime (fun p => pathFlagCode (n p) (flag p) (j p) b equal)
        input Boolean.encCode := by
    apply Circuit.computableInPolyTime_formulaCode (F := pathFlagTemplate b equal) hn
    intro q
    fin_cases q
    · exact hf
    · exact hj
  exact (hHole.ite (hFixed true) (hFixed false)).of_enc_eq fun p => by
    cases hole p <;> rfl

/-- The encoded selection between the two child seeds, controlled by the address bit. -/
def chooseChildCode (k : ℕ) : RawCode :=
  let n := 1 + 2 * k
  Circuit.compCode n (muxCode k) (Circuit.appendCode n (wiresCode 0 1)
    (Circuit.appendCode n (wiresCode (1 + k) k) (wiresCode 1 k)))

@[fun_prop]
theorem computable_chooseChildCode : ComputableInPolyTime chooseChildCode encUnary Boolean.encCode := by
  open ComputableInPolyTime in
  have hK := unary_to_binary.comp (id' (encIn := encUnary))
  have hN := binary_add' (const 1) (binary_mul' (const 2) hK)
  exact Circuit.computableInPolyTime_compCode hN computable_muxCode
    (Circuit.computableInPolyTime_appendCode hN (computable_wiresCode (const 0) (const 1))
      (Circuit.computableInPolyTime_appendCode hN (computable_wiresCode (binary_add' (const 1) hK) id')
        (computable_wiresCode (const 1) id')))

/-- One tape-circuit step with explicit public wiring and co-path data. -/
def tapeStepCode (k i j : ℕ) (step : RawCode) (hole : Bool)
    (sibling wiring : List Bool) : RawCode :=
  let n := i + (k + 1)
  let pair := Circuit.compCode n (fixedStepCode k wiring step) (wiresCode i k)
  let next := Circuit.compCode n (chooseChildCode k) (Circuit.appendCode n (wiresCode j 1) pair)
  let first := pathFlagCode n (i + k) j hole false
  let flag := pathFlagCode n (i + k) j hole true
  let seed := selectCode n k first next (literalCode n sibling)
  Circuit.appendCode n (wiresCode 0 i) (Circuit.appendCode n seed flag)

@[simp]
theorem stepCircuit_code {k i : ℕ} (G : Generator k) (key : TapeKey k G.wiringWidth i) (j : Fin i) :
    (key.stepCircuit G j).code = tapeStepCode k i j.val G.step.code (key.hole j)
      (List.ofFn (key.siblings j)) (List.ofFn (key.wirings j.castSucc)) := by
  have hFirst := pathFlagCode_eq
    (n := i + (k + 1)) ⟨i + k, by omega⟩ ⟨j.val, by omega⟩ (key.hole j) false
  have hEqual := pathFlagCode_eq
    (n := i + (k + 1)) ⟨i + k, by omega⟩ ⟨j.val, by omega⟩ (key.hole j) true
  simp only [TapeKey.stepCircuit, tapeStepCode, select_code, Circuit.code_append, Circuit.code_comp,
    muxCircuit_code, inputs_code, fixedStep_code, literal_code, chooseChildCode, hFirst, hEqual,
    Bool.false_eq_true, ↓reduceIte]
  rfl

@[fun_prop]
theorem computable_tapeStepCode {α : Type} {input : α ↪ List Bool} {k i j : α → ℕ}
    {step : α → RawCode} {hole : α → Bool} {sibling wiring : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hHole : ComputableInPolyTime hole input encBool) (hS : ComputableInPolyTime sibling input encBits)
    (hW : ComputableInPolyTime wiring input encBits) :
    ComputableInPolyTime (fun p => tapeStepCode (k p) (i p) (j p) (step p)
      (hole p) (sibling p) (wiring p)) input Boolean.encCode := by
  open ComputableInPolyTime in
  have hI := unary_to_binary.comp hi
  have hJ := unary_to_binary.comp hj
  have hK := unary_to_binary.comp hk
  have hN := binary_add' hI (binary_add' hK (const 1))
  have hPair := Circuit.computableInPolyTime_compCode hN (computable_fixedStepCode hk hW hStep)
    (computable_wiresCode hI hk)
  have hNext := Circuit.computableInPolyTime_compCode hN (computable_chooseChildCode.comp hk)
    (Circuit.computableInPolyTime_appendCode hN (computable_wiresCode hJ (const 1)) hPair)
  have hFirst := computable_pathFlagCode false hN (binary_add' hI hK) hJ hHole
  have hFlag := computable_pathFlagCode true hN (binary_add' hI hK) hJ hHole
  have hSeed := computable_selectCode hN hk hFirst hNext (computable_literalCode hN hS)
  exact Circuit.computableInPolyTime_appendCode hN (computable_wiresCode (const 0) hi)
    (Circuit.computableInPolyTime_appendCode hN hSeed hFlag)

private theorem literal_gateCount {n o : ℕ} (word : def_bits o) :
    (literal (n := n) word).size = o := by
  rw [← Circuit.length_code_fst, literal_code]
  simp [literalCode]

private theorem stepCircuit_gateCount {k i : ℕ} (G : Generator k)
    (key : TapeKey k G.wiringWidth i) (j : Fin i) :
    (key.stepCircuit G j).size ≤ G.step.size + G.wiringWidth + 10 * k + 16 := by
  cases h : key.hole j <;>
    simp [TapeKey.stepCircuit, select, Generator.fixedStep, fixPrefix, Circuit.id, inputs,
      literal_gateCount, h] <;> omega

/-- The path's code cap allows each step, its literal fields and both child selections. -/
def tapePathLimit (k w i gates : ℕ) : ℕ :=
  let output := i + (k + 1)
  let gatesUsed := k + 1 + i * (gates + w + 10 * k + 16)
  rawCodeLimit (i + 2 * output + 3 * gatesUsed) i output

private theorem tapePath_gateCount {k i d : ℕ} (G : Generator k) (key : TapeKey k G.wiringWidth i)
    (js : Fin d → Fin i) (init : def_circuit i (i + (k + 1))) :
    (Fin.foldl d (fun c j => (key.stepCircuit G (js j)).comp c) init).size ≤
      init.size + d * (G.step.size + G.wiringWidth + 10 * k + 16) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.foldl_succ_last, Circuit.size_comp, Nat.succ_mul]
    have hStep := stepCircuit_gateCount G key (js (Fin.last d))
    have hPrev := ih (js ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hPrev
    omega

/-- The path starts with the input, a literal root seed and the initial mode flag. -/
def pathInitCode (i : ℕ) (punctured : Bool) (root : List Bool) : RawCode :=
  Circuit.appendCode i (wiresCode 0 i) (Circuit.appendCode i (literalCode i root)
    (literalCode i [punctured]))

private theorem pathInitCode_eq {k i : ℕ} (punctured : Bool) (root : def_bits k) :
    pathInitCode i punctured (List.ofFn root) =
      ((Circuit.id Boolean.signature i).append
        ((literal root).append (literal (o := 1) fun _ => punctured))).code := by
  simp [pathInitCode, Circuit.code_append, wiresCode]

/-- Update the path code using the literal fields at a single position. -/
def pathUpdateCode (k i : ℕ) (step : RawCode) (words : TapeWords)
    (code : RawCode) (j : ℕ) : RawCode :=
  Circuit.compCode i (tapeStepCode k i j step (words.1.getD j false)
    (words.2.2.1.getD j []) (words.2.2.2.getD j [])) code

@[fun_prop]
theorem computable_pathUpdateCode {α : Type} {input : α ↪ List Bool} {k i j : α → ℕ}
    {step code : α → RawCode} {words : α → TapeWords}
    (hk : ComputableInPolyTime k input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hCode : ComputableInPolyTime code input Boolean.encCode)
    (hWords : ComputableInPolyTime words input tapeWordsEncoding) :
    ComputableInPolyTime (fun p => pathUpdateCode (k p) (i p) (step p) (words p) (code p) (j p))
      input Boolean.encCode := by
  open ComputableInPolyTime in
  exact Circuit.computableInPolyTime_compCode (unary_to_binary.comp hi)
    (computable_tapeStepCode hk hi hj hStep (bitsGetDWithInput hWords.fst' hj false)
      (listGetDWithInput hWords.snd'.snd'.fst' hj []) (listGetDWithInput hWords.snd'.snd'.snd' hj []))
    hCode

/-- The raw path circuit, with one step per input bit. -/
def tapePathCode (k w i : ℕ) (step : RawCode) (punctured : Bool) (words : TapeWords) : RawCode :=
  let bound := tapePathLimit k w i step.1.length
  (List.range i).foldl (fun c j => clipCode bound (pathUpdateCode k i step words c j))
    (clipCode bound (pathInitCode i punctured words.2.1))

theorem tapePathCode_eq {k i : ℕ} (G : Generator k) (key : TapeKey k G.wiringWidth i) :
    tapePathCode k G.wiringWidth i G.step.code key.punctured key.words =
      (Fin.foldl i (fun acc j => (key.stepCircuit G j).comp acc)
        ((Circuit.id Boolean.signature i).append
          ((literal key.root).append (literal (o := 1) fun _ => key.punctured)))).code := by
  let bound := tapePathLimit k G.wiringWidth i G.step.code.1.length
  let init : def_circuit i (i + (k + 1)) :=
    (Circuit.id Boolean.signature i).append ((literal key.root).append (literal fun _ => key.punctured))
  have hInit : init.size = k + 1 := by
    simp [init, Circuit.id, literal_gateCount]
  have hClip {d : ℕ} (hd : d ≤ i) (js : Fin d → Fin i) :
      clipCode bound (Fin.foldl d (fun acc j => (key.stepCircuit G (js j)).comp acc) init).code =
        (Fin.foldl d (fun acc j => (key.stepCircuit G (js j)).comp acc) init).code := by
    have hGate := tapePath_gateCount G key js init
    rw [hInit] at hGate
    have hMul := Nat.mul_le_mul_right (G.step.size + G.wiringWidth + 10 * k + 16) hd
    have hSize := circuitSize_le_of_gateCount _ (hGate.trans (Nat.add_le_add_left hMul (k + 1)))
    have hBound : rawCodeLimit (i + 2 * (i + (k + 1)) +
        3 * (k + 1 + i * (G.step.size + G.wiringWidth + 10 * k + 16))) i (i + (k + 1)) ≤ bound := by
      dsimp only [bound, tapePathLimit]
      rw [Circuit.length_code_fst G.step]
    exact clipCode_eq ⟨_, hSize⟩ hBound
  have hFold (d : ℕ) (hd : d ≤ i) (js : Fin d → Fin i) :
      (List.ofFn fun j => (js j).val).foldl (fun c j => clipCode bound
        (pathUpdateCode k i G.step.code key.words c j)) (clipCode bound init.code) =
      (Fin.foldl d (fun acc j => (key.stepCircuit G (js j)).comp acc) init).code := by
    induction d with
    | zero => simpa using hClip hd js
    | succ d ih =>
      rw [List.ofFn_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.foldl_succ_last]
      have hPrev := ih (by omega) (js ∘ Fin.castSucc)
      dsimp only [Function.comp_apply] at hPrev
      rw [hPrev]
      have hj : (js (Fin.last d)).val < i := (js (Fin.last d)).isLt
      have hj' : (js (Fin.last d)).val < i + 1 := by omega
      rw [pathUpdateCode]
      simp only [TapeKey.words, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, hj', ↓reduceDIte,
        Option.getD_some]
      erw [← stepCircuit_code G key (js (Fin.last d)), ← Circuit.code_comp]
      simpa only [Fin.foldl_succ_last] using hClip hd js
  unfold tapePathCode
  rw [show key.words.2.1 = List.ofFn key.root by rfl, pathInitCode_eq]
  have hRange : List.range i = List.ofFn (fun j : Fin i => j.val) := by
    simpa only [List.map_id, id_eq] using List.map_range_eq_ofFn i id
  simpa only [init, bound, id_eq, hRange] using hFold i le_rfl id

@[fun_prop]
theorem computable_tapePathCode {α : Type} {input : α ↪ List Bool} {k w i : α → ℕ}
    {step : α → RawCode} {punctured : α → Bool} {words : α → TapeWords}
    (hk : ComputableInPolyTime k input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hMode : ComputableInPolyTime punctured input encBool)
    (hWords : ComputableInPolyTime words input tapeWordsEncoding) :
    ComputableInPolyTime (fun p => tapePathCode (k p) (w p) (i p) (step p) (punctured p) (words p))
      input Boolean.encCode := by
  open ComputableInPolyTime in
  have hI := unary_to_binary.comp hi
  have hRoot := computable_literalCode hI hWords.snd'.fst'
  have hModeCode := computable_literalCode hI (bitsCons hMode (const []))
  have hInit : ComputableInPolyTime (fun p => pathInitCode (i p) (punctured p) (words p).2.1)
      input Boolean.encCode := Circuit.computableInPolyTime_appendCode hI (computable_wiresCode (const 0) hi)
        (Circuit.computableInPolyTime_appendCode hI hRoot hModeCode)
  have hLength := (length_list Boolean.encGate).comp hStep.fst'
  have hLimit : ComputableInPolyTime (fun p => tapePathLimit (k p) (w p) (i p) (step p).1.length)
      input encUnary := by
    polytime [tapePathLimit]
  let param := encProd encUnary (encProd encUnary (encProd Boolean.encCode tapeWordsEncoding))
  let acc := encProd param Boolean.encCode
  have hAcc := fst acc encUnary
  have hParam := hAcc.fst'
  have hBody := computable_pathUpdateCode hParam.fst' hParam.snd'.fst' (snd acc encUnary)
    hParam.snd'.snd'.fst' hAcc.snd' hParam.snd'.snd'.snd'
  exact computable_clipFold (ctx := fun p => (k p, i p, step p, words p))
    (step := fun p c j => pathUpdateCode p.1 p.2.1 p.2.2.1 p.2.2.2 c j)
    (hk.prod (hi.prod (hStep.prod hWords))) (range.comp hi) hLimit hInit hBody

/-- Full raw code for a regular or punctured tape at the declared output width. -/
def tapeCode (k w i R : ℕ) (step : RawCode) (punctured : Bool) (words : TapeWords) : RawCode :=
  let n := i + (k + 1)
  let path := tapePathCode k w i step punctured words
  let last := Circuit.compCode n (expandCode k R (words.2.2.2.getD i []) step) (wiresCode i k)
  let flags := selectCode n R (wiresCode (i + k) 1) last (literalCode n (List.replicate R false))
  Circuit.compCode i flags path

@[simp]
theorem TapeKey.circuit_code {k i : ℕ} (G : Generator k) (key : TapeKey k G.wiringWidth i) (R : ℕ) :
    (key.circuit G R).code = tapeCode k G.wiringWidth i R G.step.code key.punctured key.words := by
  rw [TapeKey.circuit, tapeCode]
  simp only [Circuit.code_comp, select_code, inputs_code, expandCircuit_code, literal_code,
    List.ofFn_const, tapePathCode_eq]
  simp only [TapeKey.words, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    show i < i + 1 by omega, ↓reduceDIte, Option.getD_some]
  rfl

@[fun_prop]
theorem computable_tapeCode {α : Type} {input : α ↪ List Bool} {k w i R : α → ℕ}
    {step : α → RawCode} {punctured : α → Bool} {words : α → TapeWords}
    (hk : ComputableInPolyTime k input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hR : ComputableInPolyTime R input encUnary)
    (hStep : ComputableInPolyTime step input Boolean.encCode)
    (hMode : ComputableInPolyTime punctured input encBool)
    (hWords : ComputableInPolyTime words input tapeWordsEncoding) :
    ComputableInPolyTime (fun p => tapeCode (k p) (w p) (i p) (R p) (step p) (punctured p) (words p))
      input Boolean.encCode := by
  open ComputableInPolyTime in
  have hI := unary_to_binary.comp hi
  have hK := unary_to_binary.comp hk
  have hN := binary_add' hI (binary_add' hK (const 1))
  have hW := listGetDWithInput hWords.snd'.snd'.snd' hi []
  have hExpansion := computable_expandCode hk hR hW hStep
  have hSeed := computable_wiresCode hI hk
  have hLast := Circuit.computableInPolyTime_compCode hN hExpansion hSeed
  have hFlag := computable_wiresCode (binary_add' hI hK) (const 1)
  have hZero := computable_literalCode hN ((bitsReplicate false).comp hR)
  exact Circuit.computableInPolyTime_compCode hI (computable_selectCode hN hR hFlag hLast hZero)
    (computable_tapePathCode hk hw hi hStep hMode hWords)

end Obfuscation.Compiler
