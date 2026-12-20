module

public import Obfuscation.Lib.FE1.PublicWorkLevelProducts
public import Obfuscation.Lib.FE1.PublicWorkInstructionParser

/-!
Outside Lean: Lean and Mathlib’s `finProdFinEquiv`, `Nat.div_lt_iff_lt_mul`,
and list indexing and finite append laws.
Checks that the uniform base-product printer emits the typed jobs and passes
the same scalar register coordinates to the quadratic jobs.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

abbrev rawScalarRefsEncoding : List (List ℕ) ↪ List Bool := encList (encList encNat)

def rawBaseFirstJobs (C : Configuration) (I : Instance) (level : RawLevel) (isRoot : Bool) : ℕ :=
  if isRoot then C.rootBlocks I * max 3 level.2.1.length else level.2.1.length

def rawLevelProductsWidth (C : Configuration) (I : Instance) (level : RawLevel)
    (isRoot : Bool) (n : ℕ) : ℕ :=
  n + (rawBaseFirstJobs C I level isRoot + level.2.2.1.length) * C.pairing.scalarLength (C.groupIndex I)

def rawRootFactor (off on : ℕ) (shares : List ℕ) (block : ℕ) : ℕ :=
  if block = 0 then on else shares.getD (block - 1) off

def rawFirstJobData (level : RawLevel) (isRoot : Bool) (off on : ℕ)
    (shares : List ℕ) (j : ℕ) : RawProduct × ℕ :=
  if isRoot then
    let width := max 3 level.2.1.length
    (level.2.1.getD (j % width) (false, []), rawRootFactor off on shares (j / width))
  else (level.2.1.getD j (false, []), on)

def rawSecondJobData (level : RawLevel) (j : ℕ) : RawProduct :=
  (level.2.2.1.getD j none).getD (false, [])

def rawActiveProductJob (Q : ProductCircuits) (scalarCode : RawCode)
    (off on active : ℕ) (pointer : RawPointer → RawPointerWire) (P : RawProduct) : RawStep :=
  scalarProductRawJob Q scalarCode off on (if P.1 then active else off) (P.2.map pointer)

def rawLevelProducts (Q : ProductCircuits) (C : Configuration) (I : Instance)
    (level : RawLevel) (isRoot : Bool) (scalarCode : RawCode) (off on : ℕ)
    (shares : List ℕ) (pointer : RawPointer → RawPointerWire) : List RawStep :=
  ((List.range (rawBaseFirstJobs C I level isRoot)).map fun j =>
    let pair := rawFirstJobData level isRoot off on shares j
    rawActiveProductJob Q scalarCode off on pair.2 pointer pair.1) ++
  ((List.range level.2.2.1.length).map fun j =>
    rawActiveProductJob Q scalarCode off on on pointer (rawSecondJobData level j))

def rawFirstScalarRefs (C : Configuration) (I : Instance) (level : RawLevel)
    (isRoot : Bool) (n off width : ℕ) (extras : List (List ℕ)) : List (List ℕ) :=
  (List.range width).map fun j =>
    let bits := C.pairing.scalarLength (C.groupIndex I)
    (List.range bits).map fun b =>
      if j < rawBaseFirstJobs C I level isRoot then n + j * bits + b
      else (extras.getD (j - level.2.1.length) []).getD b off

def rawSecondScalarRefs (C : Configuration) (I : Instance) (level : RawLevel)
    (isRoot : Bool) (n off width : ℕ) (extras : List (List ℕ)) : List (List ℕ) :=
  (List.range width).map fun j =>
    let bits := C.pairing.scalarLength (C.groupIndex I)
    (List.range bits).map fun b =>
      if j < level.2.2.1.length then n + (rawBaseFirstJobs C I level isRoot + j) * bits + b
      else (extras.getD (j - level.2.2.1.length) []).getD b off

def ProductInput.rawShareWires {n : ℕ} (A : ProductInput C I n) : List ℕ :=
  List.ofFn fun i : Fin (C.shares I * C.extendedWidth I) =>
    (A.share (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).val

def rawScalarRefs {n : ℕ} (extras : List (ScalarRefs C I n)) : List (List ℕ) :=
  extras.map fun r => List.ofFn fun b => (r b).val

private theorem range_eq_ofFn (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem
  · simp
  · simp

private theorem rawRootFactor_eq {n : ℕ} (A : ProductInput C I n) (block : ℕ) :
    rawRootFactor A.off.val A.on.val A.rawShareWires block = (rootFactor A block).val := by
  unfold rawRootFactor rootFactor
  split
  · rfl
  · unfold rootInputPointer
    rename_i h
    simp only [h, ite_false]
    by_cases w : 0 < C.extendedWidth I
    · have mod : (block - 1) % C.extendedWidth I < C.extendedWidth I := Nat.mod_lt _ w
      have fits : ((block - 1) / C.extendedWidth I < C.shares I ∧
          (block - 1) % C.extendedWidth I < C.extendedWidth I) ↔
          block - 1 < C.shares I * C.extendedWidth I := by
        rw [and_iff_left mod, Nat.div_lt_iff_lt_mul w, Nat.mul_comm]
      split
      · rename_i lt
        simp only [ProductInput.rawShareWires, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          dite_eq_left (fits.mp lt), Option.getD_some, Option.elim_some]
        rfl
      · rename_i lt
        simp only [ProductInput.rawShareWires, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          dite_eq_right (fun bound => lt (fits.mpr bound)), Option.getD_none, Option.elim_none]
    · have wz : C.extendedWidth I = 0 := Nat.eq_zero_of_not_pos w
      have no : ¬((block - 1) / C.extendedWidth I < C.shares I ∧
          (block - 1) % C.extendedWidth I < C.extendedWidth I) := by simp [wz]
      simp [ProductInput.rawShareWires, wz, List.getD_eq_getElem?_getD]

theorem rawBaseFirstJobs_eq (pk : PublicKey C I) (t : Fin C.levels) :
    rawBaseFirstJobs C I (pk.instructions.levels t).raw (decide (t.val = 0)) = baseFirstJobs pk t := by
  by_cases ht : t.val = 0 <;> simp [rawBaseFirstJobs, baseFirstJobs, LevelInstructions.raw,
    InstructionList.firstCount, InstructionList.incoming, InstructionList.previousLevel, ht]

theorem rawLevelProductsWidth_eq (pk : PublicKey C I) (t : Fin C.levels) (n : ℕ) :
    rawLevelProductsWidth C I (pk.instructions.levels t).raw (decide (t.val = 0)) n =
      Network.batchWidth n (C.pairing.scalarLength (C.groupIndex I)) (baseJobCount pk t) := by
  rw [rawLevelProductsWidth, rawBaseFirstJobs_eq, Network.batchWidth_eq]
  simp [baseSecondJobs, LevelInstructions.raw]

private theorem getD_first_raw (L : LevelInstructions) (j : ℕ) :
    L.raw.2.1.getD j (false, []) = (L.first[j]?.getD zeroProduct).raw := by
  simp only [LevelInstructions.raw, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases L.first[j]? <;> rfl

private theorem rawFirstJobData_eq (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (A : ProductInput C I n) (j : ℕ) :
    rawFirstJobData (pk.instructions.levels t).raw (decide (t.val = 0)) A.off.val A.on.val A.rawShareWires j =
      ((firstJobData pk t A j).1.raw, (firstJobData pk t A j).2.val) := by
  by_cases ht : t.val = 0
  · simp only [rawFirstJobData, firstJobData, ht, decide_true, ite_true]
    have len : (pk.instructions.levels t).raw.2.1.length = (pk.instructions.levels t).first.size := by
      simp [LevelInstructions.raw]
    rw [len, getD_first_raw, rawRootFactor_eq]
  · simp only [rawFirstJobData, firstJobData, ht, decide_false, Bool.false_eq_true, ite_false, getD_first_raw]

private theorem rawSecondJobData_eq (pk : PublicKey C I) (t : Fin C.levels) (j : ℕ) :
    rawSecondJobData (pk.instructions.levels t).raw j = (secondJobData pk t j).raw := by
  simp only [rawSecondJobData, secondJobData, LevelInstructions.raw, List.getD_eq_getElem?_getD,
    List.getElem?_map, Array.getElem?_toList]
  cases h : (pk.instructions.levels t).second[j]? with
  | none => rfl
  | some q => cases q <;> rfl

private theorem rawActiveProductJob_eq (Q : ProductCircuits) (R : ScalarFamily)
    (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (A : ProductInput C I n) (pointer : RawPointer → RawPointerWire)
    (hPointer : ∀ p : BitPointer, pointer p.raw = ((A.pointer p).1.val, (A.pointer p).2))
    (active : Fin n) (p : BitProduct) :
    rawActiveProductJob Q (scalarBitCircuit R (pk.quad t).group).code A.off.val A.on.val active.val pointer p.raw =
      (scalarProductJob Q R (pk.quad t).group A.off A.on active A.pointer p).raw := by
  rw [raw_scalarProductJob]
  simp only [rawActiveProductJob, BitProduct.raw, List.map_map]
  exact congrArg (scalarProductRawJob Q _ _ _ _) (congrArg (fun f => p.pointers.map f) (funext hPointer))

theorem rawLevelProducts_eq (Q : ProductCircuits) (R : ScalarFamily)
    (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (A : ProductInput C I n) (pointer : RawPointer → RawPointerWire)
    (hPointer : ∀ p : BitPointer, pointer p.raw = ((A.pointer p).1.val, (A.pointer p).2)) :
    rawLevelProducts Q C I (pk.instructions.levels t).raw (decide (t.val = 0))
      (scalarBitCircuit R (pk.quad t).group).code A.off.val A.on.val A.rawShareWires pointer =
        List.ofFn (fun j => (productJobAt Q R pk t A j).raw) := by
  rw [rawLevelProducts, rawBaseFirstJobs_eq]
  have len : (pk.instructions.levels t).raw.2.2.1.length = baseSecondJobs pk t := by
    simp [LevelInstructions.raw, baseSecondJobs]
  rw [len, range_eq_ofFn, range_eq_ofFn, List.map_ofFn, List.map_ofFn, ← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, productJobAt, Fin.addCases_left, rawFirstJobData_eq]
    exact rawActiveProductJob_eq Q R pk t A pointer hPointer _ _
  · simp only [Fin.append_right, productJobAt, Fin.addCases_right, rawSecondJobData_eq]
    exact rawActiveProductJob_eq Q R pk t A pointer hPointer _ _

theorem rawSteps_levelProducts (Q : ProductCircuits) (R : ScalarFamily) (pk : PublicKey C I)
    (t : Fin C.levels) {input n : ℕ} (A : ProductInput C I n) (N : Network input n)
    (pointer : RawPointer → RawPointerWire)
    (hPointer : ∀ p : BitPointer, pointer p.raw = ((A.pointer p).1.val, (A.pointer p).2)) :
    (levelProducts Q R pk t A N).rawSteps = N.rawSteps ++
      rawLevelProducts Q C I (pk.instructions.levels t).raw (decide (t.val = 0))
        (scalarBitCircuit R (pk.quad t).group).code A.off.val A.on.val A.rawShareWires pointer := by
  rw [levelProducts, Network.rawSteps_batch, rawLevelProducts_eq Q R pk t A pointer hPointer]

private theorem rawScalarRefs_getD {n : ℕ} (off : Fin n) (extra : List (ScalarRefs C I n))
    (j : ℕ) (b : Fin (C.pairing.scalarLength (C.groupIndex I))) :
    ((rawScalarRefs extra).getD j []).getD b.val off.val =
      ((extra.getD j (fun _ => off)) b).val := by
  simp only [rawScalarRefs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases extra[j]? <;> simp [b.isLt]

theorem rawFirstScalarRefs_eq (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (off : Fin n) (extras : List (ScalarRefs C I n)) :
    rawFirstScalarRefs C I (pk.instructions.levels t).raw (decide (t.val = 0)) n off.val
      (pk.instructions.firstWidth (C := C) (I := I) t) (rawScalarRefs extras) =
        List.ofFn (fun j => List.ofFn (fun b => (firstScalarRefs pk t off extras j b).val)) := by
  rw [rawFirstScalarRefs, range_eq_ofFn, List.map_ofFn, rawBaseFirstJobs_eq]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  rw [range_eq_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext b
  simp only [Function.comp_apply]
  rw [firstScalarRefs]
  have len : (pk.instructions.levels t).raw.2.1.length = (pk.instructions.levels t).first.size := by
    simp [LevelInstructions.raw]
  by_cases h : j.val < baseFirstJobs pk t
  · simp [h]
  · rw [ite_eq_right h, dite_eq_right h, len, rawScalarRefs_getD]
    rfl

theorem rawSecondScalarRefs_eq (pk : PublicKey C I) (t : Fin C.levels) {n : ℕ}
    (off : Fin n) (extras : List (ScalarRefs C I n)) :
    rawSecondScalarRefs C I (pk.instructions.levels t).raw (decide (t.val = 0)) n off.val
      (pk.instructions.secondWidth (C := C) (I := I) t) (rawScalarRefs extras) =
        List.ofFn (fun j => List.ofFn (fun b => (secondScalarRefs pk t off extras j b).val)) := by
  rw [rawSecondScalarRefs, range_eq_ofFn, List.map_ofFn, rawBaseFirstJobs_eq]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply]
  rw [range_eq_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext b
  simp only [Function.comp_apply]
  rw [secondScalarRefs]
  have len : (pk.instructions.levels t).raw.2.2.1.length = baseSecondJobs pk t := by
    simp [LevelInstructions.raw, baseSecondJobs]
  rw [len]
  by_cases h : j.val < baseSecondJobs pk t
  · simp [h, Nat.add_comm (baseFirstJobs pk t) j.val]
  · rw [ite_eq_right h, dite_eq_right h, rawScalarRefs_getD]
    rfl

end Obfuscation.FE1.PublicWorkNetwork

end
