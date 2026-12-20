module

public import Obfuscation.Lib.CompilerProof.UniformCircuitCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- A raw encoding limit for a bounded circuit. -/
def rawCodeLimit (cap n o : ℕ) : ℕ :=
  128 * (cap + n + o + 1) ^ 2

theorem rawCodeLimit_bounds {cap n o : ℕ} (C : BoundedCircuit cap n o) :
    (Circuit.encCode circuitGateEncoding C.val.code).length ≤ rawCodeLimit cap n o := by
  apply (projectCodeWord_length C).trans
  exact (show codeWordBound cap n o ≤ codeLength cap n o by unfold codeLength; omega).trans
    (codeLength_polynomial cap n o)

@[fun_prop]
theorem computable_rawCodeLimit {α : Type} {input : α ↪ List Bool} {cap n o : α → ℕ}
    (hs : ComputableInPolyTime cap input encUnary) (hn : ComputableInPolyTime n input encUnary)
    (ho : ComputableInPolyTime o input encUnary) :
    ComputableInPolyTime (fun p => rawCodeLimit (cap p) (n p) (o p)) input encUnary := by
  polytime [rawCodeLimit]

/-- Bound intermediate words on arbitrary machine inputs. On valid checked compiler data
the guard is redundant by the circuit size bounds. -/
def clipCode (bound : ℕ) (code : RawCode) : RawCode :=
  if (Circuit.encCode circuitGateEncoding code).length ≤ bound + 1 then code else ([], [])

theorem clipCode_length (bound : ℕ) (code : RawCode) :
    (Circuit.encCode circuitGateEncoding (clipCode bound code)).length ≤ bound + 1 := by
  unfold clipCode
  split
  · assumption
  · change 1 ≤ bound + 1
    omega

theorem clipCode_eq {n o s : ℕ} (C : BoundedCircuit s n o) {bound : ℕ}
    (h : rawCodeLimit s n o ≤ bound) : clipCode bound C.val.code = C.val.code := by
  exact ite_eq_left ((rawCodeLimit_bounds C).trans (h.trans (Nat.le_succ bound)))

@[fun_prop]
theorem computable_clipCode {α : Type} {input : α ↪ List Bool} {bound : α → ℕ} {code : α → RawCode}
    (hBound : ComputableInPolyTime bound input encUnary)
    (hCode : ComputableInPolyTime code input Boolean.encCode) :
    ComputableInPolyTime (fun p => clipCode (bound p) (code p)) input Boolean.encCode := by
  let len := fun p => (Circuit.encCode circuitGateEncoding (code p)).length
  have hLen : ComputableInPolyTime len input encUnary :=
    ComputableInPolyTime.length_bits.comp (computable_projectCodeWord.comp hCode)
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_le' hLen
    (ComputableInPolyTime.unary_add' hBound (ComputableInPolyTime.const 1)))
    hCode (ComputableInPolyTime.const ([], []))

/-- Iterate a raw-code operation with a computed fixed context and a uniform bound on the
encoded state. This bound applies to malformed input words as well. -/
theorem computable_clipIterate {α π : Type} {input : α ↪ List Bool} {param : π ↪ List Bool}
    {ctx : α → π} {count cap : α → ℕ} {init : α → RawCode} {step : π → RawCode → RawCode}
    (hCtx : ComputableInPolyTime ctx input param)
    (hCount : ComputableInPolyTime count input encUnary)
    (hCap : ComputableInPolyTime cap input encUnary)
    (hInit : ComputableInPolyTime init input Boolean.encCode)
    (hStep : ComputableInPolyTime (fun p : π × RawCode => step p.1 p.2)
      (encProd param Boolean.encCode) Boolean.encCode) :
    ComputableInPolyTime (fun p => (fun code => clipCode (cap p) (step (ctx p) code))^[count p]
      (clipCode (cap p) (init p))) input Boolean.encCode := by
  open ComputableInPolyTime in
  let project := Circuit.encCode circuitGateEncoding
  let par := encProd encUnary param
  let loop := encProd par project
  have hRead := (reencodeCode circuitGateEncoding Boolean.encOp).comp (snd par project)
  have hStep' : ComputableInPolyTime (fun p : (ℕ × π) × RawCode =>
    clipCode p.1.1 (step p.1.2 p.2)) loop project :=
    (reencodeCode Boolean.encOp circuitGateEncoding).comp (computable_clipCode
      (fst' (fst par project)) (hStep.comp ((snd' (fst par project)).prod hRead)))
  have h : ComputableInPolyTime (fun p => (fun code => clipCode (cap p) (step (ctx p) code))^[count p]
      (clipCode (cap p) (init p))) input project := by
    apply iterateWith (par := fun p => (cap p, ctx p))
      (step := fun p code => clipCode p.1 (step p.2 code)) (hCap.prod hCtx) hCount
      ((reencodeCode Boolean.encOp circuitGateEncoding).comp (computable_clipCode hCap hInit)) hStep'
      (bound := fun p => cap p + 1) ((unary_add' hCap (const 1)).polyBounded)
    intro p i _
    cases i with
    | zero => exact clipCode_length _ _
    | succ i =>
      rw [Function.iterate_succ_apply']
      exact clipCode_length _ _
  exact (reencodeCode circuitGateEncoding Boolean.encOp).comp h

/-- Fold over a computed list while bounding the intermediate code on every input. -/
theorem computable_clipFold {α π ι : Type} {input : α ↪ List Bool} {param : π ↪ List Bool}
    {index : ι ↪ List Bool} {ctx : α → π} {items : α → List ι} {cap : α → ℕ}
    {init : α → RawCode} {step : π → RawCode → ι → RawCode}
    (hCtx : ComputableInPolyTime ctx input param)
    (hItems : ComputableInPolyTime items input (encList index))
    (hCap : ComputableInPolyTime cap input encUnary)
    (hInit : ComputableInPolyTime init input Boolean.encCode)
    (hStep : ComputableInPolyTime (fun p : (π × RawCode) × ι => step p.1.1 p.1.2 p.2)
      (encProd (encProd param Boolean.encCode) index) Boolean.encCode) :
    ComputableInPolyTime (fun p => (items p).foldl (fun code item => clipCode (cap p)
      (step (ctx p) code item)) (clipCode (cap p) (init p))) input Boolean.encCode := by
  open ComputableInPolyTime in
  let project := Circuit.encCode circuitGateEncoding
  let par := encProd encUnary param
  let loop := encProd (encProd par project) index
  have hState := fst (encProd par project) index
  have hRead := (reencodeCode circuitGateEncoding Boolean.encOp).comp hState.snd'
  have hStep' : ComputableInPolyTime (fun p : ((ℕ × π) × RawCode) × ι =>
      clipCode p.1.1.1 (step p.1.1.2 p.1.2 p.2)) loop project :=
    (reencodeCode Boolean.encOp circuitGateEncoding).comp
      (computable_clipCode hState.fst'.fst'
        (hStep.comp ((hState.fst'.snd'.prod hRead).prod (snd _ _))))
  have h : ComputableInPolyTime (fun p => (items p).foldl (fun code item => clipCode (cap p)
      (step (ctx p) code item)) (clipCode (cap p) (init p))) input project := by
    exact foldlWith_inv (par := fun p => (cap p, ctx p))
      (step := fun p code item => clipCode p.1 (step p.2 code item)) (hCap.prod hCtx) hItems
      ((reencodeCode Boolean.encOp circuitGateEncoding).comp (computable_clipCode hCap hInit))
      hStep' (fun p c => (project c).length ≤ cap p + 1) (fun _ => clipCode_length _ _)
      (fun _ _ _ _ _ => clipCode_length _ _)
      ((unary_add' hCap (const 1)).polyBounded) (fun _ _ h => h)
  exact (reencodeCode circuitGateEncoding Boolean.encOp).comp h

/-- Word copying with the compiler's convention of truncating and zero-extending. -/
def copyBits (length : ℕ) (word : List Bool) : List Bool :=
  (word ++ List.replicate length false).take length

/-- A field from the stated offset, using zeros where the source is short. -/
def fieldBits (length offset : ℕ) (word : List Bool) : List Bool :=
  copyBits length (word.drop offset)

@[simp]
theorem copyBits_eq {n m : ℕ} (word : def_bits n) :
    copyBits m (List.ofFn word) = List.ofFn (resize word : def_bits m) := by
  rw [copyBits, ← BitString.ofFn_ofList_eq_take]
  congr 1
  funext j
  simp [resize, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

@[simp]
theorem fieldBits_eq {n m : ℕ} (word : def_bits n) (offset : ℕ) :
    fieldBits m offset (List.ofFn word) = List.ofFn (field word offset : def_bits m) := by
  rw [fieldBits, copyBits, ← BitString.ofFn_ofList_eq_take]
  congr 1
  funext j
  simp [field, BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_ofFn]
  split <;> rfl

@[fun_prop]
theorem computable_copyBits {α : Type} {input : α ↪ List Bool} {len : α → ℕ} {word : α → List Bool}
    (hLen : ComputableInPolyTime len input encUnary) (hWord : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun p => copyBits (len p) (word p)) input encBits := by
  polytime [copyBits]

@[fun_prop]
theorem computable_fieldBits {α : Type} {input : α ↪ List Bool} {len offset : α → ℕ}
    {word : α → List Bool} (hLen : ComputableInPolyTime len input encUnary)
    (hOffset : ComputableInPolyTime offset input encUnary)
    (hWord : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun p => fieldBits (len p) (offset p) (word p)) input encBits := by
  polytime [fieldBits]

end Obfuscation.Compiler
