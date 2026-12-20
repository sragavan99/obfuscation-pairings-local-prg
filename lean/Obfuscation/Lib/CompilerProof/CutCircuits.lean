module

public import Obfuscation.Lib.CompilerProof.LevelEvaluation
public import Obfuscation.Lib.CompilerProof.PuncturedEvaluation
public import Obfuscation.Lib.CompilerProof.SizeBounds

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits

/-- Interpret the first input bit as the most significant bit. -/
def cutAddress (m : ℕ) : def_bits m ≃ Fin (2 ^ m) :=
  (Equiv.mk (fun x => x ∘ Fin.rev) (fun x => x ∘ Fin.rev)
    (fun x => funext fun j => by simp) (fun x => funext fun j => by simp)).trans
    (Cslib.BitString.equivFin m)

/-- A constant cut outside the address range has a constant comparison result. -/
def addressLtCircuit (m cut : ℕ) : def_circuit m 1 :=
  if hz : cut = 0 then literal fun _ => false
  else if ht : cut < 2 ^ m then
    let bound := (Cslib.BitString.equivFin m).symm ⟨cut - 1, by omega⟩
    (Boolean.leCircuit m).comp
      ((Circuit.wiring Boolean.signature Fin.rev).append (literal bound))
  else literal fun _ => true

theorem eval_addressLtCircuit {m : ℕ} (cut : ℕ) (x : def_bits m) :
    evalCircuit (addressLtCircuit m cut) x = fun _ => decide ((cutAddress m x).val < cut) := by
  unfold addressLtCircuit
  split
  · rename_i hz
    simp [hz]
  · split
    · rename_i hn ht
      rw [eval_comp, eval_append, eval_literal]
      change (Boolean.leCircuit m).eval Boolean.interpretation
        (bitsAppend (x ∘ Fin.rev) ((Cslib.BitString.equivFin m).symm ⟨cut - 1, by omega⟩)) = _
      rw [Boolean.eval_leCircuit, Equiv.apply_symm_apply]
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      change (cutAddress m x).val ≤ cut - 1 ↔ (cutAddress m x).val < cut
      omega
    · rename_i hn ht
      have hx := (cutAddress m x).isLt
      simp [show (cutAddress m x).val < cut by omega]

/-- Address equality uses the two cuts immediately before and after the address. -/
def addressEqCircuit {m : ℕ} (hole : def_bits m) : def_circuit m 1 :=
  let address := (cutAddress m hole).val
  let compare : Formula Boolean.signature 2 :=
    (Formula.input 0 : Formula Boolean.signature 2).and (Formula.input 1).not
  compare.toCircuit.comp ((addressLtCircuit m (address + 1)).append (addressLtCircuit m address))

theorem eval_addressEqCircuit {m : ℕ} (hole x : def_bits m) :
    evalCircuit (addressEqCircuit hole) x = fun _ => decide (x = hole) := by
  have haddr : (cutAddress m x).val = (cutAddress m hole).val ↔ x = hole :=
    ⟨fun h => (cutAddress m).injective (Fin.ext h), fun h => congrArg (fun v => (cutAddress m v).val) h⟩
  unfold addressEqCircuit
  rw [eval_comp, eval_append, eval_addressLtCircuit, eval_addressLtCircuit]
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  have hmask (a b : Bool) :
      evalCircuit
        (((Formula.input 0 : Formula Boolean.signature 2).and (Formula.input 1).not).toCircuit)
        (bitsAppend (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) 0 = (a && !b) := by
    cases a <;> cases b <;> rfl
  rw [hmask]
  by_cases lt : (cutAddress m x).val < (cutAddress m hole).val
  · have ne : x ≠ hole := fun h => by
      have := haddr.mpr h
      omega
    simp [lt, ne]
  · by_cases le : (cutAddress m x).val < (cutAddress m hole).val + 1
    · have eq : x = hole := haddr.mp (by omega)
      simp [eq]
    · have ne : x ≠ hole := fun h => by
        have := haddr.mpr h
        omega
      simp [lt, le, ne]

/-- Apply a ciphertext circuit to each one-bit extension and concatenate the two results. -/
def onExtensions {i R : ℕ} (enc : def_circuit (i + 1) R) : def_circuit i (R + R) :=
  let extend (b : Bool) := enc.comp ((Circuit.id Boolean.signature i).append
    (literal (fun _ : Fin 1 => b)))
  (extend false).append (extend true)

private theorem eval_onExtensions {i R : ℕ} (enc : def_circuit (i + 1) R) (x : def_bits i) :
    evalCircuit (onExtensions enc) x =
      bitsAppend (evalCircuit enc (bitsAppend x (fun _ : Fin 1 => false)))
        (evalCircuit enc (bitsAppend x (fun _ : Fin 1 => true))) := by
  simp only [onExtensions, eval_append, eval_comp, eval_id, eval_literal]

/-- For each extension, use the right key before the cut and the left key at or after it.
At the two extreme cuts this is the actual honest child circuit. -/
def cutChildCircuit {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ)
    (left right : EncryptionKey d I.generator.wiringWidth (i + 1)) (cut : ℕ) :
    def_circuit i (d.R + d.R) :=
  if cut = 0 then childCircuit I i left
  else if 2 ^ (i + 1) ≤ cut then childCircuit I i right
  else onExtensions (select (addressLtCircuit (i + 1) cut)
    (compilePEnc I left) (compilePEnc I right))

@[simp] theorem cutChildCircuit_zero {d : CompilerDimensions} {n o : ℕ}
    (I : Input d n o) (i : ℕ) (left right : EncryptionKey d I.generator.wiringWidth (i + 1)) :
    cutChildCircuit I i left right 0 = childCircuit I i left := by
  simp [cutChildCircuit]

@[simp] theorem cutChildCircuit_end {d : CompilerDimensions} {n o : ℕ}
    (I : Input d n o) (i : ℕ) (left right : EncryptionKey d I.generator.wiringWidth (i + 1))
    (cut : ℕ) (h : 2 ^ (i + 1) ≤ cut) :
    cutChildCircuit I i left right cut = childCircuit I i right := by
  have hp : 0 < 2 ^ (i + 1) := by positivity
  simp [cutChildCircuit, h, show cut ≠ 0 by omega]

/-- The punctured child uses punctured keys away from the hole, with a literal ciphertext at it. -/
def puncturedCutChildCircuit {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ)
    (left right : EncryptionKey d I.generator.wiringWidth (i + 1))
    (hole : def_bits (i + 1)) (ct : def_bits d.R) : def_circuit i (d.R + d.R) :=
  onExtensions (select (addressEqCircuit hole)
    (select (addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val)
      (compilePEnc I left) (compilePEnc I right))
    (literal ct))

theorem eval_cutChildCircuit {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (i : ℕ)
    (left right : EncryptionKey d I.generator.wiringWidth (i + 1)) (cut : ℕ) (x : def_bits i) :
    let choose (y : def_bits (i + 1)) :=
      if (cutAddress (i + 1) y).val < cut then evalCircuit (compilePEnc I right) y
      else evalCircuit (compilePEnc I left) y
    evalCircuit (cutChildCircuit I i left right cut) x =
      bitsAppend (choose (bitsAppend x (fun _ : Fin 1 => false)))
        (choose (bitsAppend x (fun _ : Fin 1 => true))) := by
  dsimp only
  by_cases hz : cut = 0
  · subst cut
    rw [cutChildCircuit_zero, eval_childCircuit_eq]
    simp
  · by_cases ht : 2 ^ (i + 1) ≤ cut
    · rw [cutChildCircuit_end I i left right cut ht, eval_childCircuit_eq]
      have h (y : def_bits (i + 1)) : (cutAddress (i + 1) y).val < cut :=
        (cutAddress (i + 1) y).isLt.trans_le ht
      simp only [h, ite_eq_left]
    · simp only [cutChildCircuit, ite_eq_right hz, ite_eq_right ht, eval_onExtensions,
        eval_select_bits, eval_addressLtCircuit, decide_eq_true_eq]

theorem eval_puncturedCutChildCircuit {d : CompilerDimensions} {n o : ℕ} (I : Input d n o)
    (i : ℕ) (left right : EncryptionKey d I.generator.wiringWidth (i + 1))
    (hole : def_bits (i + 1)) (ct : def_bits d.R) (x : def_bits i) :
    let choose (y : def_bits (i + 1)) :=
      if y = hole then ct else if (cutAddress (i + 1) y).val < (cutAddress (i + 1) hole).val then
        evalCircuit (compilePEnc I right) y else evalCircuit (compilePEnc I left) y
    evalCircuit (puncturedCutChildCircuit I i left right hole ct) x =
      bitsAppend (choose (bitsAppend x (fun _ : Fin 1 => false)))
        (choose (bitsAppend x (fun _ : Fin 1 => true))) := by
  simp only [puncturedCutChildCircuit, eval_onExtensions, eval_select_bits, eval_addressEqCircuit,
    eval_addressLtCircuit, eval_literal, decide_eq_true_eq]

/-- Puncturing a regular tape preserves the compiled ciphertext away from the hole. -/
theorem eval_compilePEnc_puncture_away {d : CompilerDimensions} {n o i : ℕ}
    (I : Input d n o) (key : EncryptionKey d I.generator.wiringWidth i)
    (root : def_bits d.d) (wirings : Fin (i + 1) → def_bits I.generator.wiringWidth)
    (regular : key.tape = TapeKey.regular root wirings) (hole x : def_bits i)
    (different : x ≠ hole) :
    evalCircuit (compilePEnc I (key.puncture I.generator hole
      (by rw [regular]; rfl))) x = evalCircuit (compilePEnc I key) x := by
  cases key with
  | mk publicKey tape seed slot =>
    change tape = TapeKey.regular root wirings at regular
    subst tape
    have hTape := eval_tape_punctured_away I.generator root wirings hole x d.R different
    rw [eval_compilePEnc, eval_compilePEnc]
    simp only [EncryptionKey.puncture, EncryptionKey.message, hTape]

/-- The ordinary cut agrees with the punctured child when the hole holds the corresponding
ordinary ciphertext. A false side selects the cut before the hole, and true selects after it. -/
theorem eval_cutChildCircuit_eq_punctured {d : CompilerDimensions} {n o : ℕ}
    (I : Input d n o) (i : ℕ)
    (left right puncturedLeft puncturedRight : EncryptionKey d I.generator.wiringWidth (i + 1))
    (hole : def_bits (i + 1)) (after : Bool)
    (hLeft : ∀ y : def_bits (i + 1), y ≠ hole →
      evalCircuit (compilePEnc I puncturedLeft) y = evalCircuit (compilePEnc I left) y)
    (hRight : ∀ y : def_bits (i + 1), y ≠ hole →
      evalCircuit (compilePEnc I puncturedRight) y = evalCircuit (compilePEnc I right) y)
    (x : def_bits i) :
    evalCircuit (cutChildCircuit I i left right ((cutAddress (i + 1) hole).val + if after then 1 else 0))
      x =
    evalCircuit (puncturedCutChildCircuit I i puncturedLeft puncturedRight hole
      (evalCircuit (compilePEnc I (if after then right else left)) hole)) x := by
  have hpoint (y : def_bits (i + 1)) :
      (if (cutAddress (i + 1) y).val < (cutAddress (i + 1) hole).val + (if after then 1 else 0)
        then evalCircuit (compilePEnc I right) y else evalCircuit (compilePEnc I left) y) =
      (if y = hole then evalCircuit (compilePEnc I (if after then right else left)) hole
        else if (cutAddress (i + 1) y).val < (cutAddress (i + 1) hole).val then
          evalCircuit (compilePEnc I puncturedRight) y
        else evalCircuit (compilePEnc I puncturedLeft) y) := by
    by_cases hy : y = hole
    · subst y
      cases after <;> simp
    · have hne : (cutAddress (i + 1) y).val ≠ (cutAddress (i + 1) hole).val :=
        fun h => hy ((cutAddress (i + 1)).injective (Fin.ext h))
      have hs : (cutAddress (i + 1) y).val < (cutAddress (i + 1) hole).val + (if after then 1 else 0) ↔
          (cutAddress (i + 1) y).val < (cutAddress (i + 1) hole).val := by
        cases after
        · simp
        · simp
          omega
      simp only [ite_eq_right hy, hs]
      split
      · exact (hRight y hy).symm
      · exact (hLeft y hy).symm
  rw [eval_cutChildCircuit, eval_puncturedCutChildCircuit]
  dsimp only
  rw [hpoint, hpoint]

private theorem gateCost_le_three_size {n o : ℕ} (C : def_circuit n o) :
    circuitGateCost C ≤ 3 * C.size := by
  have h := circuitSize_le_of_gateCount C (g := C.size) le_rfl
  rw [circuitSize_eq_ports_add_gateCost] at h
  omega

theorem gateCost_addressLtCircuit (m cut : ℕ) :
    circuitGateCost (addressLtCircuit m cut) ≤ 16 * m + 4 := by
  have hcomp := gateCost_le_three_size (Boolean.leCircuit m)
  rw [Boolean.size_leCircuit] at hcomp
  unfold addressLtCircuit
  split
  · simp
  · split
    · simp only [circuitGateCost_comp, circuitGateCost_append, circuitGateCost_wiring,
        gateCost_literal, Nat.zero_add]
      omega
    · simp

theorem gateCost_addressEqCircuit {m : ℕ} (hole : def_bits m) :
    circuitGateCost (addressEqCircuit hole) ≤ 32 * m + 14 := by
  let address := (cutAddress m hole).val
  let test : Formula Boolean.signature 2 :=
    (Formula.input 0 : Formula Boolean.signature 2).and (Formula.input 1).not
  have ht := gateCost_le_three_size test.toCircuit
  have ht_size : test.toCircuit.size = 2 := rfl
  rw [ht_size] at ht
  have hbefore := gateCost_addressLtCircuit m address
  have hafter := gateCost_addressLtCircuit m (address + 1)
  change circuitGateCost
    (test.toCircuit.comp ((addressLtCircuit m (address + 1)).append (addressLtCircuit m address))) ≤ _
  simp only [circuitGateCost_comp, circuitGateCost_append]
  omega

private theorem gateCost_select_le {n w : ℕ} (test : def_circuit n 1) (left right : def_circuit n w) :
    circuitGateCost (select test left right) ≤ circuitGateCost test + circuitGateCost left +
      circuitGateCost right + 9 * w + 3 := by
  have := gateCost_muxCircuit_le w
  simp only [select, circuitGateCost_comp, circuitGateCost_append]
  omega

private theorem gateCost_onExtensions {i R : ℕ} (enc : def_circuit (i + 1) R) :
    circuitGateCost (onExtensions enc) = 2 * (circuitGateCost enc + 1) := by
  have hid : circuitGateCost (Circuit.id Boolean.signature i) = 0 := rfl
  simp only [onExtensions, circuitGateCost_append, circuitGateCost_comp, hid,
    gateCost_literal, Nat.zero_add]
  omega

theorem cutChildCircuit_size_le {d : CompilerDimensions} {n o : ℕ}
    (I : Input d n o) (i : ℕ) (left right : EncryptionKey d I.generator.wiringWidth (i + 1))
    (cap : ℕ) (hl : circuitSize (compilePEnc I left) ≤ cap)
    (hr : circuitSize (compilePEnc I right) ≤ cap) (cut : ℕ) :
    circuitSize (cutChildCircuit I i left right cut) ≤ 4 * cap + 4096 * (i + 1 + d.R) := by
  unfold cutChildCircuit
  split
  · have := childCircuit_size_le_twice I i left
    omega
  · split
    · have := childCircuit_size_le_twice I i right
      omega
    · have hleft := (circuitGateCost_le_circuitSize (compilePEnc I left)).trans hl
      have hright := (circuitGateCost_le_circuitSize (compilePEnc I right)).trans hr
      have htest := gateCost_addressLtCircuit (i + 1) cut
      have hselect := gateCost_select_le (addressLtCircuit (i + 1) cut)
        (compilePEnc I left) (compilePEnc I right)
      rw [circuitSize_eq_ports_add_gateCost, gateCost_onExtensions]
      omega

theorem puncturedCutChildCircuit_size_le {d : CompilerDimensions} {n o : ℕ}
    (I : Input d n o) (i : ℕ) (left right : EncryptionKey d I.generator.wiringWidth (i + 1))
    (cap : ℕ) (hl : circuitSize (compilePEnc I left) ≤ cap)
    (hr : circuitSize (compilePEnc I right) ≤ cap) (hole : def_bits (i + 1))
    (ct : def_bits d.R) :
    circuitSize (puncturedCutChildCircuit I i left right hole ct) ≤ 4 * cap + 4096 * (i + 1 + d.R) := by
  let ltTest := addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val
  let ltPick := select ltTest (compilePEnc I left) (compilePEnc I right)
  have hleft := (circuitGateCost_le_circuitSize (compilePEnc I left)).trans hl
  have hright := (circuitGateCost_le_circuitSize (compilePEnc I right)).trans hr
  have htestLt := gateCost_addressLtCircuit (i + 1) (cutAddress (i + 1) hole).val
  have htestEq := gateCost_addressEqCircuit hole
  have hselectLt := gateCost_select_le ltTest (compilePEnc I left) (compilePEnc I right)
  have hselectEq := gateCost_select_le (addressEqCircuit hole) ltPick (literal ct)
  simp only [gateCost_literal] at hselectEq
  change circuitSize (onExtensions (select (addressEqCircuit hole) ltPick (literal ct))) ≤ _
  rw [circuitSize_eq_ports_add_gateCost, gateCost_onExtensions]
  unfold ltPick at hselectEq ⊢
  unfold ltTest at hselectLt hselectEq ⊢
  omega

end Obfuscation.Compiler

namespace Obfuscation

open Compiler

/-- The contraction budget covers both kinds of child used between consecutive cuts. -/
theorem compiler_cut_child_sizes (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (base : 1 ≤ i) (level : i + 1 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let levelFE := I.feAt (i + 1)
    ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 1)) (d.levelOutput n o (i + 1)))
      (j : def_bits levelFE.joint.coins)
      (left right : EncryptionKey d I.generator.wiringWidth (i + 1)),
      resize left.publicKey = (FEJoint levelFE f j).1 →
      resize right.publicKey = (FEJoint levelFE f j).1 →
      (∀ cut, circuitSize (cutChildCircuit I i left right cut) ≤ d.S) ∧
      (∀ hole ct, circuitSize (puncturedCutChildCircuit I i left right hole ct) ≤ d.S) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let K := d.w ^ (2 * a.gateExponent + 16)
  intro f j left right hpkLeft hpkRight
  have hleft : circuitSize (compilePEnc I left) ≤ K * d.R :=
    (compiler_child_size_bound a delta E G resources lambda s n o i base level f j left hpkLeft).1
  have hright : circuitSize (compilePEnc I right) ≤ K * d.R :=
    (compiler_child_size_bound a delta E G resources lambda s n o i base level f j right hpkRight).1
  obtain ⟨hw, hshape⟩ := compiler_width_bounds a lambda s n o
  change 32 ≤ d.w at hw
  change lambda + s + n + o ≤ d.w at hshape
  have hR : 1 ≤ d.R := compiler_ciphertext_pos a lambda s n o
  have hK : d.w ≤ K := Nat.le_pow (by omega)
  have hsmall : i + 1 ≤ K * d.R := calc
    _ ≤ K := by omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hRsmall : d.R ≤ K * d.R :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hconstant : 8196 ≤ d.w ^ 3 :=
    (show 8196 ≤ (32 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_left hw 3)
  have hlarge : 4 * (K * d.R) + 4096 * (i + 1 + d.R) ≤ d.S := calc
    _ ≤ 8196 * (K * d.R) := by omega
    _ ≤ d.w ^ 3 * (K * d.R) := Nat.mul_le_mul_right _ hconstant
    _ = (d.w ^ 3 * K) * d.R := (Nat.mul_assoc _ _ _).symm
    _ = d.w ^ (3 + (2 * a.gateExponent + 16)) * d.R := by
      unfold K
      rw [← pow_add]
    _ ≤ d.w ^ (4 * a.gateExponent + 64) * d.R :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ d.S := (compilerDimensions_circuitCaps a lambda n s o).1
  exact ⟨fun cut => (cutChildCircuit_size_le I i left right _ hleft hright cut).trans hlarge,
    fun hole ct => (puncturedCutChildCircuit_size_le I i left right _ hleft hright hole ct).trans hlarge⟩

end Obfuscation

end
