module

public import Obfuscation.Defs.FE1.EncodedQuad
public import Obfuscation.Lib.FE1.PairingCircuitSpecialization
public import Obfuscation.Lib.FE1.ScalarArithmeticCircuit
public import CslibFrontier.Computability.Circuit.Parallel
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Parallel` (`Circuit.eval_parallel`),
`CslibFrontier.Computability.Circuit.Encoding.Combinators` (`computableInPolyTime_code_wiring`,
`computableInPolyTime_code_comp`, `computableInPolyTime_code_append`),
`Mathlib.Data.ZMod.Basic` (`ZMod.natCast_zmod_val`, `ZMod.val_lt`), and the
`Fin.append_left` and `Fin.append_right` equations.
This file checks small circuits for the quadratic ciphertext's individual words.
The circuits read existing row scalars and list entries from registers. The
right cross term reads its already produced first-list ciphertext word.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

theorem eval_parallel_words {n m k l : ℕ} (A : def_circuit n k) (B : def_circuit m l)
    (x : def_bits n) (y : def_bits m) :
    evalCircuit (A.parallel B) (bitsAppend x y) = bitsAppend (evalCircuit A x) (evalCircuit B y) := by
  simp [Circuit.eval_parallel, Function.comp_def, Fin.append_left, Fin.append_right]

theorem gateCost_parallel {n m k l : ℕ} (A : def_circuit n k) (B : def_circuit m l) :
    circuitGateCost (A.parallel B) = circuitGateCost A + circuitGateCost B := by
  simp [Circuit.parallel]

/-- The disjoint-input composition of two uniformly printed circuits is uniformly printed. -/
theorem computable_circuitParallel {α : Type} {enc : α ↪ List Bool} {n m k l : α → ℕ}
    {A : ∀ a, def_circuit (n a) (k a)} {B : ∀ a, def_circuit (m a) (l a)}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime (fun a => (A a).code) enc Boolean.encCode)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => ((A a).parallel (B a)).code) enc Boolean.encCode := by
  let arity := unary_to_binary.comp (unary_add' hn hm)
  have hL : ComputableInPolyTime
      (fun a => (Circuit.wiring Boolean.signature (Fin.castAdd (m a) : Fin (n a) → Fin (n a + m a))).code)
      enc Boolean.encCode :=
    Circuit.computableInPolyTime_code_wiring hn (Circuit.computableInPolyTime_withFinUnary_val_binary id')
  have hR : ComputableInPolyTime
      (fun a => (Circuit.wiring Boolean.signature (Fin.natAdd (n a) : Fin (m a) → Fin (n a + m a))).code)
      enc Boolean.encCode := by
    apply Circuit.computableInPolyTime_code_wiring hm
    have h := id' (encIn := Circuit.encWithFinUnary enc m)
    exact binary_add' (unary_to_binary.comp (hn.comp (Circuit.computableInPolyTime_withFinUnary_fst h)))
      (Circuit.computableInPolyTime_withFinUnary_val_binary h)
  exact Circuit.computableInPolyTime_code_append arity (Circuit.computableInPolyTime_code_comp arity hA hL)
    (Circuit.computableInPolyTime_code_comp arity hB hR)

variable {F : def_pairing} {κ u v : ℕ}

abbrev scalarWord {G : EncodedGroup F κ} (a : G.Scalar) : def_bits (F.scalarLength κ) :=
  pairingNatWord _ a.val

abbrev scalarRowWord {G : EncodedGroup F κ} (row : Fin 2 → G.Scalar) :
    def_bits (F.scalarLength κ + F.scalarLength κ) :=
  bitsAppend (scalarWord (row 0)) (scalarWord (row 1))

theorem EncodedGroup.order_fits (G : EncodedGroup F κ) : G.order < 2 ^ F.scalarLength κ :=
  (BitString.equivFin _ (evalCircuit (F.orderCircuit κ) G.description)).isLt

/-- Every modular multiplication family with the prescribed semantics acts on canonical scalars. -/
theorem eval_groupScalarMul (G : EncodedGroup F κ) (hG : 0 < G.order)
    (C : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ))
    (hC : ∀ x y : def_bits (F.scalarLength κ),
      evalCircuit C (bitsAppend x y) = pairingNatWord (F.scalarLength κ)
        (ScalarArithmetic.Operation.residue .mul G.order (BitString.equivFin _ x).val
          (BitString.equivFin _ y).val))
    (x y : G.Scalar) : evalCircuit C (bitsAppend (scalarWord x) (scalarWord y)) = scalarWord (x * y) := by
  let _ : NeZero G.order := ⟨Nat.ne_of_gt hG⟩
  rw [hC, ScalarArithmetic.val_pairingNatWord (x.val_lt.trans G.order_fits),
    ScalarArithmetic.val_pairingNatWord (y.val_lt.trans G.order_fits),
    ScalarArithmetic.Operation.residue_eq_val .mul hG, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rfl

/-- Sum two independently produced words on the selected side of the same encoded group. -/
def EncodedGroup.addCircuitOutputs (G : EncodedGroup F κ) (s : PairingSide) {n m : ℕ}
    (A : def_circuit n (F.elementLength s κ)) (B : def_circuit m (F.elementLength s κ)) :
    def_circuit (n + m) (F.elementLength s κ) :=
  (G.addCircuit s).comp (A.parallel B)

@[simp] theorem EncodedGroup.eval_addCircuitOutputs (G : EncodedGroup F κ) (s : PairingSide)
    {n m : ℕ} (A : def_circuit n (F.elementLength s κ)) (B : def_circuit m (F.elementLength s κ))
    (x : def_bits n) (y : def_bits m) :
    evalCircuit (G.addCircuitOutputs s A B) (bitsAppend x y) =
      G.add s (evalCircuit A x) (evalCircuit B y) := by
  simp only [EncodedGroup.addCircuitOutputs, Circuit.eval_comp, eval_parallel_words,
    EncodedGroup.eval_addCircuit]

theorem EncodedGroup.gateCost_addCircuitOutputs (G : EncodedGroup F κ) (s : PairingSide)
    {n m : ℕ} (A : def_circuit n (F.elementLength s κ)) (B : def_circuit m (F.elementLength s κ)) :
    circuitGateCost (G.addCircuitOutputs s A B) =
      circuitGateCost A + circuitGateCost B + circuitGateCost (G.addCircuit s) := by
  simp [EncodedGroup.addCircuitOutputs, gateCost_parallel]

theorem EncodedGroup.computable_addCircuitOutputs {α : Type} {enc : α ↪ List Bool}
    {κ : α → ℕ} {group : ∀ a, EncodedGroup F (κ a)} (s : PairingSide) {n m : α → ℕ}
    {A : ∀ a, def_circuit (n a) (F.elementLength s (κ a))}
    {B : ∀ a, def_circuit (m a) (F.elementLength s (κ a))}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hAdd : ComputableInPolyTime (fun a => ((group a).addCircuit s).code) enc Boolean.encCode)
    (hA : ComputableInPolyTime (fun a => (A a).code) enc Boolean.encCode)
    (hB : ComputableInPolyTime (fun a => (B a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => ((group a).addCircuitOutputs s (A a) (B a)).code) enc Boolean.encCode :=
  Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_add' hn hm)) hAdd
    (computable_circuitParallel hn hm hA hB)

/-- The two public group elements of a matrix column are wired into the row product. -/
def quadWordRowCircuit (G : EncodedGroup F κ) (s : PairingSide) (a : Fin 2 → G.Word s) :
    def_circuit (F.scalarLength κ + F.scalarLength κ) (F.elementLength s κ) :=
  G.addCircuitOutputs s (fixCircuitSuffix (a 0) (G.smulCircuit s))
    (fixCircuitSuffix (a 1) (G.smulCircuit s))

@[simp] theorem eval_quadWordRowCircuit (G : EncodedGroup F κ) (s : PairingSide)
    (a : Fin 2 → G.Word s) (row : Fin 2 → G.Scalar) :
    evalCircuit (quadWordRowCircuit G s a) (scalarRowWord row) = quadWordRowProduct G s row a := by
  simp [quadWordRowCircuit, quadWordRowProduct]

theorem gateCost_quadWordRowCircuit_le (G : EncodedGroup F κ) (s : PairingSide)
    (a : Fin 2 → G.Word s) : circuitGateCost (quadWordRowCircuit G s a) ≤ 3 * F.gateBound κ + 10 := by
  have hMul := (circuitGateCost_le_circuitSize (G.smulCircuit s)).trans (G.circuitSize_smulCircuit_le s)
  have hAdd := (circuitGateCost_le_circuitSize (G.addCircuit s)).trans (G.circuitSize_addCircuit_le s)
  simp only [quadWordRowCircuit, G.gateCost_addCircuitOutputs, circuitGateCost_fixCircuitSuffix]
  omega

theorem computable_quadWordRowCircuit {α : Type} {enc : α ↪ List Bool}
    {P : Theorem.PairingImplementation F} {κ : α → ℕ} {group : ∀ a, EncodedGroup F (κ a)}
    (s : PairingSide) {values : ∀ a, Fin 2 → (group a).Word s}
    (valid : P.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hDescription : ComputableInPolyTime (fun a => List.ofFn (group a).description) enc encBits)
    (hValues : ∀ i : Fin 2, ComputableInPolyTime (fun a => List.ofFn (values a i)) enc encBits) :
    ComputableInPolyTime (fun a => (quadWordRowCircuit (group a) s (values a)).code) enc Boolean.encCode := by
  obtain ⟨hAdd, hSmul, _⟩ := EncodedGroup.computable_specializedCodes valid s hκ hDescription
  have hWidths := computable_pairingWidths valid
  have hScalar := hWidths.2.1.comp hκ
  have hElement := (hWidths.2.2 s).comp hκ
  have hScaled (i : Fin 2) : ComputableInPolyTime
      (fun a => (fixCircuitSuffix (values a i) ((group a).smulCircuit s)).code) enc Boolean.encCode :=
    computable_fixCircuitSuffix hElement hScalar (hValues i) hSmul
  exact EncodedGroup.computable_addCircuitOutputs s hScalar hScalar hAdd (hScaled 0) (hScaled 1)

namespace QuadEncodedPublicKey

variable (pk : QuadEncodedPublicKey F κ u v)

/-- The three `c₀` coordinates use the shared `r₀` scalars. -/
def c0Circuit (j : Fin 3) : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.elementLength .one κ) :=
  quadWordRowCircuit pk.group .one (fun i => pk.a₀ i j)

/-- A `y₁` coordinate receives the two `r₁` scalars and its first-list scalar. -/
def y1Circuit (j : Fin u) :
    def_circuit ((F.scalarLength κ + F.scalarLength κ) + F.scalarLength κ) (F.elementLength .one κ) :=
  pk.group.addCircuitOutputs .one (quadWordRowCircuit pk.group .one (fun i => pk.a₁One i j))
    (pk.group.bracketCircuit .one)

/-- A transmitted `y₂` coordinate receives the two `r₂` scalars and its second-list scalar. -/
def y2Circuit (j : Fin v) :
    def_circuit ((F.scalarLength κ + F.scalarLength κ) + F.scalarLength κ) (F.elementLength .two κ) :=
  pk.group.addCircuitOutputs .two (quadWordRowCircuit pk.group .two (fun i => pk.a₂ i j))
    (pk.group.bracketCircuit .two)

/-- A left cross term receives the two `r₀` scalars and the appropriate `r₁` and list scalars. -/
def y0LeftCircuit (M : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ))
    (i : Fin 2) (j : Fin v) :
    def_circuit ((F.scalarLength κ + F.scalarLength κ) + (F.scalarLength κ + F.scalarLength κ))
      (F.elementLength .one κ) :=
  pk.group.addCircuitOutputs .one (quadWordRowCircuit pk.group .one (fun a => pk.a₀w₀ a (.inl (i, j))))
    ((pk.group.bracketCircuit .one).comp M)

/-- A right cross term receives the two `r₀` scalars, one `r₂` scalar and the shared `y₁` word. -/
def y0RightCircuit (j : Fin u) (i : Fin 2) :
    def_circuit ((F.scalarLength κ + F.scalarLength κ) + (F.scalarLength κ + F.elementLength .one κ))
      (F.elementLength .one κ) :=
  pk.group.addCircuitOutputs .one (quadWordRowCircuit pk.group .one (fun a => pk.a₀w₀ a (.inr (j, i))))
    (pk.group.smulCircuit .one)

variable {omissions : Finset (Fin v)} (r : QuadEncTape pk.group.Scalar)
  (z₁ : Fin u → pk.group.Scalar) (z₂ : EasyPosition omissions → pk.group.Scalar)

theorem eval_c0Circuit (j : Fin 3) :
    evalCircuit (pk.c0Circuit j) (scalarRowWord r.r₀) = (quadEncryptWords pk r z₁ omissions z₂).c₀ j := by
  simp [c0Circuit, quadEncryptWords]

theorem eval_y1Circuit (j : Fin u) :
    evalCircuit (pk.y1Circuit j) (bitsAppend (scalarRowWord r.r₁) (scalarWord (z₁ j))) =
      (quadEncryptWords pk r z₁ omissions z₂).y₁ j := by
  simp [y1Circuit, quadEncryptWords]

theorem eval_y2Circuit (j : EasyPosition omissions) :
    evalCircuit (pk.y2Circuit j.val) (bitsAppend (scalarRowWord r.r₂) (scalarWord (z₂ j))) =
      (quadEncryptWords pk r z₁ omissions z₂).y₂ j := by
  simp [y2Circuit, quadEncryptWords, quadEncodedEntry, quadEncodedBase]

theorem eval_y0LeftCircuit (M : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ))
    (hM : ∀ a b : pk.group.Scalar, evalCircuit M (bitsAppend (scalarWord a) (scalarWord b)) = scalarWord (a * b))
    (i : Fin 2) (j : EasyPosition omissions) :
    evalCircuit (pk.y0LeftCircuit M i j.val)
      (bitsAppend (scalarRowWord r.r₀) (bitsAppend (scalarWord (r.r₁ i)) (scalarWord (z₂ j)))) =
        (quadEncryptWords pk r z₁ omissions z₂).y₀Left i j := by
  simp [y0LeftCircuit, quadEncryptWords, quadEncodedEntry, quadEncodedBase, Circuit.eval_comp, hM]

theorem eval_y0RightCircuit (j : Fin u) (i : Fin 2) :
    evalCircuit (pk.y0RightCircuit j i)
      (bitsAppend (scalarRowWord r.r₀) (bitsAppend (scalarWord (r.r₂ i))
        ((quadEncryptWords pk r z₁ omissions z₂).y₁ j))) = (quadEncryptWords pk r z₁ omissions z₂).y₀Right j i := by
  simp [y0RightCircuit, quadEncryptWords]

theorem gateCost_c0Circuit_le (j : Fin 3) : circuitGateCost (pk.c0Circuit j) ≤ 3 * F.gateBound κ + 10 :=
  gateCost_quadWordRowCircuit_le _ _ _

private theorem gateCost_addBracket_le (s : PairingSide) (a : Fin 2 → pk.group.Word s) :
    circuitGateCost (pk.group.addCircuitOutputs s (quadWordRowCircuit pk.group s a) (pk.group.bracketCircuit s)) ≤
      5 * F.gateBound κ + 16 := by
  rw [pk.group.gateCost_addCircuitOutputs]
  have hRow := gateCost_quadWordRowCircuit_le pk.group s a
  have hBracket := (circuitGateCost_le_circuitSize (pk.group.bracketCircuit s)).trans (pk.group.circuitSize_bracketCircuit_le s)
  have hAdd := (circuitGateCost_le_circuitSize (pk.group.addCircuit s)).trans (pk.group.circuitSize_addCircuit_le s)
  omega

theorem gateCost_y1Circuit_le (j : Fin u) : circuitGateCost (pk.y1Circuit j) ≤ 5 * F.gateBound κ + 16 :=
  gateCost_addBracket_le pk _ _

theorem gateCost_y2Circuit_le (j : Fin v) : circuitGateCost (pk.y2Circuit j) ≤ 5 * F.gateBound κ + 16 :=
  gateCost_addBracket_le pk _ _

theorem gateCost_y0LeftCircuit_le (M : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ))
    (i : Fin 2) (j : Fin v) :
    circuitGateCost (pk.y0LeftCircuit M i j) ≤ 5 * F.gateBound κ + 16 + circuitGateCost M := by
  have h := gateCost_addBracket_le pk .one (fun a => pk.a₀w₀ a (.inl (i, j)))
  simp only [y0LeftCircuit, pk.group.gateCost_addCircuitOutputs, circuitGateCost_comp] at ⊢
  rw [pk.group.gateCost_addCircuitOutputs] at h
  omega

theorem gateCost_y0RightCircuit_le (j : Fin u) (i : Fin 2) :
    circuitGateCost (pk.y0RightCircuit j i) ≤ 5 * F.gateBound κ + 14 := by
  have hRow := gateCost_quadWordRowCircuit_le pk.group .one (fun a => pk.a₀w₀ a (.inr (j, i)))
  have hMul := (circuitGateCost_le_circuitSize (pk.group.smulCircuit .one)).trans (pk.group.circuitSize_smulCircuit_le .one)
  have hAdd := (circuitGateCost_le_circuitSize (pk.group.addCircuit .one)).trans (pk.group.circuitSize_addCircuit_le .one)
  rw [y0RightCircuit, pk.group.gateCost_addCircuitOutputs]
  omega

section Uniform

variable {α : Type} {enc : α ↪ List Bool} {P : Theorem.PairingImplementation F}
    {index first second : α → ℕ} {key : ∀ a, QuadEncodedPublicKey F (index a) (first a) (second a)}
    (valid : P.Valid) (hIndex : ComputableInPolyTime index enc encUnary)
    (hDescription : ComputableInPolyTime (fun a => List.ofFn (key a).group.description) enc encBits)

include valid hIndex hDescription

/-- A `c₀` local block prints directly from the two public matrix entries for its coordinate. -/
theorem computable_c0Circuit {j : α → Fin 3}
    (hValues : ∀ i : Fin 2, ComputableInPolyTime (fun a => List.ofFn ((key a).a₀ i (j a))) enc encBits) :
    ComputableInPolyTime (fun a => ((key a).c0Circuit (j a)).code) enc Boolean.encCode :=
  computable_quadWordRowCircuit .one valid hIndex hDescription hValues

private theorem computable_rowAndBracket (s : PairingSide) {values : ∀ a, Fin 2 → (key a).group.Word s}
    (hValues : ∀ i : Fin 2, ComputableInPolyTime (fun a => List.ofFn (values a i)) enc encBits) :
    ComputableInPolyTime (fun a => ((key a).group.addCircuitOutputs s
      (quadWordRowCircuit (key a).group s (values a)) ((key a).group.bracketCircuit s)).code)
      enc Boolean.encCode := by
  obtain ⟨hAdd, _, hBracket⟩ := EncodedGroup.computable_specializedCodes valid s hIndex hDescription
  have hScalar := (computable_pairingWidths valid).2.1.comp hIndex
  exact EncodedGroup.computable_addCircuitOutputs s (unary_add' hScalar hScalar) hScalar hAdd
    (computable_quadWordRowCircuit s valid hIndex hDescription hValues) hBracket

/-- A `y₁` block prints from its publicly selected column. -/
theorem computable_y1Circuit {j : ∀ a, Fin (first a)}
    (hValues : ∀ i : Fin 2, ComputableInPolyTime (fun a => List.ofFn ((key a).a₁One i (j a))) enc encBits) :
    ComputableInPolyTime (fun a => ((key a).y1Circuit (j a)).code) enc Boolean.encCode :=
  computable_rowAndBracket valid hIndex hDescription .one hValues

/-- A `y₂` block prints from its publicly selected column. -/
theorem computable_y2Circuit {j : ∀ a, Fin (second a)}
    (hValues : ∀ i : Fin 2, ComputableInPolyTime (fun a => List.ofFn ((key a).a₂ i (j a))) enc encBits) :
    ComputableInPolyTime (fun a => ((key a).y2Circuit (j a)).code) enc Boolean.encCode :=
  computable_rowAndBracket valid hIndex hDescription .two hValues

/-- A left cross term also consumes the uniformly printed scalar multiplier. -/
theorem computable_y0LeftCircuit {i : α → Fin 2} {j : ∀ a, Fin (second a)}
    {M : ∀ a, def_circuit (F.scalarLength (index a) + F.scalarLength (index a)) (F.scalarLength (index a))}
    (hM : ComputableInPolyTime (fun a => (M a).code) enc Boolean.encCode)
    (hValues : ∀ k : Fin 2,
      ComputableInPolyTime (fun a => List.ofFn ((key a).a₀w₀ k (.inl (i a, j a)))) enc encBits) :
    ComputableInPolyTime (fun a => ((key a).y0LeftCircuit (M a) (i a) (j a)).code) enc Boolean.encCode := by
  obtain ⟨hAdd, _, hBracket⟩ := EncodedGroup.computable_specializedCodes valid .one hIndex hDescription
  have hScalar := (computable_pairingWidths valid).2.1.comp hIndex
  have hRowWidth := unary_add' hScalar hScalar
  have hScaledBracket := Circuit.computableInPolyTime_code_comp (unary_to_binary.comp hRowWidth) hBracket hM
  exact EncodedGroup.computable_addCircuitOutputs .one hRowWidth hRowWidth hAdd
    (computable_quadWordRowCircuit .one valid hIndex hDescription hValues) hScaledBracket

/-- A right cross term prints with the shared `y₁` group-word input left dynamic. -/
theorem computable_y0RightCircuit {j : ∀ a, Fin (first a)} {i : α → Fin 2}
    (hValues : ∀ k : Fin 2,
      ComputableInPolyTime (fun a => List.ofFn ((key a).a₀w₀ k (.inr (j a, i a)))) enc encBits) :
    ComputableInPolyTime (fun a => ((key a).y0RightCircuit (j a) (i a)).code) enc Boolean.encCode := by
  obtain ⟨hAdd, hSmul, _⟩ := EncodedGroup.computable_specializedCodes valid .one hIndex hDescription
  have hWidth := computable_pairingWidths valid
  have hScalar := hWidth.2.1.comp hIndex
  have hElement := (hWidth.2.2 .one).comp hIndex
  exact EncodedGroup.computable_addCircuitOutputs .one (unary_add' hScalar hScalar) (unary_add' hScalar hElement) hAdd
    (computable_quadWordRowCircuit .one valid hIndex hDescription hValues) hSmul

end Uniform

end QuadEncodedPublicKey

end Obfuscation.FE1

end
