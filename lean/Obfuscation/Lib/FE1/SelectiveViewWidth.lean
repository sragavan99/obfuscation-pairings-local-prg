module

public import Obfuscation.Defs.FE1.NativeView
import Obfuscation.Lib.FE1.SelectiveColumnWidths
import Obfuscation.Lib.FE1.SelectiveLayoutWidth
import Obfuscation.Lib.FE1.SelectivePublicBounds
import Obfuscation.Lib.FE1.PublicWorkIssuedKey
import Obfuscation.Lib.FE1.NativeReadLaw
import Obfuscation.Proofs.lem_dims

/-!
Checks the fixed polynomial width of the native selective view, including
both copies of the public key and the layout at the requested arity.
Outside Lean: Mathlib's `PMF.mem_support_bind_iff`, `PMF.mem_support_map_iff`,
`Polynomial.eval_monomial`, `Polynomial.eval_add`, `Polynomial.eval_mul`,
and `Polynomial.eval_pow`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Routing Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem gridLog_positive (shape : C.ValidInstance I) : 0 < C.gridLog I := by
  have h := (lem_dims C.generator C.compression C.constants I shape).1
  rw [← I.routingWidth_eq] at h
  by_contra! hq
  have zero : C.gridLog I = 0 := Nat.eq_zero_of_le_zero hq
  change 4 * Real.sqrt I.functionCap ≤ (M (C.gridLog I) : ℝ) at h
  rw [zero] at h
  have one : (1 : ℝ) ≤ Real.sqrt I.functionCap := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast shape.2.2.1)
  norm_num [Routing.M] at h
  linarith

theorem layoutFrame_monomial (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (key : FunctionalKey C I o) :
    key.layoutFrame.length ≤ 22000 * I.innerY C.generator C.compression C.constants ^
      (2 * (3 * C.constants.functionRootDegree + 1)) := by
  let Y := I.innerY C.generator C.compression C.constants
  let H := C.constants.functionRootDegree
  let s := Y ^ (3 * H + 1)
  let cells := D (C.gridLog I) * siteCount (C.gridLog I)
  have yPos : 0 < Y := I.innerY_pos ..
  have sPos : 1 ≤ s := pow_pos yPos _
  have hM : C.matrixSide I ≤ Y ^ H := publicWork_matrixSide_le C I shape
  have hMPos : 1 ≤ C.matrixSide I := Nat.two_pow_pos _
  have hQ : C.gridLog I ≤ C.matrixSide I := Nat.lt_two_pow_self.le
  have hD : D (C.gridLog I) ≤ 9 * C.matrixSide I := by
    change 1 + 4 * (2 * C.gridLog I) ≤ _
    omega
  have cellsBound : cells ≤ 9 * s := by
    change D (C.gridLog I) * siteCount (C.gridLog I) ≤ _
    rw [siteCount_eq]
    calc
      _ ≤ (9 * C.matrixSide I) * (Y ^ H * Y ^ H) :=
        Nat.mul_le_mul hD (Nat.mul_le_mul hM hM)
      _ ≤ (9 * Y ^ H) * (Y ^ H * Y ^ H) := by gcongr
      _ = 9 * Y ^ (3 * H) := by rw [Nat.mul_comm 3 H, pow_mul, pow_succ, pow_two]; ring
      _ ≤ 9 * s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right yPos (by omega))
  have message : I.messageWidth ≤ s := (publicWork_message_security_le C I).1.trans (by
    change Y ≤ Y ^ (3 * H + 1)
    simpa only [pow_one] using Nat.pow_le_pow_right yPos (by omega : 1 ≤ 3 * H + 1))
  have outputs : o ≤ s := by
    have cap : o ≤ I.functionCap :=
      (Nat.le_add_left _ _).trans ((ports_le_circuitSize f.val).trans f.property)
    refine cap.trans ((publicWork_cap_le C I shape).trans ((Nat.pow_le_pow_left hM 2).trans ?_))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right yPos (by omega)
  have h₁ : cells * (601 + 2 * I.messageWidth) ≤ (9 * s) * (603 * s) :=
    Nat.mul_le_mul cellsBound (by omega)
  have h₂ : (o + 1) * (2 * cells + 3) ≤ (2 * s) * (21 * s) :=
    Nat.mul_le_mul (by omega) (by omega)
  have square : s ≤ s ^ 2 := by
    simpa only [Nat.mul_one, pow_two] using Nat.mul_le_mul_left s sPos
  have h₃ : 4 * o + 9 ≤ 13 * s ^ 2 := by omega
  calc
    _ ≤ 4 * (cells * (601 + 2 * I.messageWidth)) + 2 * ((o + 1) * (2 * cells + 3)) + 4 * o + 9 :=
      keyLayoutFrame_length_le (gridLog_positive shape) key
    _ ≤ 4 * ((9 * s) * (603 * s)) + 2 * ((2 * s) * (21 * s)) + 13 * s ^ 2 := by
      rw [Nat.add_assoc (4 * _ + 2 * _) (4 * o) 9]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)) h₃
    _ = 21805 * s ^ 2 := by ring
    _ ≤ 22000 * s ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [show 2 * (3 * H + 1) = (3 * H + 1) * 2 by omega, pow_mul]

/-- The total encryption interface produces either an empty word or its typed ciphertext width. -/
theorem encrypt_length_le_wordWidth (pk : PublicKey C I) (x : def_bits I.messageWidth) (tape : List Bool) :
    (encrypt C I pk.word x tape).length ≤ Ciphertext.wordWidth C I pk.instructions := by
  have hRead : PublicKey.read C I pk.word = some (pk, []) := by
    simpa only [List.append_nil] using pk.read_word []
  simp only [encrypt, hRead, bind, Option.bind_some, List.isEmpty_nil, guard, ite_true, Option.pure_def]
  cases hE : encryptionState pk x tape with
  | none => simp
  | some E =>
    have he : E.pk = pk := by
      simp only [encryptionState] at hE
      split at hE
      · exact congrArg EncryptionData.pk (Option.some.inj hE).symm
      · cases hE
    simp only [Option.bind_some, Option.getD_some, Ciphertext.word_length_eq_width, he]
    exact le_rfl

/-- Fit every view sampled by the frozen native game in one polynomial width. -/
theorem exists_nativeViewWidth (C : Configuration) (valid : C.Valid) :
    ∃ p : Polynomial ℕ, ∀ I, C.ValidInstance I →
      NativeViewFits C I (p.eval (I.innerY C.generator C.compression C.constants)) := by
  by_cases h : ∃ I, C.ValidInstance I
  · obtain ⟨I₀, shape₀⟩ := h
    have hc := shape₀.2.2.2.2.2.1
    have floor := shape₀.2.2.2.2.2.2.1
    have hH := shape₀.2.2.2.2.2.2.2
    obtain ⟨w, dw, widths⟩ := exists_publicWidth_monomial valid hc floor hH
    obtain ⟨r, dr, roots⟩ := exists_rootColumns_monomial valid hc floor hH
    obtain ⟨m, dm, masses⟩ := exists_instructionMass_monomial valid hc floor hH
    obtain ⟨du, units⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor valid.2.2.1
    obtain ⟨u, _, hUnits⟩ := units C.constants.functionRootDegree hH
    let W := Polynomial.monomial dw w
    let R := Polynomial.monomial dr r
    let T := Polynomial.monomial dm m
    let U := Polynomial.monomial du u
    let A := Polynomial.monomial (2 * (3 * C.constants.functionRootDegree + 1)) 22000
    let p := W + (W + A + Polynomial.C 3 * U * Polynomial.C C.levels * (R + Polynomial.C 26 * U * T ^ 2)) + W
    refine ⟨p, fun I shape o f x word hword => ?_⟩
    let Y := I.innerY C.generator C.compression C.constants
    unfold selectiveWords at hword
    obtain ⟨pre, _, hword⟩ := (PMF.mem_support_bind_iff _ _ _).mp hword
    cases hPrep : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn pre) with
    | none =>
      simp only [hPrep, PMF.support_pure, Set.mem_singleton_iff] at hword
      subst word
      exact Nat.zero_le _
    | some S =>
      rw [hPrep] at hword
      obtain ⟨tail, _, hword⟩ := (PMF.mem_support_bind_iff _ _ _).mp hword
      obtain ⟨tape, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hword
      let key := S.issue (List.ofFn tail)
      let pk := key.publicKey
      have hp : pk.instructions = (publicPlan C I (C.rows I S.wirings) S.hk).instructions :=
        congrArg PublicPlan.instructions (publicWork_prepared_plan f _ hPrep)
      obtain ⟨_, hCt, hKey⟩ := widths I shape S.hk S.wirings
      have hPk : pk.word.length ≤ W.eval Y := by
        simpa only [W, Polynomial.eval_monomial] using hKey pk hp
      have hCtWord : (encrypt C I pk.word x (List.ofFn tape)).length ≤ W.eval Y := by
        have he := encrypt_length_le_wordWidth pk x (List.ofFn tape)
        rw [congrArg (Ciphertext.wordWidth C I) hp] at he
        exact he.trans (by simpa only [W, Polynomial.eval_monomial] using hCt)
      have hUnit : publicWorkUnit C I ≤ U.eval Y := by
        simpa only [U, Polynomial.eval_monomial] using hUnits I shape
      have hG : C.pairing.elementLength .two (C.groupIndex I) ≤ U.eval Y :=
        (publicWork_groupResource_le (I := I) valid).2 .two |>.trans hUnit
      have hL : 2 * SelectorPayloadLength C.pairing (C.groupIndex I) ≤ 26 * U.eval Y := by
        have h := Nat.mul_le_mul_left 2 ((publicWork_payload_le_unit (I := I) valid).trans
          (Nat.mul_le_mul_left _ hUnit))
        simpa only [← Nat.mul_assoc] using h
      have hMass : pk.instructions.publicWorkMass ≤ T.eval Y := by
        rw [hp]
        simpa only [T, Polynomial.eval_monomial] using masses I shape (C.rows I S.wirings) S.hk
      have hRoot : C.rootColumns I ≤ R.eval Y := by
        simpa only [R, Polynomial.eval_monomial] using roots I shape
      have hLayout : key.layoutFrame.length ≤ A.eval Y := by
        simpa only [A, Polynomial.eval_monomial] using layoutFrame_monomial shape f key
      have hSk := (key.word_length_le_columns).trans (show _ ≤ _ from
        Nat.add_le_add (Nat.add_le_add hPk hLayout)
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hG))
            (Nat.add_le_add hRoot (Nat.mul_le_mul hL (Nat.pow_le_pow_left hMass 2)))))
      change (pk.word ++ key.word ++ encrypt C I pk.word x (List.ofFn tape)).length ≤ p.eval Y
      simp only [List.length_append, p, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow]
      exact Nat.add_le_add (Nat.add_le_add hPk hSk) hCtWord
  · exact ⟨0, fun I shape => (h ⟨I, shape⟩).elim⟩

end Obfuscation.FE1

end
