module

public import Obfuscation.Lib.FE1.SelectorWeightsLaw

/-!
Outside Lean: Cslib.BitString.ofFn_ofList and cslib-frontier's
PrimeOrderGroupFamily.smul_generator_injective, plus Lean's list and Fin encoding lemmas.

Checks parsing written group triples and recovering the unique double-zero flag and payload.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

private theorem selectorReadWriteField {cap : ℕ} (word : List Bool) (hword : word.length ≤ cap) :
    selectorReadField (selectorWriteField cap word) = some word := by
  have hlen : (word ++ true :: List.replicate (cap - word.length) false).length = cap + 1 := by
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  unfold selectorReadField selectorWriteField
  rw [Cslib.BitString.ofFn_ofList hlen, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.append_assoc, List.dropWhile_append_of_pos]
  · simp
  · intro b hb
    have : b = false := List.eq_of_mem_replicate hb
    simp [this]

variable {F : def_pairing} {κ r : ℕ} {d : F.Desc κ}

private theorem selectorReadWriteElement (s : PairingSide) (x : F.Carrier s κ d) :
    selectorReadElement F κ s (selectorWriteElement s x) = some (F.encode s κ d x) := by
  let raw := s.word F.family (F.publicDesc κ d) x
  have hraw : raw.length ≤ (F.format κ).elementCap s := (F.format κ).elementFits s d x
  have hw : raw.length ≤ F.elementLength s κ := by
    change raw.length ≤ 2 * (F.format κ).elementCap s + 1
    change raw.length ≤ (F.format κ).elementCap s at hraw
    omega
  unfold selectorReadElement selectorWriteElement
  rw [selectorReadWriteField raw hw]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_left hraw]
  rfl

private theorem selectorReadWriteShare (x : QuadOmitted F κ d) :
    selectorReadShare F κ (selectorWriteShare x) = some (selectorEncodeOmitted x) := by
  let two := selectorWriteElement .two x.two
  let one₀ := selectorWriteElement .one (x.one 0)
  let one₁ := selectorWriteElement .one (x.one 1)
  let joined := bitsAppend two (bitsAppend one₀ one₁)
  have hword : (fun i => selectorWriteShare x (Fin.cast (by
      simp only [SelectorPayWidth, selectorPayWidth, Bilinear.payloadShareLength]
      omega) i)) = joined := by
    funext i
    unfold selectorWriteShare selectorJoinShareFields
    congr 1
  unfold selectorReadShare
  simp only [hword, joined]
  have bitsL {n m : ℕ} (a : def_bits n) (b : def_bits m) : bitsLeft (bitsAppend a b) = a :=
    funext (Fin.append_left a b)
  have bitsR {n m : ℕ} (a : def_bits n) (b : def_bits m) : bitsRight (bitsAppend a b) = b :=
    funext (Fin.append_right a b)
  simp only [bitsL, bitsR, two, one₀, one₁, selectorReadWriteElement, Option.bind_eq_bind, Option.bind_some]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem selectorMultiplyShares_encode (hi lo : QuadOmitted F κ d) :
    selectorMultiplyShares F κ (F.encodeDesc κ d) (selectorEncodeOmitted hi)
      (selectorEncodeOmitted lo) = selectorEncodeOmitted (hi.add lo) := by
  apply Prod.ext
  · exact (F.operations κ .two).addCorrect d hi.two lo.two
  · funext i
    exact (F.operations κ .one).addCorrect d (hi.one i) (lo.one i)

private theorem selectorGuess_mem (g : SelectorGuess r) : g ∈ selectorGuessOrder r := by
  unfold selectorGuessOrder
  exact List.mem_flatMap.mpr ⟨g.1, List.mem_finRange _, List.mem_map.mpr ⟨g.2, List.mem_finRange _, rfl⟩⟩

private theorem selectorFind_unique {width : ℕ} (good : SelectorGuess r)
    (zero : def_bits width) (flag : SelectorGuess r → Fin 2 → def_bits width)
    (hflag : ∀ g, flag g 0 = zero ∧ flag g 1 = zero ↔ g = good) :
    selectorFindZeroFlag r zero flag = some good := by
  unfold selectorFindZeroFlag
  let ok := fun g => decide (flag g 0 = zero ∧ flag g 1 = zero)
  change (selectorGuessOrder r).find? ok = some good
  have hh : ((selectorGuessOrder r).find? ok).isSome :=
    List.find?_isSome.mpr ⟨good, selectorGuess_mem good, decide_eq_true ((hflag good).mpr rfl)⟩
  cases heq : (selectorGuessOrder r).find? ok with
  | none => simp [heq] at hh
  | some g =>
    have htest : ok g = true := List.find?_some heq
    have hg : g = good := (hflag g).mp (of_decide_eq_true htest)
    rw [hg]

theorem selectorRecover_of_outputs (next : F.Desc κ) (good : SelectorGuess r)
    (out : SelectorGuess r → SelectorPayloadBit F κ → Fin 2 → F.Scalar κ next)
    (hi lo : QuadOmitted F κ d)
    (hflag : ∀ g, out g (selectorFlagBit F κ) = 0 ↔ g = good)
    (hword : ∀ bit, out good bit 0 = selectorBitValue (selectorJoinPayload (selectorWriteShare hi)
      (selectorWriteShare lo) bit)) :
    selectorRecover F κ r next (F.encodeDesc κ d) (selectorTargetWords F κ next out) =
      some (good, selectorEncodeOmitted (hi.add lo)) := by
  let enc (a : F.Scalar κ next) := F.encode .target κ next (bracketElement F .target κ next a)
  have henc : Function.Injective enc :=
    ((F.format κ).encode_injective .target next).comp
      (F.family.GT.toFamily.smul_generator_injective (F.publicDesc κ next))
  let payload := selectorJoinPayload (selectorWriteShare hi) (selectorWriteShare lo)
  let zero := enc 0
  let one := enc 1
  have hzero : zero ≠ one := fun h => zero_ne_one (henc h)
  have hfound : selectorFindZeroFlag r zero
      (fun g i => enc (out g (selectorFlagBit F κ) i)) = some good := by
    apply selectorFind_unique
    intro g
    rw [← hflag g]
    constructor
    · rintro ⟨h₀, h₁⟩
      funext i
      fin_cases i
      · exact henc h₀
      · exact henc h₁
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
  have hfirst : ∀ b, enc (out good b 0) = if payload b then one else zero := by
    intro b
    rw [hword b]
    change enc (selectorBitValue (payload b)) = _
    cases payload b <;> rfl
  have hall : (List.finRange (SelectorPayloadLength F κ)).all
      (fun bit => decide (enc (out good bit 0) = zero ∨ enc (out good bit 0) = one)) = true := by
    apply List.all_eq_true.mpr
    intro b _
    rw [hfirst b]
    cases payload b <;> simp
  have hbit (b : SelectorPayloadBit F κ) : decide (enc (out good b 0) = one) = payload b := by
    rw [hfirst b]
    cases payload b <;> simp [hzero]
  have hpayload : (fun i => decide (enc (out good (Fin.cast (by
      simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
        selectorPayWidth, Bilinear.payloadLength]
      omega) i) 0) = one)) =
      bitsAppend (fun _ : Fin 1 => false) (bitsAppend (selectorWriteShare hi) (selectorWriteShare lo)) := by
    funext i
    rw [hbit]
    unfold payload selectorJoinPayload
    congr 1
  have read : selectorRecoverShares F κ r zero one (fun x => decide (x = one))
      (selectorTargetWords F κ next out) = some (good, selectorEncodeOmitted hi, selectorEncodeOmitted lo) := by
    unfold selectorRecoverShares
    change (do
      let guess ← selectorFindZeroFlag r zero (fun g i => enc (out g (selectorFlagBit F κ) i))
      let first := fun b => enc (out guess b 0)
      if (List.finRange (SelectorPayloadLength F κ)).all
          (fun b => decide (first b = zero ∨ first b = one)) then
        let shares : def_bits (SelectorPayWidth F κ + SelectorPayWidth F κ) :=
          bitsRight (fun i : Fin (1 + (SelectorPayWidth F κ + SelectorPayWidth F κ)) =>
            decide (first (Fin.cast (by
              simp only [SelectorPayloadLength, SelectorPayWidth, selectorPayloadLength,
                selectorPayWidth, Bilinear.payloadLength]
              omega) i) = one))
        let high ← selectorReadShare F κ (bitsLeft shares)
        let low ← selectorReadShare F κ (bitsRight shares)
        return (guess, high, low)
      else none) = _
    rw [hfound]
    simp only [Option.bind_eq_bind, Option.bind_some, hall, ite_true, hpayload]
    have hhi : bitsLeft
        (bitsRight (bitsAppend (fun _ : Fin 1 => false)
          (bitsAppend (selectorWriteShare hi) (selectorWriteShare lo)))) = selectorWriteShare hi := by
      funext i
      simp [bitsLeft, bitsRight, bitsAppend]
    have hlo : bitsRight
        (bitsRight (bitsAppend (fun _ : Fin 1 => false)
          (bitsAppend (selectorWriteShare hi) (selectorWriteShare lo)))) = selectorWriteShare lo := by
      funext i
      simp only [bitsRight, bitsAppend, Fin.append_right]
    simp only [hhi, hlo, selectorReadWriteShare, Option.bind_some, Option.pure_def]
  unfold selectorRecover
  change (do
    let (guess, high, low) ← selectorRecoverShares F κ r zero one (fun x => decide (x = one))
      (selectorTargetWords F κ next out)
    return (guess, selectorMultiplyShares F κ (F.encodeDesc κ d) high low)) = _
  rw [read]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, selectorMultiplyShares_encode]

end Obfuscation.FE1

end
