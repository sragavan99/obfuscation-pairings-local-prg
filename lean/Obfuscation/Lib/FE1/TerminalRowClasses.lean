module

public import Obfuscation.Lib.FE1.TerminalPlanAddresses
public import Obfuscation.Defs.Bilinear.RowGroups
import Mathlib.Data.Nat.Log

/-!
Outside Lean: cslib-frontier's `Synthesis.word_add`, `Synthesis.word_eq_const`,
`BitString.getLsbD_equivBitVec`, and `BitString.toNat_equivBitVec_eq_equivFin`;
Mathlib's `Finset.card_filter`, `Finset.card_bij`, `Finset.orderIsoOfFin`, and `BitVec.ofNat_add`.
Checks the live address-class membership, size and sorted row rank used to
split a public descent history into full blocks.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Bilinear

variable {α : Type} {n w : ℕ} {src : α → def_bits n}

/-- Compare a live Boolean word to a known constant at its full width. -/
theorem terminalWordEqConst_computes {word : α → def_bits w} {cost : ℕ}
    (h : QuadComputes src word cost) (v : BitVec w) :
    QuadComputes src (fun x (_ : Fin 1) => decide (BitString.equivBitVec (word x) = v)) (cost + (2 * w + 1)) := by
  obtain ⟨f, build, hf⟩ := h
  let result (x : def_bits n) (_ : Fin 1) := decide (BitString.equivBitVec (f x) = v)
  refine QuadComputes.of_bits (F := result) (fun x => by simp only [result, hf]) ?_
  have eq := Synthesis.word_eq_const (s := (inputs n ∪ {fun _ => false}) ∪ quadWordBits f)
    (fun x => BitString.equivBitVec (f x)) (fun i => by
      have hi : (fun x => (BitString.equivBitVec (f x)).getLsbD i.val) = (fun x => f x i) :=
        funext fun x => BitString.getLsbD_equivBitVec (f x) i
      rw [hi]
      exact Or.inr ⟨i, rfl⟩) v
  have hResult : quadWordBits result = {fun x => decide (BitString.equivBitVec (f x) = v)} := by
    ext z
    simp [quadWordBits, result]
  rw [hResult]
  exact build.trans eq

private theorem natWord_add_computes {a b : α → ℕ} {ca cb : ℕ}
    (hA : QuadComputes src (fun x => pairingNatWord w (a x)) ca)
    (hB : QuadComputes src (fun x => pairingNatWord w (b x)) cb) :
    QuadComputes src (fun x => pairingNatWord w (a x + b x)) (ca + cb + (12 * w + 1)) := by
  have h := quadCompute_scalarBinary (fun _ _ => false) (fun x => pairingNatWord w (a x))
    (fun x => pairingNatWord w (b x)) (QuadComputes.zero (src := src)) hA hB (fun _ x y => x + y)
    (k := 12 * w + 1) (fun s _ x y _ hx hy _ =>
      (Synthesis.word_add x y (fun i => hx ⟨i, rfl⟩) (fun i => hy ⟨i, rfl⟩)).mono
        Set.Subset.rfl Set.Subset.rfl (by omega))
  refine (h.eq_output fun x => ?_).budget (by omega)
  funext i
  rw [quadEquivBitVec_natWord, quadEquivBitVec_natWord, ← BitVec.ofNat_add]
  simp only [pairingNatWord, BitVec.getLsbD_ofNat, i.isLt, decide_true, Bool.true_and]

private theorem natWord_sum_computes {ι : Type} [Fintype ι] (terms : ι → α → ℕ) {cost : ℕ}
    (h : ∀ i, QuadComputes src (fun x => pairingNatWord w (terms i x)) cost) :
    QuadComputes src (fun x => pairingNatWord w (∑ i, terms i x)) (Fintype.card ι * (cost + (12 * w + 1))) := by
  have hZero : QuadComputes src (fun _ => pairingNatWord w 0) 0 :=
    QuadComputes.zero.eq_output (fun _ => by funext i; simp [pairingNatWord])
  simpa only [Nat.add_zero] using QuadComputes.sum (fun _ m => pairingNatWord w m) terms hZero h
    (fun _ _ _ _ h₁ h₂ => natWord_add_computes h₁ h₂)

variable {C : Configuration} {I : Instance}

abbrev terminalAddressWidth (C : Configuration) (I : Instance) := SPRG.addressWidth (C.nativeLength I)

abbrev terminalAddressDrawCost (C : Configuration) (I : Instance) : ℕ :=
  2 * terminalAddressWidth C I + terminalAddressWidth C I * (22 * (terminalAddressWidth C I + 1) + 3)

private theorem readAddress_computes {m : ℕ} (hm : 0 < m)
    {word : α → def_bits (SPRG.addressWidth m)} (hWord : QuadComputes src word 0) :
    QuadComputes src (fun x => pairingNatWord (SPRG.addressWidth m) (SPRG.readAddress hm (word x)).val)
      (2 * SPRG.addressWidth m + SPRG.addressWidth m * (22 * (SPRG.addressWidth m + 1) + 3)) := by
  let width := SPRG.addressWidth m
  have bound : m < 2 ^ width := (Nat.lt_succ_self m).trans_le (Nat.le_pow_clog (by decide) _)
  have modulus : (BitVec.ofNat width m).toNat = m := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have positive : 0 < (BitVec.ofNat width m).toNat := by rw [modulus]; exact hm
  have h := quadCompute_scalarUnary (src := src) (b := width) (k := width + width * (22 * (width + 1) + 3))
    (fun _ => pairingNatWord width m) word (QuadComputes.const (pairingNatWord width m)) hWord
    (fun (p a : BitVec width) => quadRemainder p a)
    (fun _ p a hp ha hzero => quadRemainder_synthesis p a hp ha hzero)
  refine (h.eq_output fun x => ?_).budget ?_
  · funext i
    rw [quadEquivBitVec_natWord]
    let a := BitString.equivBitVec (word x)
    have he : quadRemainder (BitVec.ofNat width m) a = BitVec.ofNat width (a.toNat % m) := by
      apply BitVec.eq_of_toNat_eq
      rw [quadRemainder_toNat _ positive, modulus]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ hm).trans bound)]
    change (quadRemainder (BitVec.ofNat width m) a).getLsbD i.val = _
    rw [he]
    simp only [a, BitString.toNat_equivBitVec_eq_equivFin, SPRG.readAddress, pairingNatWord,
      BitVec.getLsbD_ofNat, i.isLt, decide_true, Bool.true_and]
  · change width + 0 + (width + width * (22 * (width + 1) + 3)) ≤
      2 * width + width * (22 * (width + 1) + 3)
    omega

/-- Normalize a raw address with the frozen decoder's modulo rule. -/
theorem terminalRootAddress_computes (root : TerminalRoot C I) (p : Fin C.levels) (row : Fin (C.matrixSide I)) :
    QuadComputes terminalWiringSource (fun data => pairingNatWord (terminalAddressWidth C I)
      (rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p row).val) (terminalAddressDrawCost C I) :=
  (readAddress_computes (C.nativeLength_pos I) (terminalRootAddress_project root p row)).eq_output fun data =>
    congrArg (fun a : Fin (C.nativeLength I) => pairingNatWord (terminalAddressWidth C I) a.val)
      (terminalRootAddressWire_decode data root p row)

abbrev terminalAddressTestCost (C : Configuration) (I : Instance) :=
  terminalAddressDrawCost C I + (2 * terminalAddressWidth C I + 1)

/-- Public equality to one prescribed address is evaluated from the live root map. -/
theorem terminalRootAddressMatch_computes (root : TerminalRoot C I) (p : Fin C.levels)
    (row : Fin (C.matrixSide I)) (address : Fin (C.nativeLength I)) :
    QuadComputes terminalWiringSource (fun data (_ : Fin 1) =>
      decide (rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p row = address))
      (terminalAddressTestCost C I) := by
  let width := terminalAddressWidth C I
  have h := terminalWordEqConst_computes (terminalRootAddress_computes root p row) (BitVec.ofNat width address.val)
  apply h.eq_output
  intro data
  funext i
  let other := rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p row
  have bound : C.nativeLength I < 2 ^ width :=
    (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  change decide (BitString.equivBitVec (pairingNatWord width other.val) = BitVec.ofNat width address.val) =
    decide (other = address)
  simp only [quadEquivBitVec_natWord, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (address.isLt.trans bound),
    Nat.mod_eq_of_lt (other.isLt.trans bound), Fin.val_inj]

/-- Count the rows in an arbitrary live history with this address. -/
theorem terminalRowClassCard_computes (root : TerminalRoot C I) (p : Fin C.levels)
    (address : Fin (C.nativeLength I)) (rows : TerminalWiringData C I → Finset (Fin (C.matrixSide I)))
    (w cost : ℕ) (hRows : ∀ r, QuadComputes terminalWiringSource (fun data (_ : Fin 1) => decide (r ∈ rows data)) cost) :
    QuadComputes terminalWiringSource
      (fun data => pairingNatWord w ((rows data).filter fun r =>
        rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p r = address).card)
      (C.matrixSide I * (cost + (terminalAddressTestCost C I + 5 * w) + 4 * w + (12 * w + 1))) := by
  classical
  let member (r : Fin (C.matrixSide I)) (data : TerminalWiringData C I) : Prop :=
    r ∈ rows data ∧ rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p r = address
  let terms (r : Fin (C.matrixSide I)) (data : TerminalWiringData C I) : ℕ := if member r data then 1 else 0
  have hZero : QuadComputes (terminalWiringSource (C := C) (I := I)) (fun _ => pairingNatWord w 0) 0 :=
    (QuadComputes.zero (src := terminalWiringSource (C := C) (I := I))).eq_output (fun _ => by funext i; simp [pairingNatWord])
  have hTerm (r : Fin (C.matrixSide I)) :
      QuadComputes terminalWiringSource (fun data => pairingNatWord w (terms r data))
        (cost + (terminalAddressTestCost C I + 5 * w) + 4 * w) := by
    have hMatch := (terminalRootAddressMatch_computes root p r address).mux (QuadComputes.const (pairingNatWord w 1)) hZero
    refine ((hRows r).mux hMatch hZero).eq_output (fun data => ?_) |>.budget (by omega)
    by_cases hr : r ∈ rows data
    · by_cases ha : rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p r = address
      <;> simp only [hr, ha, terms, member, true_and, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    · simp only [hr, terms, member, false_and, decide_false, Bool.false_eq_true, ite_false]
  have h := natWord_sum_computes terms hTerm
  refine (h.eq_output fun data => congrArg (pairingNatWord w) ?_).budget ?_
  · simp only [Finset.card_filter]
    have hRowsEq : rows data = Finset.univ.filter (fun r => r ∈ rows data) := by ext; simp
    rw [hRowsEq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ∈ rows data
    <;> simp only [terms, member, hr, true_and, false_and, ite_true, ite_false]
  · rw [Fintype.card_fin]

/-- Count just the earlier rows of an address class, in the order used by the descent. -/
theorem terminalRowPrefixCard_computes (root : TerminalRoot C I) (p : Fin C.levels)
    (address : Fin (C.nativeLength I)) (rows : TerminalWiringData C I → Finset (Fin (C.matrixSide I)))
    (endRow : Fin (C.matrixSide I)) (w cost : ℕ)
    (hRows : ∀ r, QuadComputes terminalWiringSource (fun data (_ : Fin 1) => decide (r ∈ rows data)) cost) :
    QuadComputes terminalWiringSource (fun data => pairingNatWord w
      (((rows data).filter fun r => r < endRow).filter fun r =>
        rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p r = address).card)
      (C.matrixSide I * (cost + (terminalAddressTestCost C I + 5 * w) + 4 * w + (12 * w + 1))) := by
  apply terminalRowClassCard_computes
  intro r
  by_cases hr : r < endRow
  · exact (hRows r).eq_output (fun data => by simp only [Finset.mem_filter, hr, and_true])
  · refine (QuadComputes.zero (src := terminalWiringSource (C := C) (I := I))).eq_output
      (fun data => by simp only [Finset.mem_filter, hr, and_false, decide_false]) |>.budget (Nat.zero_le _)

private theorem orderIsoOfFin_symm_eq_card_lt {M : ℕ} (s : Finset (Fin M)) (i : s) :
    ((s.orderIsoOfFin rfl).symm i).val = (s.filter fun r => r < i.val).card := by
  let E := s.orderIsoOfFin rfl
  let rank := E.symm i
  change rank.val = (s.filter fun r => r < i.val).card
  rw [← Fintype.card_fin rank.val, ← Finset.card_univ]
  let lift : Fin rank.val → Fin s.card := Fin.castLE rank.isLt.le
  refine Finset.card_bij (fun j _ => (E (lift j)).val) ?_ ?_ ?_
  · intro j _
    apply Finset.mem_filter.mpr
    refine ⟨(E (lift j)).property, ?_⟩
    have hlt : lift j < rank := j.isLt
    exact (E.strictMono hlt).trans_eq (E.apply_symm_apply i)
  · intro a _ b _ hab
    exact Fin.castLE_injective _ (E.injective (Subtype.ext hab))
  · intro b hb
    obtain ⟨hb, hlt⟩ := Finset.mem_filter.mp hb
    let j := E.symm ⟨b, hb⟩
    have hj : j < rank := E.symm.strictMono hlt
    refine ⟨⟨j.val, hj⟩, Finset.mem_univ _, ?_⟩
    change (E j).val = b
    rw [E.apply_symm_apply ⟨b, hb⟩]

theorem rowRank_prefixCard {M m : ℕ} (sh : Shape M) (addr : Fin M → Fin m) (h : sh.History)
    (i : sh.Row h) :
    (rowRank sh addr h i).val = (((sh.rows h).filter (fun r => r < i.val)).filter
      (fun r => addr r = addr i.val)).card := by
  unfold rowRank
  rw [orderIsoOfFin_symm_eq_card_lt]
  apply congrArg Finset.card
  ext r
  simp only [rowClass, Finset.mem_filter]
  tauto

end Obfuscation.FE1

end
