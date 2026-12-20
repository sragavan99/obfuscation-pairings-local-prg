module

public import Obfuscation.Lib.Univ.RequestCircuit
public import Obfuscation.Lib.Univ.NormalizationLayout
import Mathlib.Data.List.GetD

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

def registerFanout {S n o : ℕ} (x : RegisterCodeInput S n o) (i : ℕ) :
    Register (compilerRegisterWidth S n o) :=
  requestRegisterCount x (requestPositions S o) (BitVec.ofNat _ i)

def registerSitePrefix {S n o : ℕ} (x : RegisterCodeInput S n o) (i : ℕ) :
    Register (compilerRegisterWidth S n o) :=
  (List.range i).foldr (fun j acc =>
    BitVec.ofNat _ ((registerFanout x j).toNat - 2 + (if j < n then 0 else 1)) + acc)
    (BitVec.ofNat _ n)

/-- Three words describing the root and contiguous copy interval for one source. -/
def registerSite {S n o : ℕ} (x : RegisterCodeInput S n o) (i : ℕ) :
    Register (compilerRegisterWidth S n o) × Register (compilerRegisterWidth S n o) ×
      Register (compilerRegisterWidth S n o) :=
  let next := registerSitePrefix x i
  let copies := BitVec.ofNat _ ((registerFanout x i).toNat - 2)
  if i < n then (BitVec.ofNat _ i, next, copies)
  else (next, BitVec.ofNat _ (next.toNat + 1), copies)

theorem codeUses_length_bound {S n o : ℕ} (C : BoundedCircuit S n o) :
    (codeUses C.val.code).length ≤ 2 * S + o := by
  obtain ⟨hCount, hOutLen, hArity, _⟩ := code_validForRegisters C
  rw [← requestSources_eq C.val.code hCount hOutLen hArity, ← requestPositions_length S o]
  exact List.length_filterMap_le _ _

theorem registerSiteShape_fit (S n o : ℕ) :
    n + (n + S + 1) * (2 * S + o + 1) + 2 < 2 ^ compilerRegisterWidth S n o := by
  let b := S + n + o + 2
  have h1 : n + S + 1 ≤ b := by dsimp [b]; omega
  have h2 : 2 * S + o + 1 ≤ 2 * b := by dsimp [b]; omega
  have h3 : n + 2 ≤ b ^ 2 := by
    have hb : n + 2 ≤ b := by dsimp [b]; omega
    exact hb.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by dsimp [b]; omega))
  have h4 := Nat.mul_le_mul h1 h2
  have he : b * (2 * b) = 2 * b ^ 2 := by ring
  rw [he] at h4
  exact (show n + (n + S + 1) * (2 * S + o + 1) + 2 ≤ 128 * b ^ 2 by omega).trans_lt
    (compilerRegisterWidth_fit S n o)

theorem registerFanout_value {S n o : ℕ} (C : BoundedCircuit S n o) {i : ℕ} (hi : i ≤ n + S) :
    (registerFanout (compilerRegisterInput _ (def_code C)) i).toNat = countUses (codeUses C.val.code) i := by
  let width := compilerRegisterWidth S n o
  obtain ⟨hCount, hOut, hArity, _⟩ := code_validForRegisters C
  have hL := codeUses_length_bound C
  have hShape := registerSiteShape_fit S n o
  have hMul : 2 * S + o + 1 ≤ (n + S + 1) * (2 * S + o + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hiM : i < 2 ^ compilerRegisterWidth S n o := by
    have hi' : i ≤ n + (n + S + 1) * (2 * S + o + 1) + 2 := by
      have h := Nat.le_mul_of_pos_right (n + S + 1) (m := 2 * S + o + 1) (by omega)
      omega
    exact hi'.trans_lt hShape
  simp only [registerFanout, requestRegisterCount_value, requestSources_eq C.val.code hCount hOut hArity,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiM, countUses]
  apply Nat.mod_eq_of_lt
  have h := List.count_le_length (a := i) (l := codeUses C.val.code)
  exact (h.trans hL).trans_lt (by dsimp only [width] at *; omega)

private def sitePrefixNat (n : ℕ) (uses : List ℕ) (i : ℕ) : ℕ :=
  (List.range i).foldr (fun j acc => countUses uses j - 2 + (if j < n then 0 else 1) + acc) n

private theorem sitePrefixNat_succ (n : ℕ) (uses : List ℕ) (i : ℕ) :
    sitePrefixNat n uses (i + 1) = sitePrefixNat n uses i + (countUses uses i - 2 + (if i < n then 0 else 1)) := by
  rw [sitePrefixNat, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
  have h (xs : List ℕ) (m δ : ℕ) :
      xs.foldr (fun j acc => countUses uses j - 2 + (if j < n then 0 else 1) + acc) (δ + m) =
        xs.foldr (fun j acc => countUses uses j - 2 + (if j < n then 0 else 1) + acc) m + δ := by
    induction xs with
    | nil => simp only [List.foldr_nil]; omega
    | cons j rest ih => rw [List.foldr_cons, List.foldr_cons, ih]; omega
  exact h _ _ _

private theorem sitePrefixNat_bound (n : ℕ) (uses : List ℕ) (i : ℕ) :
    sitePrefixNat n uses i ≤ n + i * (uses.length + 1) := by
  induction i with
  | zero => simp [sitePrefixNat]
  | succ i ih =>
    have hCount : countUses uses i ≤ uses.length := List.count_le_length
    rw [sitePrefixNat_succ, Nat.succ_mul]
    split <;> omega

private theorem sitePrefixNat_eq {n : ℕ} {code : CircuitCode} {i : ℕ} (hi : i ≤ n + code.1.length) :
    let fanout := sourceFanoutList (n + code.1.length) code
    sitePrefixNat n (codeUses code) i = (allocationPrefix n fanout i).1 := by
  let fanout := sourceFanoutList (n + code.1.length) code
  have hlen : fanout.length = n + code.1.length := by simp [fanout, sourceFanoutList]
  change sitePrefixNat n (codeUses code) i = (allocationPrefix n fanout i).1
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < fanout.length := by omega
    have hFan : fanout.getD i 0 = countUses (codeUses code) i := by
      unfold fanout sourceFanoutList
      rw [List.getD_eq_getElem _ _ (by simpa only [fanout, sourceFanoutList] using hi'), List.getElem_map,
        List.getElem_range]
    have hNext := allocationPrefix_next (n := n) hi'
    change sitePrefixNat n (codeUses code) (i + 1) = (allocationPrefix n fanout (i+1)).1
    rw [sitePrefixNat_succ, ih (Nat.le_of_succ_le hi), hNext]
    have hFanGet := hFan
    rw [List.getD_eq_getElem?_getD] at hFanGet
    by_cases hn : i < n <;> simp [siteLayout, hFanGet, hn]; omega

private theorem registerSitePrefix_value {S n o : ℕ} (C : BoundedCircuit S n o)
    {i : ℕ} (hi : i ≤ n + S) :
    registerSitePrefix (compilerRegisterInput _ (def_code C)) i =
      BitVec.ofNat _ (sitePrefixNat n (codeUses C.val.code) i) := by
  let x : RegisterCodeInput S n o := compilerRegisterInput _ (def_code C)
  have h (items : List ℕ) (hItems : ∀ j ∈ items, j ≤ n + S) :
      items.foldr (fun j acc => BitVec.ofNat (compilerRegisterWidth S n o)
        ((registerFanout x j).toNat - 2 + (if j < n then 0 else 1)) + acc)
        (BitVec.ofNat (compilerRegisterWidth S n o) n) =
      BitVec.ofNat (compilerRegisterWidth S n o) (items.foldr
        (fun j acc => countUses (codeUses C.val.code) j - 2 + (if j < n then 0 else 1) + acc) n) := by
    induction items with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldr_cons, ih (fun i hi => hItems i (List.mem_cons_of_mem _ hi)),
        BitVec.ofNat_add_ofNat]
      rw [registerFanout_value C (hItems j List.mem_cons_self)]
  exact h (List.range i) (by intro j hj; exact (List.mem_range.mp hj).le.trans hi)

theorem registerSiteCopies_value {S n o : ℕ} (C : BoundedCircuit S n o)
    {i : ℕ} (hi : i ≤ n + S) :
    ((registerSite (compilerRegisterInput _ (def_code C)) i).2.2).toNat =
      countUses (codeUses C.val.code) i - 2 := by
  have hL := codeUses_length_bound C
  have hFit := registerSiteShape_fit S n o
  have hReq : 2 * S + o < 2 ^ compilerRegisterWidth S n o := by
    have h : 2 * S + o + 1 ≤ (n + S + 1) * (2 * S + o + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hCount : countUses (codeUses C.val.code) i ≤ 2 * S + o := List.count_le_length.trans hL
  have he : (registerSite (compilerRegisterInput _ (def_code C)) i).2.2 =
      BitVec.ofNat _ ((registerFanout (compilerRegisterInput _ (def_code C)) i).toNat - 2) := by
    unfold registerSite
    split <;> rfl
  rw [he, registerFanout_value C hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem registerSite_value {S n o : ℕ} (C : BoundedCircuit S n o)
    {i : ℕ} (hi : i < n + C.val.code.1.length) :
    let site := (allocateSitesList n (sourceFanoutList (n + C.val.code.1.length) C.val.code)).2.getD i (0, 0, 0)
    let r := registerSite (compilerRegisterInput _ (def_code C)) i
    (r.1.toNat, r.2.1.toNat, r.2.2.toNat) = site := by
  let width := compilerRegisterWidth S n o
  let x : RegisterCodeInput S n o := compilerRegisterInput width (def_code C)
  let fan := sourceFanoutList (n + C.val.code.1.length) C.val.code
  have hf : i < fan.length := by simpa [fan, sourceFanoutList] using hi
  have hCap := (code_validForRegisters C).1
  have hiCap : i ≤ n + S := by omega
  have hP := registerSitePrefix_value C hiCap
  have hNat := sitePrefixNat_eq (n := n) (code := C.val.code) hi.le
  dsimp only at hNat
  have hBound : (allocationPrefix n fan i).1 + 1 < 2 ^ width := by
    rw [← hNat]
    have hL := codeUses_length_bound C
    have ht := sitePrefixNat_bound n (codeUses C.val.code) i
    have hMul := Nat.mul_le_mul (show i ≤ n + S + 1 by omega) (Nat.add_le_add_right hL 1)
    have hFit := registerSiteShape_fit S n o
    exact (show sitePrefixNat n (codeUses C.val.code) i + 1 ≤ n + (n + S + 1) * (2 * S + o + 1) + 2 by
      omega).trans_lt hFit
  have hFan : fan.getD i 0 = countUses (codeUses C.val.code) i := by
    unfold fan sourceFanoutList
    rw [List.getD_eq_getElem _ _ (by simpa only [fan, sourceFanoutList] using hf), List.getElem_map,
      List.getElem_range]
  have hPrefix : (registerSitePrefix x i).toNat = (allocationPrefix n fan i).1 := by
    change registerSitePrefix x i = _ at hP
    have hLimit : (allocationPrefix n fan i).1 < 2 ^ width := by omega
    rw [hP, hNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLimit]
  have hCopy : (BitVec.ofNat width ((registerFanout x i).toNat - 2)).toNat = fan.getD i 0 - 2 := by
    rw [hFan, ← registerSiteCopies_value C hiCap]
    have he : (registerSite x i).2.2 = BitVec.ofNat width ((registerFanout x i).toNat - 2) := by
      unfold registerSite
      split <;> rfl
    rw [he]
  change ((registerSite x i).1.toNat, (registerSite x i).2.1.toNat, (registerSite x i).2.2.toNat) = _
  rw [allocateSitesList_read hf]
  unfold registerSite siteLayout
  by_cases hin : i < n
  · rw [ite_eq_left hin, ite_eq_left hin]
    dsimp only
    rw [hPrefix, hCopy, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hin.trans_le (by
      have hFit := registerSiteShape_fit S n o
      omega))]
  · rw [ite_eq_right hin, ite_eq_right hin]
    dsimp only
    rw [hPrefix, hCopy, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBound]

theorem registerSiteCopies_empty {S n o : ℕ} (C : BoundedCircuit S n o)
    {i : ℕ} (hi : n + C.val.code.1.length ≤ i) (hi' : i ≤ n + S) :
    (registerSite (compilerRegisterInput _ (def_code C)) i).2.2 = 0 := by
  have hAbsent : i ∉ codeUses C.val.code := by
    intro h
    have hlt := (code_validForRegisters C).2.2.2 _ h
    omega
  apply BitVec.toNat_inj.mp
  rw [registerSiteCopies_value C hi', countUses, List.count_eq_zero.mpr hAbsent, Nat.zero_sub,
    show (0 : Register (compilerRegisterWidth S n o)).toNat = 0 from BitVec.toNat_zero]

def registerSiteWires (S n o : ℕ) : Set (RegisterFn (codeLength S n o) (compilerRegisterWidth S n o)) :=
  Set.range (fun j : Fin (n + S) => fun x => (registerSite x j.val).1) ∪
    (Set.range (fun j : Fin (n + S) => fun x => (registerSite x j.val).2.1) ∪
      Set.range (fun j : Fin (n + S) => fun x => (registerSite x j.val).2.2))

def registerSiteCost (S n o : ℕ) : ℕ := (n + S) * (5 + 3 * (2 * S + o) + 2 * (n + S))

theorem registerSite_synthesis {S n o : ℕ}
    {s : Set (RegisterFn (codeLength S n o) (compilerRegisterWidth S n o))}
    (hRequests : requestSourceWires S n o ⊆ s)
    (hZero : (fun _ => (0 : Register (compilerRegisterWidth S n o))) ∈ s) :
    RegisterSynthesis s (registerSiteWires S n o) (registerSiteCost S n o) := by
  let width := compilerRegisterWidth S n o
  let m := codeLength S n o
  let candidates := requestPositions S o
  let fan (i : Fin (n + S)) (x : RegisterCodeInput S n o) := registerFanout x i.val
  let pre (i : Fin (n + S)) (x : RegisterCodeInput S n o) := registerSitePrefix x i.val
  let fanWires := Set.range fan
  let prefixWires := Set.range pre
  have hFanout : RegisterSynthesis s fanWires ((n + S) * (1 + 3 * (2 * S + o))) := by
    simpa only [fanWires, Fintype.card_fin] using
      RegisterSynthesis.family fan (1 + 3 * (2 * S + o)) (s := s) (fun i => by
        let w : Register width := BitVec.ofNat width i.val
        let f : RegisterFn m width := fun _ => w
        have hConst : RegisterSynthesis s {f} 1 := RegisterSynthesis.const w
        have hCount := requestRegisterCount_synthesis (s := s ∪ {f})
          (fun _ h => Or.inl (hRequests h)) candidates f (Or.inr rfl) (Or.inl hZero)
        simpa only [requestPositions_length, candidates, fan, registerFanout, f, w] using hConst.trans hCount)
  have hPrefix : RegisterSynthesis (s ∪ fanWires) prefixWires ((n + S) * (1 + 2 * (n + S))) := by
    simpa only [prefixWires, Fintype.card_fin] using
      RegisterSynthesis.family pre (1 + 2 * (n + S)) (s := s ∪ fanWires) (fun i => by
        let term (j : ℕ) (x : RegisterCodeInput S n o) :=
          BitVec.ofNat width ((registerFanout x j).toNat - 2 + (if j < n then 0 else 1))
        let start : RegisterFn m width := fun _ => BitVec.ofNat width n
        have hStart : RegisterSynthesis (s ∪ fanWires) {start} 1 := RegisterSynthesis.const (BitVec.ofNat width n)
        have hTerm (j : ℕ) (hj : j ∈ List.range i.val) : RegisterSynthesis (s ∪ fanWires) {term j} 1 := by
          have hIdx : j < n + S := (List.mem_range.mp hj).trans i.isLt
          exact RegisterSynthesis.map (f := fan ⟨j, hIdx⟩) (Or.inr ⟨⟨j, hIdx⟩, rfl⟩)
            (fun w => BitVec.ofNat width (w.toNat - 2 + (if j < n then 0 else 1)))
        have hRun := Synthesis.foldr (I := fullInterpretation (k := 2)) (· + ·) 1
          (fun a b => RegisterSynthesis.map₂ (f := a) (g := b) (by simp) (by simp) (· + ·))
          (List.range i.val) (f := term) (cost := fun _ => 1) hStart hTerm
        have hLe : i.val * (1 + 1) + 1 ≤ 1 + 2 * (n + S) := by have := i.isLt; omega
        have hRun' : RegisterSynthesis (s ∪ fanWires) {pre i} (i.val * (1+1)+1) := by
          simpa only [registerSitePrefix, pre, term, start, List.map_const', List.sum_replicate, smul_eq_mul,
            List.length_range] using hRun
        exact hRun'.mono Set.Subset.rfl Set.Subset.rfl hLe)
  let T := s ∪ (fanWires ∪ prefixWires)
  have hPre (i : Fin (n + S)) : pre i ∈ T := Or.inr (Or.inr ⟨i, rfl⟩)
  have hFan (i : Fin (n + S)) : fan i ∈ T := Or.inr (Or.inl ⟨i, rfl⟩)
  have hRoot := RegisterSynthesis.family (s := T)
    (fun i : Fin (n + S) => fun x => (registerSite x i.val).1) 1 fun i => by
      by_cases h : i.val < n
      · simpa only [registerSite, ite_eq_left h] using RegisterSynthesis.const (s := T) (BitVec.ofNat width i.val)
      · simpa only [registerSite, ite_eq_right h, pre] using
          (Synthesis.of_mem (I := fullInterpretation (k := 2)) (hPre i)).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
  have hFirst := RegisterSynthesis.family (s := T)
    (fun i : Fin (n + S) => fun x => (registerSite x i.val).2.1) 1 fun i => by
      by_cases h : i.val < n
      · simpa only [registerSite, ite_eq_left h, pre] using
          (Synthesis.of_mem (I := fullInterpretation (k := 2)) (hPre i)).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
      · simpa only [registerSite, ite_eq_right h, pre] using
          RegisterSynthesis.map (hPre i) (fun w => BitVec.ofNat width (w.toNat + 1))
  have hCopies := RegisterSynthesis.family (s := T)
    (fun i : Fin (n + S) => fun x => (registerSite x i.val).2.2) 1 fun i => by
      have he : (fun x => (registerSite x i.val).2.2) =
          fun x => BitVec.ofNat width ((fan i x).toNat - 2) := by
        funext x
        unfold registerSite fan
        split <;> rfl
      rw [he]
      exact RegisterSynthesis.map (hFan i) (fun w => BitVec.ofNat width (w.toNat - 2))
  refine ((hFanout.comp hPrefix).trans (hRoot.union (hFirst.union hCopies))).mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [registerSiteCost, Nat.mul_add, Fintype.card_fin, Nat.mul_one]
  omega

end Obfuscation.Universal

end
