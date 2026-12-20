module

public import Obfuscation.Lib.Univ.WordCircuit
public import Obfuscation.Lib.Univ.RouteColors

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

def registerFlip {width : ℕ} (half : ℕ) (p : Register width) : Register width :=
  BitVec.ofNat width (flipHalf half p.toNat)

def registerClip {width : ℕ} (half : ℕ) (p : Register width) : Register width :=
  BitVec.ofNat width (min (2 * half - 1) p.toNat)

def registerMin {width : ℕ} (p q : Register width) : Register width :=
  if p.toNat < q.toNat then p else q

/-- The two table reads and two half toggles in one alternating orbit step. -/
def registerWalk {half width : ℕ}
    (image inverse : Fin (2 * half) → Register width) (port : Register width) : Register width :=
  let v := RegisterSynthesis.read image (registerFlip half port) 0
  registerClip half (RegisterSynthesis.read inverse (registerFlip half v) 0)

private theorem registerWalk_value {half width : ℕ}
    (hWidth : 2 * half ≤ 2 ^ width) (π : Equiv.Perm (Fin (2 * half))) (p : Fin (2 * half)) :
    (registerWalk (fun i => BitVec.ofNat width (π i).val)
      (fun i => BitVec.ofNat width (π.symm i).val) (BitVec.ofNat width p.val)).toNat =
      (pairedWalk π p).val := by
  have bound (i : Fin (2 * half)) : i.val < 2 ^ width := i.isLt.trans_le hWidth
  have represent (i : Fin (2 * half)) : (BitVec.ofNat width i.val).toNat = i.val := by
    simp [Nat.mod_eq_of_lt (bound i)]
  have hFlip (i : Fin (2 * half)) : (registerFlip half (BitVec.ofNat width i.val)).toNat =
      (pairedPort i).val := by
    change (BitVec.ofNat width (flipHalf half (BitVec.ofNat width i.val).toNat)).toNat = _
    rw [represent]
    exact represent (pairedPort i)
  unfold registerWalk
  simp only [RegisterSynthesis.read_eq, hFlip, dite_eq_left (pairedPort p).isLt,
    dite_eq_left (pairedPort (π (pairedPort p))).isLt]
  unfold registerClip
  have hi := (pairedWalk π p).isLt
  dsimp only [pairedWalk] at hi ⊢
  rw [represent, min_eq_right (by omega)]
  exact represent _

/-- A table lookup algorithm for the minimum of one pinned orbit, with one register for
the current port and one for the smallest port visited so far. -/
def registerOrbit {half width : ℕ} (image inverse : Fin (2 * half) → Register width)
    (start : Register width) : Register width :=
  let initial := registerClip half start
  let step (state : Fin 2 → Register width) :=
    let p := registerWalk image inverse (state 0)
    ![p, registerMin p (state 1)]
  (step^[2 * half - 1] (fun _ => initial)) 1

private theorem registerClip_port {half width : ℕ} (hWidth : 2 * half ≤ 2 ^ width)
    (p : Fin (2 * half)) : registerClip half (BitVec.ofNat width p.val) = BitVec.ofNat width p.val := by
  have hp := p.isLt
  unfold registerClip
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hp.trans_le hWidth), min_eq_right (by omega)]

theorem registerOrbit_value {half width : ℕ}
    (hWidth : 2 * half ≤ 2 ^ width) (π : Equiv.Perm (Fin (2 * half))) (p : Fin (2 * half)) :
    (registerOrbit (fun i => BitVec.ofNat width (π i).val)
      (fun i => BitVec.ofNat width (π.symm i).val) (BitVec.ofNat width p.val)).toNat =
      orbitMinimum half (permTable π) p.val := by
  let im (i : Fin (2 * half)) := BitVec.ofNat width (π i).val
  let iv (i : Fin (2 * half)) := BitVec.ofNat width (π.symm i).val
  let start := BitVec.ofNat width p.val
  let bf (state : Fin 2 → Register width) :=
    let q := registerWalk im iv (state 0)
    ![q, registerMin q (state 1)]
  let nf := orbitStep half (permTable π)
  have hp := p.isLt
  have hCases (a : Register width) : BitVec.ofNat width a.toNat = a := by simp
  have hWalk (a : Register width) (ha : a.toNat < 2 * half) :
      (registerWalk im iv a).toNat = pairWalk half (permTable π) a.toNat := by
    let z : Fin (2 * half) := ⟨a.toNat, ha⟩
    have hb := registerWalk_value hWidth π z
    change (registerWalk im iv (BitVec.ofNat width a.toNat)).toNat = _ at hb
    rw [hCases] at hb
    rw [← show z.val = a.toNat from rfl, pairWalk_permTable]
    exact hb
  have hBound (a : Register width) (ha : a.toNat < 2 * half) :
      (registerWalk im iv a).toNat < 2 * half := by
    rw [hWalk a ha]
    have h := min_le_left (2 * half - 1)
      ((permTable π).2.getD (flipHalf half ((permTable π).1.getD (flipHalf half a.toNat) 0)) 0)
    unfold pairWalk
    omega
  have hb (t : ℕ) :
      let bs := bf^[t] (fun _ => start)
      let ns := nf^[t] (p.val, p.val)
      (bs 0).toNat = ns.1 ∧ (bs 1).toNat = ns.2 ∧ (bs 0).toNat < 2 * half := by
    induction t with
    | zero =>
      have hs : start.toNat = p.val := by simp [start, Nat.mod_eq_of_lt (hp.trans_le hWidth)]
      exact ⟨hs, hs, hs ▸ hp⟩
    | succ t ih =>
      obtain ⟨hCurrent, hMinimum, hIn⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      let prev := bf^[t] (fun _ => start)
      let q := registerWalk im iv (prev 0)
      have hq : q.toNat = pairWalk half (permTable π) ((nf^[t] (p.val, p.val)).1) :=
        (hWalk _ hIn).trans (congrArg (pairWalk half (permTable π)) hCurrent)
      have hmin : (registerMin q (prev 1)).toNat = min q.toNat (prev 1).toNat := by
        unfold registerMin
        split
        · rename_i h
          rw [min_eq_left (Nat.le_of_lt h)]
        · rename_i h
          rw [min_eq_right (Nat.le_of_not_gt h)]
      exact ⟨hq, hmin.trans (congrArg₂ min hq hMinimum), hBound _ hIn⟩
  have hFold (t : ℕ) (state : ℕ × ℕ) :
      (List.range t).foldl (fun a _ => nf a) state = nf^[t] state := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
  unfold registerOrbit orbitMinimum
  rw [registerClip_port hWidth p, min_eq_left (by omega : p.val ≤ 2 * half - 1)]
  change (bf^[2 * half - 1] (fun _ => start) 1).toNat =
    ((List.range (2 * half - 1)).foldl (fun a _ => nf a) (p.val, p.val)).2
  rw [hFold]
  exact (hb _).2.1

private theorem registerWalk_synthesis {n half width : ℕ} (hWidth : 0 < width)
    {s : Set (RegisterFn n width)} (image inverse : Fin (2 * half) → RegisterFn n width)
    (port : RegisterFn n width) (hImage : ∀ j, image j ∈ s) (hInverse : ∀ j, inverse j ∈ s)
    (hPort : port ∈ s) (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s {fun x => registerWalk (fun i => image i x) (fun i => inverse i x) (port x)}
      (16 * half + 3) := by
  let flip (x : Fin n → Register width) := registerFlip half (port x)
  let img (x : Fin n → Register width) := RegisterSynthesis.read (fun i => image i x) (flip x) 0
  let flip' (x : Fin n → Register width) := registerFlip half (img x)
  let inv (x : Fin n → Register width) := RegisterSynthesis.read (fun i => inverse i x) (flip' x) 0
  have h₁ : RegisterSynthesis s {flip} 1 := RegisterSynthesis.map hPort (registerFlip half)
  have h₂ : RegisterSynthesis (s ∪ {flip}) {img} (4 * (2 * half)) :=
    RegisterSynthesis.read_bound image flip (fun _ => 0) (fun j => Or.inl (hImage j))
      (Or.inr rfl) (Or.inl hZero) hWidth
  have h₃ : RegisterSynthesis (s ∪ ({flip} ∪ {img})) {flip'} 1 :=
    RegisterSynthesis.map (Or.inr (Or.inr rfl)) (registerFlip half)
  have h₄ : RegisterSynthesis (s ∪ (({flip} ∪ {img}) ∪ {flip'})) {inv} (4 * (2 * half)) :=
    RegisterSynthesis.read_bound inverse flip' (fun _ => 0) (fun j => Or.inl (hInverse j))
      (Or.inr (Or.inr rfl)) (Or.inl hZero) hWidth
  have h₅ : RegisterSynthesis (s ∪ ((({flip} ∪ {img}) ∪ {flip'}) ∪ {inv}))
      {fun x => registerWalk (fun i => image i x) (fun i => inverse i x) (port x)} 1 :=
    RegisterSynthesis.map (f := inv) (Or.inr (Or.inr rfl)) (registerClip half)
  exact ((((h₁.comp h₂).comp h₃).comp h₄).trans h₅).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Word-gate cost of the alternating orbit used by the actual program compiler. -/
theorem registerOrbit_synthesis {n half width : ℕ} (hWidth : 0 < width)
    {s : Set (RegisterFn n width)} (image inverse : Fin (2 * half) → RegisterFn n width)
    (port : RegisterFn n width) (hImage : ∀ j, image j ∈ s) (hInverse : ∀ j, inverse j ∈ s)
    (hPort : port ∈ s) (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s
      {fun x => registerOrbit (fun i => image i x) (fun i => inverse i x) (port x)}
      (1 + (2 * half - 1) * (16 * half + 4)) := by
  let initial (x : Fin n → Register width) := registerClip half (port x)
  have hInit : RegisterSynthesis s {initial} 1 := RegisterSynthesis.map hPort (registerClip half)
  let target (t : ℕ) (x : Fin n → Register width) : Fin 2 → Register width :=
    let step (state : Fin 2 → Register width) :=
      let p := registerWalk (fun i => image i x) (fun i => inverse i x) (state 0)
      ![p, registerMin p (state 1)]
    step^[t] (fun _ => initial x)
  have hStep (t : ℕ) : RegisterSynthesis (s ∪ Set.range (fun i x => target t x i))
      (Set.range fun i x => target (t + 1) x i) (16 * half + 4) := by
    let next (x : Fin n → Register width) :=
      registerWalk (fun i => image i x) (fun i => inverse i x) (target t x 0)
    have hWalk : RegisterSynthesis (s ∪ Set.range (fun i x => target t x i)) {next} (16 * half + 3) :=
      registerWalk_synthesis hWidth image inverse (fun x => target t x 0)
        (fun j => Or.inl (hImage j)) (fun j => Or.inl (hInverse j)) (Or.inr ⟨0, rfl⟩) (Or.inl hZero)
    have hMin : RegisterSynthesis ((s ∪ Set.range (fun i x => target t x i)) ∪ {next})
        {fun x => registerMin (next x) (target t x 1)} 1 :=
      RegisterSynthesis.map₂ (f := next) (g := fun x => target t x 1)
        (Or.inr rfl) (Or.inl (Or.inr ⟨1, rfl⟩)) registerMin
    refine (hWalk.comp hMin).mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨i, rfl⟩
    have hSucc (x : Fin n → Register width) :
        target (t + 1) x = ![next x, registerMin (next x) (target t x 1)] := by
      simp only [target, Function.iterate_succ_apply', next]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact Or.inl (funext fun x => by change target (t + 1) x 0 = _; rw [hSucc]; rfl)
    · exact Or.inr (funext fun x => by change target (t + 1) x 1 = _; rw [hSucc]; rfl)
  have hRun (t : ℕ) : RegisterSynthesis s (Set.range fun i x => target t x i)
      (1 + t * (16 * half + 4)) := by
    induction t with
    | zero =>
      refine hInit.mono Set.Subset.rfl ?_ (by simp)
      rintro _ ⟨i, rfl⟩
      rfl
    | succ t ih =>
      exact (ih.trans (hStep t)).mono Set.Subset.rfl Set.Subset.rfl (by simp [Nat.succ_mul, Nat.add_assoc])
  exact (hRun _).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨1, rfl⟩) le_rfl

/-- The two orbit minima determine the same tie choice as the numbered router. -/
def registerColor {half width : ℕ} (image inverse : Fin (2 * half) → Register width)
    (port : Register width) : Register width :=
  if (registerOrbit image inverse port).toNat <
      (registerOrbit image inverse (registerFlip half port)).toNat then 1 else 0

theorem registerColor_value {half width : ℕ}
    (hWidth : 2 * half ≤ 2 ^ width) (π : Equiv.Perm (Fin (2 * half))) (p : Fin (2 * half)) :
    registerColor (fun i => BitVec.ofNat width (π i).val)
      (fun i => BitVec.ofNat width (π.symm i).val) (BitVec.ofNat width p.val) =
      (if routeColor half (permTable π) p.val then 1 else 0) := by
  have hP : (BitVec.ofNat width p.val).toNat = p.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p.isLt.trans_le hWidth)]
  have hFlip : registerFlip half (BitVec.ofNat width p.val) = BitVec.ofNat width (pairedPort p).val := by
    rw [registerFlip, hP]
    rfl
  rw [registerColor, hFlip, registerOrbit_value hWidth π p, registerOrbit_value hWidth π (pairedPort p)]
  by_cases h : orbitMinimum half (permTable π) p.val <
      orbitMinimum half (permTable π) (flipHalf half p.val) <;> simp [routeColor, pairedPort, h]

theorem registerColor_synthesis {n half width : ℕ} (hWidth : 0 < width)
    {s : Set (RegisterFn n width)} (image inverse : Fin (2 * half) → RegisterFn n width)
    (port : RegisterFn n width) (hImage : ∀ j, image j ∈ s) (hInverse : ∀ j, inverse j ∈ s)
    (hPort : port ∈ s) (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s
      {fun x => registerColor (fun i => image i x) (fun i => inverse i x) (port x)}
      (4 + 2 * (2 * half - 1) * (16 * half + 4)) := by
  let flip (x : Fin n → Register width) := registerFlip half (port x)
  let orbit (x : Fin n → Register width) := registerOrbit (fun i => image i x) (fun i => inverse i x) (port x)
  let orbit' (x : Fin n → Register width) := registerOrbit (fun i => image i x) (fun i => inverse i x) (flip x)
  have hA : RegisterSynthesis s {orbit} (1 + (2 * half - 1) * (16 * half + 4)) :=
    registerOrbit_synthesis hWidth image inverse port hImage hInverse hPort hZero
  have hFlip : RegisterSynthesis s {flip} 1 := RegisterSynthesis.map hPort (registerFlip half)
  have hB : RegisterSynthesis (s ∪ ({orbit} ∪ {flip})) {orbit'} (1 + (2 * half - 1) * (16 * half + 4)) :=
    registerOrbit_synthesis hWidth image inverse flip (fun j => Or.inl (hImage j))
      (fun j => Or.inl (hInverse j)) (Or.inr (Or.inr rfl)) (Or.inl hZero)
  have hFinal : RegisterSynthesis (s ∪ (({orbit} ∪ {flip}) ∪ {orbit'}))
      {fun x => registerColor (fun i => image i x) (fun i => inverse i x) (port x)} 1 :=
    RegisterSynthesis.map₂ (f := orbit) (g := orbit')
      (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
      (fun a b => if a.toNat < b.toNat then 1 else 0)
  exact (((hA.union hFlip).comp hB).trans hFinal).mono Set.Subset.rfl Set.Subset.rfl (by ring_nf; omega)

end Obfuscation.Universal

end
