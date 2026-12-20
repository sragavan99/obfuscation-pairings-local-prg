module

public import Obfuscation.Lib.Bilinear.TileCompression
public import Obfuscation.Lib.Bilinear.RebucketFacts
public import Obfuscation.Lib.FE1.DescentCoefficientLaw
public import Obfuscation.Proofs.cor_layer_realise

/-!
Outside Lean: Mathlib's finite product equivalence (`finProdFinEquiv`) and ceiling division
(`ceilDiv_le_iff_le_mul`), and Lean's dependent state equality and finite ordinal laws.

Checks closure of the subtraction chain, the exact root coordinates, and its public recursive matrices.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open FE1

variable {k M m : ℕ} (s : Schedule k) (hk : 0 < k) (hM : 0 < M) (a : Addresses k M m)

/-- Every subtraction round, retaining empty shapes after the chain ends. -/
def tileRound : (n : ℕ) → (hn : n < k) → TileSymbolicState M m ⟨n, hn⟩ (s.B M ⟨n, hn⟩)
  | 0, _ => TileSymbolicState.root hk hM (s.B_pos M (firstRound hk))
  | n + 1, hn =>
    let v : Step k := ⟨n, by omega⟩
    (tileRound n (by omega)).cross v a (roundPartition s v) (s.B_pos M v.next)

def tileLayout : RealisationLayout k M where
  count := k
  round i := i
  width i := s.B M i
  shape i := (tileRound s hk hM a i.val i.isLt).shape
  subtraction i := if h : i.val + 1 < k then some ⟨i.val + 1, h⟩ else none

def tileLabels : TileLayoutLabels (tileLayout s hk hM a) m where
  width_pos i := s.B_pos M i
  multiplier i := (tileRound s hk hM a i.val i.isLt).multiplier
  multiplierLength i := (tileRound s hk hM a i.val i.isLt).multiplierLength
  column i := (tileRound s hk hM a i.val i.isLt).column

theorem tileLayout_wellShaped : (tileLayout s hk hM a).WellShaped s := by
  intro i
  refine ⟨?_, s.B_pos M i, fun v h => congrArg (s.B M) h⟩
  rcases i with ⟨n, hn⟩
  cases n with
  | zero =>
    intro hist
    change 0 < (Finset.univ : Finset (Fin M)).card ∧ 0 < 1 * (M ⌈/⌉ s.B M (firstRound hk))
    simp only [Finset.card_univ, Fintype.card_fin, one_mul]
    exact ⟨hM, by
      have h := (ceilDiv_le_iff_le_mul (s.B_pos M (firstRound hk))).mp
        (show M ⌈/⌉ s.B M (firstRound hk) ≤ M ⌈/⌉ s.B M (firstRound hk) by rfl)
      by_contra hc
      have hz : M ⌈/⌉ s.B M (firstRound hk) = 0 := Nat.eq_zero_of_not_pos hc
      simp [hz, Nat.not_le_of_gt hM] at h⟩
  | succ n => exact Shape.reduced_reduce _

theorem tileLayout_closed (X : Arrays k M m) :
    (tileLayout s hk hM a).Closed s (fun _ => a) ((tileLabels s hk hM a).states X) := by
  intro i v hi
  have h : i = v.round := hi
  subst i
  intro _ _ _
  have hv : v.round.val + 1 < k := v.next.isLt
  refine ⟨v.next, ?_, rfl, ?_⟩
  · change (if h : v.round.val + 1 < k then some (⟨v.round.val + 1, h⟩ : Fin k) else none) = _
    exact dite_eq_left hv
  · have h := TileSymbolicState.eval_cross v a (tileRound s hk hM a v.round.val v.round.isLt)
      (roundPartition s v) (s.B_pos M v.next) X
    exact congrArg RealisationLayout.packState h

theorem tileLayout_publicClosed : (tileLayout s hk hM a).PublicClosed s (fun _ => a) := by
  let X : Arrays k M m := fun _ _ _ => 0
  have hClosed := tileLayout_closed s hk hM a X
  intro i v hi _ _ hPos
  obtain ⟨j, hSub, hMaps, hPack⟩ := hClosed i v hi hPos
  exact ⟨j, hSub, hMaps, congrArg Sigma.fst hPack,
    congrArg (fun z : RealisationLayout.PackedState k M m => z.2.1) hPack,
    congrArg (fun z : RealisationLayout.PackedState k M m => z.2.2.shape) hPack⟩

/-- The rebucketed root cell for an original row and column. -/
def tileRootCell (i j : Fin M) :
    ((tileLayout s hk hM a).shape (firstRound hk)).Cell (s.B M (firstRound hk)) :=
  let B := s.B M (firstRound hk)
  let hB := s.B_pos M (firstRound hk)
  let z : Fin (M ⌈/⌉ B) := ⟨j.val / B, (Nat.div_lt_iff_lt_mul hB).mpr
    (j.isLt.trans_le (by
      have h : M ≤ B * (M ⌈/⌉ B) := (ceilDiv_le_iff_le_mul hB).mp le_rfl
      simpa [Nat.mul_comm] using h))⟩
  let b : Fin (1 * (M ⌈/⌉ B)) := finProdFinEquiv (0, z)
  ⟨⟨⟨0, by change 0 < 1; decide⟩, b⟩, ⟨i, Finset.mem_univ i⟩, ⟨j.val % B, Nat.mod_lt _ hB⟩⟩

theorem tileRootCell_value (X : Arrays k M m) (i j : Fin M) :
    ((tileLayout s hk hM a).state ((tileLabels s hk hM a).states X) (firstRound hk)).value a
      (tileRootCell s hk hM a i j) = arrayProduct a X i j := by
  let B := s.B M (firstRound hk)
  let hB := s.B_pos M (firstRound hk)
  let c : ((State.root hk hM X).rebucket hB).Cell := tileRootCell s hk hM a i j
  change ((State.root hk hM X).rebucket hB).value a c = _
  rw [State.rebucket_value, State.root_value]
  let d := (State.root hk hM X).rebucketCell hB c
  change arrayProduct a X i d.column = _
  have hmod : c.bucket.2.modNat.val = j.val / B := by
    change (finProdFinEquiv ((0 : Fin 1), (⟨j.val / B, _⟩ : Fin (M ⌈/⌉ B)))).modNat.val = _
    have hDiv : j.val / B < M ⌈/⌉ B := (Nat.div_lt_iff_lt_mul hB).mpr
      (j.isLt.trans_le (by
        have h : M ≤ B * (M ⌈/⌉ B) := (ceilDiv_le_iff_le_mul hB).mp le_rfl
        simpa [Nat.mul_comm] using h))
    simpa using Nat.mod_eq_of_lt hDiv
  have hDivMod : c.bucket.2.modNat.val * B + c.column.val = j.val := by
    change c.bucket.2.modNat.val * B + j.val % B = j.val
    rw [hmod, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hCol : d.column = j := by
    change rebucketColumn hB c.bucket.2.modNat c.column = j
    unfold rebucketColumn
    rw [dite_eq_left (show c.bucket.2.modNat.val * B + c.column.val < M from hDivMod.symm ▸ j.isLt)]
    exact Fin.ext hDivMod
  rw [hCol]

def tileRecursiveOutput : TileOutput :=
  let L := tileLayout s hk hM a
  let T := tileLabels s hk hM a
  T.tileOutput s (fun _ => a) fun i j => descentCellCoefficient s (fun _ => a) k
    (⟨firstRound hk, tileRootCell s hk hM a i j⟩ : L.Cell)

theorem tileRecursiveOutput_valid (hA : s.Admissible) : (tileRecursiveOutput s hk hM a).Valid k M m :=
  TileLayoutLabels.tileOutput_valid _ _ _ hM hA _

theorem tileRecursiveOutput_decodes {α : ℝ} (H : Setup k M m α) (X : Arrays k M m) (i j : Fin M) :
    let out := tileRecursiveOutput s hk hM a
    arrayProduct a X i j = bilinearValue (tileFirstList X).get (tileMatrix out i j) (tileSecondList X out).get := by
  let L := tileLayout s hk hM a
  let T := tileLabels s hk hM a
  let maps : Fin L.count → Addresses k M m := fun _ => a
  let coeff (i j : Fin M) := descentCellCoefficient s maps k (⟨firstRound hk, tileRootCell s hk hM a i j⟩ : L.Cell)
  obtain ⟨P, hP, hEval⟩ := Obfuscation.cor_layer_realise k M m α H s L maps
    (tileLayout_wellShaped s hk hM a) (tileLayout_publicClosed s hk hM a)
  have hMat (i j : Fin M) : coeff i j = P.coeff (firstRound hk) (tileRootCell s hk hM a i j) := by
    obtain ⟨_, _, _, _, _, _, _, hDepth, _, _, _⟩ := hP (firstRound hk) (tileRootCell s hk hM a i j)
    have hRound : (L.round (firstRound hk)).val = 0 := rfl
    apply descentCellCoefficient_eq_plan P hP k
    change P.depth (firstRound hk) (tileRootCell s hk hM a i j) < k
    omega
  have hZero : ∀ i j p q x, ((L.secondRecipes s maps).get q).1 = L.constantKey x → coeff i j p q = 0 := by
    intro i j p q x hq
    rw [hMat]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hz⟩ := hP (firstRound hk) (tileRootCell s hk hM a i j)
    exact hz x p q hq
  have hDecode := T.tileOutput_eval s maps X coeff hZero i j
  change arrayProduct a X i j = bilinearValue (tileFirstList X).get (tileMatrix (T.tileOutput s maps coeff) i j)
    (tileSecondList X (T.tileOutput s maps coeff)).get
  rw [hDecode, hMat]
  exact (tileRootCell_value s hk hM a X i j).symm.trans
    (hEval (T.states X) (tileLayout_closed s hk hM a X) _ _)

end Obfuscation.Bilinear

end
