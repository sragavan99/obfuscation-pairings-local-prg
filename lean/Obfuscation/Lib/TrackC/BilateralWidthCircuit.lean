module

public import Obfuscation.Lib.TrackC.BilateralScalarCircuit
public import Obfuscation.Lib.TrackC.BilateralWidthLaw
public import Obfuscation.Lib.TrackC.BilateralSerialization
public import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public noncomputable section

namespace Obfuscation

open Cslib.Circuits
open scoped BigOperators

private def indexedWiring {n o : ℕ} (index : Fin o → Fin n) : def_circuit n o :=
  Circuit.wiring Boolean.signature index

@[simp] private theorem eval_indexedWiring {n o : ℕ} (index : Fin o → Fin n) (bits : def_bits n) :
    evalCircuit (indexedWiring index) bits = bits ∘ index := rfl

@[simp] private theorem size_indexedWiring {n o : ℕ} (index : Fin o → Fin n) :
    (indexedWiring index).size = 0 := rfl

private def widthGateBudget (P : def_pairing) (κ : ℕ) : ℕ :=
  8 * P.gateBound κ + 6144 * (P.scalarLength κ + 1) ^ 2

private def scaleEntryCircuit {n : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin (P.elementLength side κ) → Fin n)
    (coin : Fin (2 ^ (2 * P.scalarLength κ))) : def_circuit n (P.elementLength side κ) :=
  let order := (P.orderCircuit κ).mapInputs desc
  let scalar := (scalarCoinCircuit _ coin).comp order
  (P.operations κ side).smul.comp
    ((indexedWiring desc).append (scalar.append (indexedWiring entry)))

private theorem eval_scaleEntryCircuit {n : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin (P.elementLength side κ) → Fin n)
    (coin : Fin (2 ^ (2 * P.scalarLength κ))) (d : P.Desc κ) (x : def_bits n)
    (a : P.Scalar κ d) (hd : x ∘ desc = P.encodeDesc κ d)
    (he : x ∘ entry = P.encode side κ d (bracketElement P side κ d a)) :
    evalCircuit (scaleEntryCircuit P κ side desc entry coin) x =
      P.encode side κ d (bracketElement P side κ d (quadScalarFromCoin (P.order κ d) coin * a)) := by
  simp only [scaleEntryCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_mapInputs,
    eval_indexedWiring, hd, he, P.orderCorrect κ d, eval_scalarCoinCircuit coin (NeZero.pos _)
      (P.format κ |>.orderFits d)]
  rw [show pairingNatWord (P.scalarLength κ) (quadScalarFromCoin (P.order κ d) coin).val =
      P.encodeScalar κ d (quadScalarFromCoin (P.order κ d) coin) from rfl]
  exact ((P.operations κ side).smulCorrect d _ _).trans (by simp [bracketElement, mul_smul])

private theorem size_scaleEntryCircuit_le {n : ℕ} (P : def_pairing) (κ : ℕ)
    (side : PairingSide) (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin (P.elementLength side κ) → Fin n) (coin : Fin (2 ^ (2 * P.scalarLength κ))) :
    (scaleEntryCircuit P κ side desc entry coin).size ≤
      2 * P.gateBound κ + 2048 * (P.scalarLength κ + 1) ^ 2 := by
  have ho := (gateCount_le_circuitSize (P.orderCircuit κ)).trans (P.orderSize κ)
  have hs := (gateCount_le_circuitSize (scalarCoinCircuit _ coin)).trans
    (circuitSize_scalarCoinCircuit_le (P.scalarLength κ) coin)
  have hg := (gateCount_le_circuitSize (P.operations κ side).smul).trans
    (P.operations κ side).smulSize
  simp [scaleEntryCircuit]
  omega

private def addEntriesCircuit {n : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (left right : def_circuit n (P.elementLength side κ)) : def_circuit n (P.elementLength side κ) :=
  (P.operations κ side).add.comp ((indexedWiring desc).append (left.append right))

private theorem eval_addEntriesCircuit {n : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (left right : def_circuit n (P.elementLength side κ)) (d : P.Desc κ) (x : def_bits n)
    (a b : P.Scalar κ d) (hd : x ∘ desc = P.encodeDesc κ d)
    (ha : evalCircuit left x = P.encode side κ d (bracketElement P side κ d a))
    (hb : evalCircuit right x = P.encode side κ d (bracketElement P side κ d b)) :
    evalCircuit (addEntriesCircuit P κ side desc left right) x =
      P.encode side κ d (bracketElement P side κ d (a + b)) := by
  simp only [addEntriesCircuit, Circuit.eval_comp, Circuit.eval_append, eval_indexedWiring, hd, ha, hb]
  exact ((P.operations κ side).addCorrect d _ _).trans (by simp [bracketElement, add_smul])

private theorem size_addEntriesCircuit_le {n : ℕ} (P : def_pairing) (κ : ℕ)
    (side : PairingSide) (desc : Fin (P.descriptionLength κ) → Fin n)
    (left right : def_circuit n (P.elementLength side κ)) :
    (addEntriesCircuit P κ side desc left right).size ≤
      left.size + right.size + P.gateBound κ := by
  have hg := (gateCount_le_circuitSize (P.operations κ side).add).trans
    (P.operations κ side).addSize
  simpa [addEntriesCircuit] using Nat.add_le_add_left hg (left.size + right.size)

private def dotCircuit {n w : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin 3 → Fin (P.elementLength side κ) → Fin n)
    (coin : WidthCoins P κ w) (row : Fin w) : def_circuit n (P.elementLength side κ) :=
  let term := fun j => scaleEntryCircuit P κ side desc (entry j) (coin (row, j))
  addEntriesCircuit P κ side desc (addEntriesCircuit P κ side desc (term 0) (term 1)) (term 2)

private theorem eval_dotCircuit {n w : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin 3 → Fin (P.elementLength side κ) → Fin n)
    (coin : WidthCoins P κ w) (row : Fin w) (d : P.Desc κ) (x : def_bits n)
    (a : Fin 3 → P.Scalar κ d) (hd : x ∘ desc = P.encodeDesc κ d)
    (he : ∀ j, x ∘ entry j = P.encode side κ d (bracketElement P side κ d (a j))) :
    evalCircuit (dotCircuit P κ side desc entry coin row) x =
      P.encode side κ d (bracketElement P side κ d
        (∑ j, widthCoinMatrix P κ w d coin row j * a j)) := by
  let term := fun j => scaleEntryCircuit P κ side desc (entry j) (coin (row, j))
  have hs (j : Fin 3) := eval_scaleEntryCircuit P κ side desc (entry j) (coin (row, j))
    d x (a j) hd (he j)
  have hadd := eval_addEntriesCircuit P κ side desc (term 0) (term 1) d x _ _ hd (hs 0) (hs 1)
  have hsum := eval_addEntriesCircuit P κ side desc
    (addEntriesCircuit P κ side desc (term 0) (term 1)) (term 2) d x _ _ hd hadd (hs 2)
  simpa [dotCircuit, term, Fin.sum_univ_three, widthCoinMatrix] using hsum

private theorem size_dotCircuit_le {n w : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin 3 → Fin (P.elementLength side κ) → Fin n)
    (coin : WidthCoins P κ w) (row : Fin w) :
    (dotCircuit P κ side desc entry coin row).size ≤ widthGateBudget P κ := by
  let term := fun j => scaleEntryCircuit P κ side desc (entry j) (coin (row, j))
  have hs (j : Fin 3) := size_scaleEntryCircuit_le P κ side desc (entry j) (coin (row, j))
  have hadd := size_addEntriesCircuit_le P κ side desc (term 0) (term 1)
  have hsum := size_addEntriesCircuit_le P κ side desc
    (addEntriesCircuit P κ side desc (term 0) (term 1)) (term 2)
  change (addEntriesCircuit P κ side desc
    (addEntriesCircuit P κ side desc (term 0) (term 1)) (term 2)).size ≤ _
  unfold widthGateBudget
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  change (term 0).size ≤ _ at h0
  change (term 1).size ≤ _ at h1
  change (term 2).size ≤ _ at h2
  omega

private def widthMatrixCircuit {n w cols : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin 3 → Fin cols → Fin (P.elementLength side κ) → Fin n)
    (coin : WidthCoins P κ w) : def_circuit n (groupMatrixLength P κ side w cols) :=
  Circuit.appendFamily fun idx : Fin (w * cols) =>
    let pos := finProdFinEquiv.symm idx
    dotCircuit P κ side desc (fun j => entry j pos.2) coin pos.1

private theorem eval_widthMatrixCircuit {n w cols : ℕ} (P : def_pairing) (κ : ℕ) (side : PairingSide)
    (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin 3 → Fin cols → Fin (P.elementLength side κ) → Fin n)
    (coin : WidthCoins P κ w) (d : P.Desc κ) (x : def_bits n)
    (A : Matrix (Fin 3) (Fin cols) (P.Scalar κ d)) (hd : x ∘ desc = P.encodeDesc κ d)
    (he : ∀ i j, x ∘ entry i j = P.encode side κ d (bracketElement P side κ d (A i j))) :
    evalCircuit (widthMatrixCircuit P κ side desc entry coin) x =
      encodeGroupMatrix P κ side d (def_bracket P side κ d (widthCoinMatrix P κ w d coin * A)) := by
  funext bit
  obtain ⟨⟨idx, j⟩, rfl⟩ := finProdFinEquiv.surjective bit
  obtain ⟨⟨row, col⟩, rfl⟩ := finProdFinEquiv.surjective idx
  let cs := fun idx : Fin (w * cols) =>
    let pos := finProdFinEquiv.symm idx
    dotCircuit P κ side desc (fun j => entry j pos.2) coin pos.1
  have h := congrFun (Circuit.block_eval_appendFamily Boolean.interpretation cs x
    (finProdFinEquiv (row, col))) j
  simp only [Cslib.BitString.block_apply, cs, Equiv.symm_apply_apply] at h
  change evalCircuit (Circuit.appendFamily cs) x (finProdFinEquiv (finProdFinEquiv (row, col), j)) = _
  rw [show evalCircuit (Circuit.appendFamily cs) x (finProdFinEquiv (finProdFinEquiv (row, col), j)) =
      evalCircuit (dotCircuit P κ side desc (fun i => entry i col) coin row) x j from h,
    eval_dotCircuit P κ side _ _ _ _ _ _ (fun i => A i col) hd (fun i => he i col)]
  simp only [encodeGroupMatrix, Equiv.symm_apply_apply, def_bracket, Matrix.mul_apply]

private theorem size_widthMatrixCircuit_le {n w cols : ℕ} (P : def_pairing) (κ : ℕ)
    (side : PairingSide) (desc : Fin (P.descriptionLength κ) → Fin n)
    (entry : Fin 3 → Fin cols → Fin (P.elementLength side κ) → Fin n)
    (coin : WidthCoins P κ w) :
    (widthMatrixCircuit P κ side desc entry coin).size ≤ w * cols * widthGateBudget P κ := by
  rw [widthMatrixCircuit, Circuit.size_appendFamily]
  calc
    _ ≤ ∑ _ : Fin (w * cols), widthGateBudget P κ := Finset.sum_le_sum fun i _ =>
      size_dotCircuit_le P κ side desc _ coin _
    _ = _ := by simp

private def mddhDescIndex (P : def_pairing) (κ width : ℕ) (s : SourceSide) :
    Fin (P.descriptionLength κ) → Fin (mddhLength P κ s 2 width 1) :=
  Fin.castAdd _

private def mddhBaseIndex (P : def_pairing) (κ width : ℕ) (s : SourceSide)
    (i : Fin width) (j : Fin 2) (b : Fin (P.elementLength s.groupSide κ)) :
    Fin (mddhLength P κ s 2 width 1) :=
  Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (finProdFinEquiv (i, j), b)))

private def mddhResponseIndex (P : def_pairing) (κ width : ℕ) (s : SourceSide)
    (i : Fin width) (j : Fin 1) (b : Fin (P.elementLength s.groupSide κ)) :
    Fin (mddhLength P κ s 2 width 1) :=
  Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (finProdFinEquiv (i, j), b)))

def mddhWidthCircuit (P : def_pairing) (κ w : ℕ) (s : SourceSide) (coin : WidthCoins P κ w) :
    def_circuit (mddhLength P κ s 2 3 1) (mddhLength P κ s 2 w 1) :=
  let desc := mddhDescIndex P κ 3 s
  (indexedWiring desc).append
    ((widthMatrixCircuit P κ s.groupSide desc (mddhBaseIndex P κ 3 s) coin).append
      (widthMatrixCircuit P κ s.groupSide desc (mddhResponseIndex P κ 3 s) coin))

theorem eval_mddhWidthCircuit (P : def_pairing) (κ w : ℕ) (s : SourceSide)
    (coin : WidthCoins P κ w) (X : MDDHChallenge P κ 2 3 1) :
    evalCircuit (mddhWidthCircuit P κ w s coin) (encodeMDDHChallenge P κ s 2 3 1 X) =
      encodeMDDHChallenge P κ s 2 w 1 (widthTransport X (widthCoinMatrix P κ w X.desc coin)) := by
  let x := encodeMDDHChallenge P κ s 2 3 1 X
  have hd : x ∘ mddhDescIndex P κ 3 s = P.encodeDesc κ X.desc := by
    funext b
    simp [x, mddhLength, mddhDescIndex, encodeMDDHChallenge]
  have hB (i : Fin 3) (j : Fin 2) :
      x ∘ mddhBaseIndex P κ 3 s i j = P.encode s.groupSide κ X.desc
        (bracketElement P s.groupSide κ X.desc (X.matrix i j)) := by
    funext b
    change x (mddhBaseIndex P κ 3 s i j b) = _
    simp [x, mddhBaseIndex, encodeMDDHChallenge, encodeGroupMatrix, def_bracket]
  have hR (i : Fin 3) (j : Fin 1) :
      x ∘ mddhResponseIndex P κ 3 s i j = P.encode s.groupSide κ X.desc
        (bracketElement P s.groupSide κ X.desc (X.response i j)) := by
    funext b
    change x (mddhResponseIndex P κ 3 s i j b) = _
    simp [x, mddhResponseIndex, encodeMDDHChallenge, encodeGroupMatrix, def_bracket]
  let desc := mddhDescIndex P κ 3 s
  let cb := widthMatrixCircuit P κ s.groupSide desc (mddhBaseIndex P κ 3 s) coin
  let cr := widthMatrixCircuit P κ s.groupSide desc (mddhResponseIndex P κ 3 s) coin
  have hAppend : evalCircuit (mddhWidthCircuit P κ w s coin) x =
      bitsAppend (x ∘ desc) (bitsAppend (evalCircuit cb x) (evalCircuit cr x)) := by
    change evalCircuit ((indexedWiring desc).append (cb.append cr)) x = _
    exact (Circuit.eval_append (indexedWiring desc) (cb.append cr) (I := Boolean.interpretation) x).trans
      (congrArg (bitsAppend (x ∘ desc)) (Circuit.eval_append cb cr (I := Boolean.interpretation) x))
  change evalCircuit (mddhWidthCircuit P κ w s coin) x = _
  rw [hAppend, hd]
  rw [show evalCircuit cb x = _ from eval_widthMatrixCircuit P κ s.groupSide desc
      (mddhBaseIndex P κ 3 s) coin X.desc x X.matrix hd hB,
    show evalCircuit cr x = _ from eval_widthMatrixCircuit P κ s.groupSide desc
      (mddhResponseIndex P κ 3 s) coin X.desc x X.response hd hR]
  rfl

private theorem size_mddhWidthCircuit_le (P : def_pairing) (κ w : ℕ) (s : SourceSide)
    (coin : WidthCoins P κ w) :
    (mddhWidthCircuit P κ w s coin).size ≤ 3 * w * widthGateBudget P κ := by
  have hB := size_widthMatrixCircuit_le P κ s.groupSide (mddhDescIndex P κ 3 s)
    (mddhBaseIndex P κ 3 s) coin
  have hR := size_widthMatrixCircuit_le P κ s.groupSide (mddhDescIndex P κ 3 s)
    (mddhResponseIndex P κ 3 s) coin
  let desc := mddhDescIndex P κ 3 s
  let cb := widthMatrixCircuit P κ s.groupSide desc (mddhBaseIndex P κ 3 s) coin
  let cr := widthMatrixCircuit P κ s.groupSide desc (mddhResponseIndex P κ 3 s) coin
  change ((indexedWiring desc).append (cb.append cr)).size ≤ _
  simp only [Circuit.size_append, size_indexedWiring, zero_add]
  calc
    _ ≤ w * 2 * widthGateBudget P κ + w * 1 * widthGateBudget P κ := Nat.add_le_add hB hR
    _ = _ := by ring

/-- Use the same numerical multiplier in both sources, retaining one copy of the description. -/
def bilateralColumnWidthCircuit (P : def_pairing) (κ w : ℕ) (coin : WidthCoins P κ w) :
    def_circuit (bilateralLength P κ 2 3 1) (bilateralLength P κ 2 w 1) :=
  let one := (mddhWidthCircuit P κ w .one coin).mapInputs (columnSourceIndex P κ 3 .one)
  let two := (mddhWidthCircuit P κ w .two coin).mapInputs (columnSourceIndex P κ 3 .two)
  (one.append two).comapOutputs (joinColumnIndex P κ w)

theorem eval_bilateralColumnWidthCircuit (P : def_pairing) (κ w : ℕ)
    (coin : WidthCoins P κ w) (X : MDDHChallenge P κ 2 3 1) :
    evalCircuit (bilateralColumnWidthCircuit P κ w coin) (encodeBilateralChallenge P κ 2 3 1 X) =
      encodeBilateralChallenge P κ 2 w 1 (widthTransport X (widthCoinMatrix P κ w X.desc coin)) := by
  let f1 := columnSourceIndex P κ 3 .one
  let f2 := columnSourceIndex P κ 3 .two
  let one := (mddhWidthCircuit P κ w .one coin).mapInputs f1
  let two := (mddhWidthCircuit P κ w .two coin).mapInputs f2
  let x := encodeBilateralChallenge P κ 2 3 1 X
  let Y := widthTransport X (widthCoinMatrix P κ w X.desc coin)
  change evalCircuit (one.append two) x ∘ joinColumnIndex P κ w = _
  have h1 : evalCircuit one x = encodeMDDHChallenge P κ .one 2 w 1 Y :=
    (Circuit.eval_mapInputs _ f1 Boolean.interpretation x).trans
      ((congrArg (evalCircuit _) (columnSourceIndex_eval P κ 3 .one X)).trans
        (eval_mddhWidthCircuit P κ w .one coin X))
  have h2 : evalCircuit two x = encodeMDDHChallenge P κ .two 2 w 1 Y :=
    (Circuit.eval_mapInputs _ f2 Boolean.interpretation x).trans
      ((congrArg (evalCircuit _) (columnSourceIndex_eval P κ 3 .two X)).trans
        (eval_mddhWidthCircuit P κ w .two coin X))
  calc
    _ = bitsAppend (evalCircuit one x) (evalCircuit two x) ∘ joinColumnIndex P κ w :=
      congrArg (· ∘ joinColumnIndex P κ w) (Circuit.eval_append one two (I := Boolean.interpretation) x)
    _ = _ := by rw [h1, h2, joinColumnIndex_eval]

private theorem bilateralLength_rankTwo_mono (P : def_pairing) (κ : ℕ) {u v : ℕ} (h : u ≤ v) :
    bilateralLength P κ 2 u 1 ≤ bilateralLength P κ 2 v 1 := by
  unfold bilateralLength
  dsimp only [groupMatrixLength]
  gcongr

private theorem mddhLength_rankTwo_le (P : def_pairing) (κ w : ℕ) (s : SourceSide) :
    mddhLength P κ s 2 w 1 ≤ bilateralLength P κ 2 w 1 := by
  cases s <;> simp only [mddhLength, bilateralLength, SourceSide.groupSide] <;> omega

private theorem bilateralLength_rankTwo_le_gateBound (P : def_pairing) (κ w : ℕ) :
    bilateralLength P κ 2 w 1 ≤ (6 * w + 1) * P.gateBound κ := by
  let g := P.gateBound κ
  have h1 : P.descriptionLength κ + P.elementLength .one κ ≤ g :=
    (ports_le_circuitSize (P.operations κ .one).zero).trans
    (P.operations κ .one).zeroSize
  have h2 : P.descriptionLength κ + P.elementLength .two κ ≤ g :=
    (ports_le_circuitSize (P.operations κ .two).zero).trans
    (P.operations κ .two).zeroSize
  have hD : P.descriptionLength κ ≤ g := by omega
  have hE1 : P.elementLength .one κ ≤ g := by omega
  have hE2 : P.elementLength .two κ ≤ g := by omega
  unfold bilateralLength
  dsimp only [groupMatrixLength]
  calc
    _ ≤ g + ((w * 2 * g + w * 2 * g) + (w * 1 * g + w * 1 * g)) := by
      gcongr
    _ = _ := by ring

private theorem circuitSize_widthCircuit_le {n o : ℕ} (P : def_pairing) (κ w : ℕ)
    (C : def_circuit n o) (hn : n ≤ bilateralLength P κ 2 (max w 3) 1)
    (ho : o ≤ bilateralLength P κ 2 w 1) (hg : C.size ≤ 6 * w * widthGateBudget P κ) :
    circuitSize C ≤ c_bilateral_width P κ w := by
  have ho' := ho.trans (bilateralLength_rankTwo_le_gateBound P κ w)
  refine (circuitSize_le_of_gateCount C hg).trans ?_
  calc
    _ ≤ bilateralLength P κ 2 (max w 3) 1 + 2 * ((6 * w + 1) * P.gateBound κ) +
        3 * (6 * w * widthGateBudget P κ) := by gcongr
    _ ≤ _ := by
      unfold c_bilateral_width mddhReductionOverhead widthGateBudget
      let g := P.gateBound κ
      let a := (P.scalarLength κ + 1) ^ 2
      rw [Nat.add_assoc]
      apply Nat.add_le_add_left
      change 2 * ((6 * w + 1) * g) + 3 * (6 * w * (8 * g + 6144 * a)) ≤
        128 * (w + 1) * 25 * (g + 1024 * a + 1)
      nlinarith only [Nat.zero_le w, Nat.zero_le g, Nat.zero_le a, Nat.zero_le (w * g),
        Nat.zero_le (w * a)]

theorem circuitSize_mddhWidthCircuit_le (P : def_pairing) (κ w : ℕ) (s : SourceSide)
    (coin : WidthCoins P κ w) :
    circuitSize (mddhWidthCircuit P κ w s coin) ≤ c_bilateral_width P κ w := by
  apply circuitSize_widthCircuit_le P κ w
  · exact (mddhLength_rankTwo_le P κ 3 s).trans (bilateralLength_rankTwo_mono P κ (le_max_right _ _))
  · exact mddhLength_rankTwo_le P κ w s
  · exact (size_mddhWidthCircuit_le P κ w s coin).trans
      (Nat.mul_le_mul_right _ (by omega))

theorem circuitSize_bilateralColumnWidthCircuit_le (P : def_pairing) (κ w : ℕ)
    (coin : WidthCoins P κ w) :
    circuitSize (bilateralColumnWidthCircuit P κ w coin) ≤ c_bilateral_width P κ w := by
  apply circuitSize_widthCircuit_le P κ w
  · exact bilateralLength_rankTwo_mono P κ (le_max_right _ _)
  · exact le_rfl
  · let one := mddhWidthCircuit P κ w .one coin
    let two := mddhWidthCircuit P κ w .two coin
    change one.size + two.size ≤ _
    calc
      _ ≤ 3 * w * widthGateBudget P κ + 3 * w * widthGateBudget P κ :=
        Nat.add_le_add (size_mddhWidthCircuit_le P κ w .one coin)
          (size_mddhWidthCircuit_le P κ w .two coin)
      _ = _ := by ring

end Obfuscation

end
