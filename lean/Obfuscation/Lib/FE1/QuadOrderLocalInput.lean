module

public import Obfuscation.Lib.FE1.QuadOrderLocalCircuits
public import Obfuscation.Defs.FE1.OrderComparison
import Obfuscation.Lib.FE1.SelectiveScalarWord

/-!
Outside Lean: Mathlib's `Fin.append_left`, `Fin.append_right`,
`finProdFinEquiv`, equivalence cancellation, and finite cardinality identities;
cslib's circuit evaluation under composition (`Circuit.eval_comp`).
Checks that a bounded mod-p tape and numeric auxiliary data can be generated
once and wired into each local quadratic comparison circuit.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits

variable {P : def_pairing} {κ u v Q a w c : ℕ} {Ω ι : Type} [Fintype ι]

/-- The original column-major width challenge, before any local computation. -/
def encodeOrderWidthChallenge (side : Option SourceSide) (X : MDDHChallenge P κ 2 w 1) :
    def_bits (widthChallengeLength P κ w side) :=
  match side with
  | none => encodeBilateralChallenge P κ 2 w 1 X
  | some s => encodeMDDHChallenge P κ s 2 w 1 X

abbrev orderLocalInputWidth (P : def_pairing) (κ u v Q a w : ℕ) (side : Option SourceSide)
    (ι : Type) [Fintype ι] : ℕ :=
  widthChallengeLength P κ w side + (quadAuxLength P κ u v Q a + Fintype.card ι * P.scalarLength κ)

abbrev orderLocalResultWidth (P : def_pairing) (κ u v Q a : ℕ) :=
  P.descriptionLength κ + (a + (1 + quadViewLength P κ u v Q))

def encodeOrderLocalResult (desc : P.Desc κ) (aux : def_bits a)
    (view : Option (def_bits (quadViewLength P κ u v Q))) :
    def_bits (orderLocalResultWidth P κ u v Q a) :=
  bitsAppend (P.encodeDesc κ desc) (bitsAppend aux (encodeQuadSimulatorResult view))

def quadBoundedTape {b : ℕ} (X : MDDHChallenge P κ 2 w 1) (tape : ι → def_bits b) :
    ι → P.Scalar κ X.desc :=
  fun i => modPDraw (tape i)

def encodeOrderLocalInput {b : ℕ} (aux : QuadAux P κ u v Q a c Ω) (ω : Ω)
    (side : Option SourceSide) (tape : ι → def_bits b) (X : QuadSupportedChallenge P κ w) :
    def_bits (orderLocalInputWidth P κ u v Q a w side ι) :=
  bitsAppend (encodeOrderWidthChallenge side X.val) (bitsAppend (quadEncodeAuxData (aux.output X.val.desc ω))
    (quadEncodeVector (P.encodeScalar κ X.val.desc) ((quadBoundedTape X.val tape) ∘ (Fintype.equivFin ι).symm)))

abbrev orderChallengeDescWire (P : def_pairing) (κ w : ℕ) (side : Option SourceSide) :
    Fin (P.descriptionLength κ) → Fin (widthChallengeLength P κ w side) :=
  match side with
  | none => Fin.castAdd _
  | some _ => Fin.castAdd _

private theorem readChallengeDesc (side : Option SourceSide) (X : MDDHChallenge P κ 2 w 1) :
    (fun i => encodeOrderWidthChallenge side X (orderChallengeDescWire P κ w side i)) = P.encodeDesc κ X.desc := by
  cases side with
  | none =>
    funext i
    exact Fin.append_left (P.encodeDesc κ X.desc) _ i
  | some s => exact quadMddh_description P κ w s X

namespace OrderLocal

variable {b : ℕ} (aux : QuadAux P κ u v Q a c Ω) (ω : Ω)
    (side : Option SourceSide) (tape : ι → def_bits b)

def processor : QuadProcessor P κ (encodeOrderLocalInput (w := w) aux ω side tape) where
  desc X := X.val.desc
  readDesc := (QuadComputes.project (fun i => Fin.castAdd _ (orderChallengeDescWire P κ w side i))).eq_output fun X => by
    simp only [encodeOrderLocalInput, Fin.append_left, readChallengeDesc]

theorem challenge :
    QuadComputes (encodeOrderLocalInput (w := w) aux ω side tape) (fun X => encodeOrderWidthChallenge side X.val) 0 :=
  (QuadComputes.project (Fin.castAdd _)).eq_output fun X =>
    funext (Fin.append_left (encodeOrderWidthChallenge side X.val) _)

theorem numericAux :
    QuadComputes (encodeOrderLocalInput (w := w) aux ω side tape) (fun X => quadEncodeAuxData (aux.output X.val.desc ω)) 0 :=
  (QuadComputes.project (fun i => Fin.natAdd _ (Fin.castAdd _ i))).eq_output fun X => by
    funext i
    simp only [encodeOrderLocalInput, Fin.append_left, Fin.append_right]

def privateWires : QuadPrivateWires (processor (w := w) aux ω side tape) u v Q a where
  out X := aux.output X.val.desc ω
  z₁ i := by
    refine ((numericAux (w := w) aux ω side tape).select (fun j => Fin.natAdd a
      (Fin.castAdd _ (finProdFinEquiv (i, j))))).eq_output ?_
    intro X
    funext j
    simp only [quadEncodeAuxData, quadEncodeVector, processor, Fin.append_right, Fin.append_left,
      Equiv.symm_apply_apply]
  z₂ i := by
    refine ((numericAux (w := w) aux ω side tape).select (fun j => Fin.natAdd a
      (Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (i, j)))))).eq_output ?_
    intro X
    funext j
    simp only [quadEncodeAuxData, quadEncodeVector, processor, Fin.append_right, Fin.append_left,
      Equiv.symm_apply_apply]
  form k i := by
    refine ((numericAux (w := w) aux ω side tape).select (fun j => Fin.natAdd a (Fin.natAdd _ (Fin.natAdd _
      (finProdFinEquiv (finProdFinEquiv (k, finProdFinEquiv i), j)))))).eq_output ?_
    intro X
    funext j
    simp only [quadEncodeAuxData, quadEncodeForms, quadEncodeVector, processor,
      Fin.append_right, Equiv.symm_apply_apply]

theorem localDraw (i : ι) :
    (processor (w := w) aux ω side tape).ScalarComputes (fun X => quadBoundedTape X.val tape i) 0 := by
  refine (QuadComputes.project (fun j => Fin.natAdd _ (Fin.natAdd _
    (finProdFinEquiv (Fintype.equivFin ι i, j))))).eq_output ?_
  intro X
  funext j
  simp only [encodeOrderLocalInput, quadEncodeVector, processor, Fin.append_right,
    Equiv.symm_apply_apply, Function.comp_apply]

theorem withPrefix {out : QuadSupportedChallenge P κ w → Option (def_bits (quadViewLength P κ u v Q))}
    {cost : ℕ} (h : QuadComputes (encodeOrderLocalInput (w := w) aux ω side tape)
      (fun x => encodeQuadSimulatorResult (out x)) cost) :
    QuadComputes (encodeOrderLocalInput (w := w) aux ω side tape)
      (fun x => encodeOrderLocalResult x.val.desc (aux.output x.val.desc ω).data (out x)) cost := by
  have hData : QuadComputes (encodeOrderLocalInput (w := w) aux ω side tape) (fun x => (aux.output x.val.desc ω).data) 0 :=
    ((numericAux (w := w) aux ω side tape).select (Fin.castAdd _)).eq_output fun X => by
      funext i
      simp only [quadEncodeAuxData, Fin.append_left]
  have hs := (processor (w := w) aux ω side tape).readDesc.append (hData.append h)
  simpa only [Nat.zero_add, encodeOrderLocalResult, processor] using hs

private def matrixBit {r s e : ℕ} (i : Fin r) (j : Fin s) (k : Fin e) : Fin (r * s * e) :=
  finProdFinEquiv (finProdFinEquiv (i, j), k)

theorem singleMatrix (s : SourceSide) (i : Fin 2) (j : Fin w) :
    (processor (w := w) aux ω (some s) tape).GroupComputes s.groupSide
      (fun X => bracketElement P s.groupSide κ X.val.desc (X.val.matrix j i)) 0 := by
  refine ((challenge (w := w) aux ω (some s) tape).select (fun k =>
    Fin.natAdd _ (Fin.castAdd _ (matrixBit j i k)))).eq_output ?_
  intro X
  funext k
  simp only [encodeOrderWidthChallenge, encodeMDDHChallenge, encodeGroupMatrix, def_bracket, matrixBit, processor,
    Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]

theorem singleResponse (s : SourceSide) (j : Fin w) :
    (processor (w := w) aux ω (some s) tape).GroupComputes s.groupSide
      (fun X => bracketElement P s.groupSide κ X.val.desc (X.val.response j 0)) 0 := by
  refine ((challenge (w := w) aux ω (some s) tape).select (fun k => Fin.natAdd _
    (Fin.natAdd _ (matrixBit j (0 : Fin 1) k)))).eq_output ?_
  intro X
  funext k
  simp only [encodeOrderWidthChallenge, encodeMDDHChallenge, encodeGroupMatrix, def_bracket, matrixBit, processor,
    Fin.append_right, Equiv.symm_apply_apply]

theorem bothMatrix (s : SourceSide) (i : Fin 2) (j : Fin w) :
    (processor (w := w) aux ω none tape).GroupComputes s.groupSide
      (fun X => bracketElement P s.groupSide κ X.val.desc (X.val.matrix j i)) 0 := by
  cases s
  · refine ((challenge (w := w) aux ω none tape).select (fun k => Fin.natAdd _
      (Fin.castAdd _ (Fin.castAdd _ (matrixBit j i k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeOrderWidthChallenge, encodeBilateralChallenge, encodeGroupMatrix, def_bracket, matrixBit, processor,
      Fin.append_left, Fin.append_right, Equiv.symm_apply_apply, SourceSide.groupSide]
  · refine ((challenge (w := w) aux ω none tape).select (fun k => Fin.natAdd _
      (Fin.castAdd _ (Fin.natAdd _ (matrixBit j i k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeOrderWidthChallenge, encodeBilateralChallenge, encodeGroupMatrix, def_bracket, matrixBit, processor,
      Fin.append_left, Fin.append_right, Equiv.symm_apply_apply, SourceSide.groupSide]

theorem bothResponse (s : SourceSide) (j : Fin w) :
    (processor (w := w) aux ω none tape).GroupComputes s.groupSide
      (fun X => bracketElement P s.groupSide κ X.val.desc (X.val.response j 0)) 0 := by
  cases s
  · refine ((challenge (w := w) aux ω none tape).select (fun k => Fin.natAdd _
      (Fin.natAdd _ (Fin.castAdd _ (matrixBit j (0 : Fin 1) k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeOrderWidthChallenge, encodeBilateralChallenge, encodeGroupMatrix, def_bracket, matrixBit, processor,
      Fin.append_left, Fin.append_right, Equiv.symm_apply_apply, SourceSide.groupSide]
  · refine ((challenge (w := w) aux ω none tape).select (fun k => Fin.natAdd _
      (Fin.natAdd _ (Fin.natAdd _ (matrixBit j (0 : Fin 1) k))))).eq_output ?_
    intro X
    funext k
    simp only [encodeOrderWidthChallenge, encodeBilateralChallenge, encodeGroupMatrix, def_bracket, matrixBit, processor,
      Fin.append_right, Equiv.symm_apply_apply, SourceSide.groupSide]

end OrderLocal

def quadOrderTapeGateCost (P : def_pairing) (κ width : ℕ) : ℕ :=
  width + P.gateBound κ + (P.scalarLength κ + width * (22 * (P.scalarLength κ + 1) + 3))

private theorem orderLocalPreprocessor_computes {b : ℕ} (aux : QuadAux P κ u v Q a c Ω) (ω : Ω)
    (side : Option SourceSide) (tape : ι → def_bits b) :
    QuadComputes (fun X : QuadSupportedChallenge P κ w => encodeOrderWidthChallenge side X.val)
      (encodeOrderLocalInput (w := w) aux ω side tape) (c + Fintype.card ι * quadOrderTapeGateCost P κ b) := by
  let src (X : QuadSupportedChallenge P κ w) := encodeOrderWidthChallenge side X.val
  let K : QuadProcessor P κ src :=
    { desc := fun X => X.val.desc
      readDesc := (QuadComputes.project (orderChallengeDescWire P κ w side)).eq_output (fun X => readChallengeDesc side X.val) }
  have hBase : QuadComputes src src 0 := QuadComputes.project id
  have hAux : QuadComputes src (fun X => quadEncodeAuxData (aux.output X.val.desc ω)) c := by
    have hSize : (aux.circuit ω).size ≤ c :=
      (Nat.le_add_right _ _).trans ((circuitGateCost_le_circuitSize _).trans (aux.size_le ω))
    simpa only [Nat.zero_add] using K.readDesc.via_bounded (aux.circuit ω) hSize (fun X => aux.correct _ X.property ω)
  have hDraw : ∀ i, K.ScalarComputes (fun X => quadBoundedTape X.val tape i) (quadOrderTapeGateCost P κ b) :=
    fun i => K.scalarWord (QuadComputes.const (tape i))
  let e := Fintype.equivFin ι
  have hTape := QuadComputes.family_uniform
    (fun i (X : QuadSupportedChallenge P κ w) => P.encodeScalar κ X.val.desc (quadBoundedTape X.val tape i))
    (fun j : Fin (Fintype.card ι * P.scalarLength κ) =>
      (e.symm (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2)) hDraw
  have h := (hBase.append (hAux.append hTape)).eq_output
    (f' := encodeOrderLocalInput aux ω side tape) (fun _ => rfl)
  simpa only [Nat.zero_add] using h

/-- Port and gate costs of the preprocessor and local quadratic circuit. -/
def quadOrderLocalCircuitSize (P : def_pairing) (κ u v Q a w c b count : ℕ)
    (side : Option SourceSide) : ℕ :=
  let d := widthChallengeLength P κ w side
  let m := d + (quadAuxLength P κ u v Q a + count * P.scalarLength κ)
  let o := orderLocalResultWidth P κ u v Q a
  d + 2 * m + 3 * (c + count * quadOrderTapeGateCost P κ b + 1) +
    (m + 2 * o + 3 * (quadOrderLocalGates P κ u v Q + 1))

theorem quadOrderLocal_circuit_exists {b : ℕ} (aux : QuadAux P κ u v Q a c Ω) (ω : Ω)
    (side : Option SourceSide) (tape : ι → def_bits b)
    {output : QuadSupportedChallenge P κ w → def_bits (orderLocalResultWidth P κ u v Q a)}
    (post : QuadComputes (encodeOrderLocalInput (w := w) aux ω side tape) output (quadOrderLocalGates P κ u v Q)) :
    ∃ R : def_circuit (widthChallengeLength P κ w side) (orderLocalResultWidth P κ u v Q a),
      circuitSize R ≤ quadOrderLocalCircuitSize P κ u v Q a w c b (Fintype.card ι) side ∧
      ∀ X : QuadSupportedChallenge P κ w, evalCircuit R (encodeOrderWidthChallenge side X.val) = output X := by
  obtain ⟨A, hA, heA⟩ := (orderLocalPreprocessor_computes aux ω side tape).exists_circuit
  obtain ⟨B, hB, heB⟩ := post.exists_circuit
  refine ⟨B.comp A, ?_, fun X => ?_⟩
  · exact (circuitSize_comp_le B A).trans
      ((Nat.add_le_add (circuitSize_le_of_gateCount B hB) (circuitSize_le_of_gateCount A hA)).trans_eq (Nat.add_comm _ _))
  · simp only [Circuit.eval_comp, heA, heB]

end Obfuscation.FE1

end
