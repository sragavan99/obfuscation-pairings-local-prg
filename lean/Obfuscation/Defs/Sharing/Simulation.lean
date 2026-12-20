module

public import Obfuscation.Defs.Sharing
public import CslibFrontier.Probability.Product

/-!
Provenance: new-here — `lem:one-share-sim`.

The real law fixes the public formulas, circuit, selected share and outside
arrays. It independently draws the selected array and the global sharing coins.
The simulation receives the source-two powers `[d′]₂` and `[B]₂` with their
real joint law. It draws the other global input shares uniformly. A replacement
`y` equals the retained mask words' sum plus a fresh uniform `L_ω`-bit integer.
From its bits draw the independent triangular systems and fill each selected
tree with uniform vertex values at the required parity. The simulator uses
one independent bit per tree edge and adds their incidences to an anchor
assignment of that parity. Carry `[B]₂` through,
and generate the source-two aggregate by `[y]₂/[d′]₂`. The view after the
quadratic switch uses `[ω]₂`. The evaluator receives `[ω]_T`.
-/

@[expose] public section

namespace Obfuscation.Sharing

open ExpGarbling LocalVariables OpenPower Routing
open scoped BigOperators

abbrev ShareArray (M P₀ : ℕ) := Fin P₀ → Fin M → Fin M → Bool

abbrev OpeningIndex (q ellP : ℕ) := SharingCell (Routing.M q) × Scalar q ellP

def openingIndex (q ellP : ℕ) : OpeningIndex q ellP ≃ Fin ((Routing.M q * Routing.M q) * AM q ellP) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- The source-two inputs available at this simulation step. -/
structure Disclosure (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (q ellP : ℕ) where
  scalarPower : OpeningIndex q ellP → F.Carrier .two κ d
  matrixPower : Matrix (Fin 2) (Fin (wB ellP)) (F.Carrier .two κ d)

/-- The retained disclosure and the reconstructed emissions and aggregate powers. -/
structure SimulationView (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (q ellP W h S₀ : ℕ) where
  disclosure : Disclosure F κ d q ellP
  emitted : SharingView (Routing.M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h
    (JLoc q ellP W)
  maskPowers : OpeningIndex q ellP → F.Carrier .two κ d

/-- A fixed anchor among the selected share's term leaves. -/
def treeAnchor (n j : ℕ) {h : ℕ} (u : Fin (h + 1)) : ScalarVertex n h j :=
  .inl (((0, 0), 0), (u, u, u))

/-- Keep the outside values and place the required remaining parity at the anchor. -/
def treeCenter {n h j : ℕ} (u : Fin (h + 1)) (scalar : ZMod 2)
    (outside : ScalarVertex n h j → ZMod 2) (v : ScalarVertex n h j) : ZMod 2 :=
  let off := fun w => if inTree u w then 0 else outside w
  off v + if v = treeAnchor n j u then scalar - ∑ w, off w else 0

/-- The tree's fresh edge bits add a uniform vector of even parity at its vertices. -/
def sharingFillTree {n h j : ℕ} (u : Fin (h + 1)) (scalar : ZMod 2)
    (outside : ScalarVertex n h j → ZMod 2) (pads : TreeEdge (connectorLeafCount n h j) → ZMod 2)
    (v : ScalarVertex n h j) : ZMod 2 :=
  treeCenter u scalar outside v + connectorIncidence u pads v

/-- The same order as the formula edge types and the output array's column and row axes. -/
abbrev TreeCoinGrid (M a n h j : ℕ) :=
  Fin a → SharingPosition n → TreeEdge (connectorLeafCount n h j) → Fin M → Fin M → Bool

instance (M a n h j : ℕ) : Fintype (TreeCoinGrid M a n h j) :=
  Fintype.ofEquiv (Fin a × SharingPosition n × TreeEdge (connectorLeafCount n h j) × Fin M × Fin M → Bool)
    ⟨fun tape f p e col row => tape (f, p, e, col, row),
      fun tape i => tape i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2,
      fun _ => rfl, fun _ => rfl⟩

/-- The omitted array is set to zero when evaluating vertices off its tree. -/
def omittedArray {M P₀ h : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray M P₀) : OutputMatrix (h + 1) P₀ M :=
  Fin.insertNth u (fun _ _ _ => false) outside

noncomputable def outsideInputsLaw {XLen h : ℕ} (u : Fin (h + 1))
    (X : def_bits XLen) : PMF (SharingInputShares XLen h) :=
  (Cslib.Probability.PMF.uniformOfFintype (SharingInputShares XLen h)).map fun coins i =>
    sharingInputSplit X coins (u.succAbove i)

section

variable {q ellP W h S₀ XLen n o : ℕ}

/-- The same finite wire-coin grid serves every read of a wire type at any offset. -/
def wireCoinGrid (matrix : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q)) :
    ShareArray (Routing.M q) (wireCoinCount q ellP) :=
  fun typ column row =>
    localValue (slotPrefixFits q ellP W h S₀) matrix (gridSite row column) (.inl (none, typ))

noncomputable def wireCoinsLaw (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
    PMF (ShareArray (Routing.M q) (wireCoinCount q ellP)) :=
  (Cslib.Probability.PMF.uniformOfFintype
    (ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))).map fun own =>
      wireCoinGrid (Fin.insertNth u own outside)

def sharingOffTree (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outsideInputs : SharingInputShares XLen h)
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
    SharingView (Routing.M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W) :=
  sharingEmit data (Fin.insertNth u (fun _ => 0) outsideInputs) (omittedArray u outside)

def maskWords (matrix : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (index : OpeningIndex q ellP) : Fin (h + 1) → def_bits (maskWidth ellP W) :=
  readMaskWord (slotPrefixFits q ellP W h S₀) matrix (gridSite index.1.1 index.1.2) index.2

def scalarExponents (layout : Layout q n o) (x : def_bits n) (rawB : def_bits (NB ellP))
    (matrix : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q)) :
    OpeningIndex q ellP → ℕ :=
  fun index => transcriptExponent layout matrix ((Nat.le_add_right _ _).trans (slotPrefixFits q ellP W h S₀))
    x rawB (gridSite index.1.1 index.1.2) index.2

def disclosureOf (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (rawB : def_bits (NB ellP))
    (exponents : OpeningIndex q ellP → ℕ) : Disclosure F κ d q ellP :=
  ⟨fun index => maskPower F .two κ d (exponents index), sentB F κ d rawB⟩

def openingTranscript (opened : OpeningIndex q ellP → ℕ) :
    SharingTranscript (Routing.M q) (encodedBitCount q ellP W (h + 1)) :=
  fun cell f =>
    let (scalar, bit) := finProdFinEquiv.symm f
    bitValue (pairingNatWord (openedWidth ellP W (h + 1)) (opened (cell, scalar)) bit)

/-- The public formulas encode the actual bits of `y` on every output-matrix tape. -/
def RealizesOpening (data : SharingPublic q ellP W h S₀ (n + NB ellP))
    (layout : Layout q n o) (x : def_bits n) (rawB : def_bits (NB ellP)) : Prop :=
  ∀ matrix : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q),
    sharingTranscript data (globalMessage x rawB) matrix =
      openingTranscript (fun i => maskedValue (ellP := ellP) (W := W)
        (scalarExponents layout x rawB matrix i) (maskWords matrix i))

noncomputable def realLaw (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (data : SharingPublic q ellP W h S₀ (n + NB ellP)) (layout : Layout q n o)
    (x : def_bits n) (rawB : def_bits (NB ellP)) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
    PMF (SimulationView F κ d q ellP W h S₀) :=
  (Cslib.Probability.PMF.uniformOfFintype
    (ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))).bind fun own =>
      let matrix := Fin.insertNth u own outside
      (Cslib.Probability.PMF.uniformOfFintype (SharingInputShares (n + NB ellP) h)).map fun coins =>
        ⟨disclosureOf F κ d rawB (scalarExponents layout x rawB matrix),
          def_sharing data (globalMessage x rawB) coins matrix,
          fun i => maskPower F .two κ d (maskValue (ellP := ellP) (W := W) (maskWords matrix i))⟩

/-- Draw one independent replacement integer per scalar and shift it by the outside words. -/
noncomputable def replacementOpeningLaw (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
    PMF (OpeningIndex q ellP → ℕ) :=
  let index := openingIndex q ellP
  let matrix := omittedArray u outside
  (Cslib.Probability.PMF.piFin fun i =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ maskWidth ellP W))).map fun fair =>
      maskValue (ellP := ellP) (W := W) (maskWords matrix (index.symm i)) + fair.val).map
    fun values i => values (index i)

noncomputable def simulationFromOpening (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))
    (opened : OpeningIndex q ellP → ℕ) :
    PMF (SharingView (Routing.M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W)) :=
  let a := encodedBitCount q ellP W (h + 1)
  let n := formulaPaddingIndex S₀
  let j := JLoc q ellP W
  let transcript := openingTranscript (W := W) (h := h) opened
  (Cslib.Probability.PMF.uniformOfFintype (SharingInputShares XLen h)).bind fun outsideInputs =>
    (Cslib.Probability.PMF.pi fun cell : SharingCell (Routing.M q) =>
      Cslib.Probability.PMF.pi fun f : Fin a => triangularMaskSimLaw n (transcript cell f)).bind fun systems =>
      (Cslib.Probability.PMF.uniformOfFintype
        (TreeCoinGrid (Routing.M q) a n h j)).map fun fair =>
          let off := sharingOffTree data u outsideInputs outside
          fun cell f p v => sharingFillTree u (systems cell f p.1 p.2) (off cell f p)
            (fun e => bitValue (fair f p e cell.2 cell.1)) v

/-- The simulation kernel receives only the public inputs and the source-two powers. -/
noncomputable def simLaw (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))
    (powers : Disclosure F κ d q ellP) : PMF (SimulationView F κ d q ellP W h S₀) :=
  (replacementOpeningLaw u outside).bind fun opened =>
    (simulationFromOpening data u outside opened).map fun view =>
      ⟨powers, view, fun i => maskPower F .two κ d (opened i) - powers.scalarPower i⟩

/-- Feed the simulator the real marginal law of the disclosed powers. -/
noncomputable def idealLaw (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (data : SharingPublic q ellP W h S₀ (n + NB ellP)) (layout : Layout q n o)
    (x : def_bits n) (rawB : def_bits (NB ellP)) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
    PMF (SimulationView F κ d q ellP W h S₀) :=
  (Cslib.Probability.PMF.uniformOfFintype
    (ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))).bind fun own =>
      simLaw F κ d data u outside
        (disclosureOf F κ d rawB (scalarExponents layout x rawB (Fin.insertNth u own outside)))

end

end Obfuscation.Sharing

end
