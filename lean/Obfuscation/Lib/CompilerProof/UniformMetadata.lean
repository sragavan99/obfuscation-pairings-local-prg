module

public import Obfuscation.Defs.Compiler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import Obfuscation.Lib.CompilerDimensionBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Compiler

open Turing.MultiTapeTM Cslib

/-- The parameters used to fix the compiler's output cap and tape width. -/
abbrev PublicShape := ℕ × ℕ × ℕ × ℕ

/-- Unary encoding in the same order as the uniform IO interface. -/
abbrev publicShapeEncoding : PublicShape ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

/-- Reorder the public fields into the dimension formulas' argument order. -/
def dimensionsFor (a : CompilerScale) (p : PublicShape) : CompilerDimensions :=
  compilerDimensions a p.1 p.2.2.1 p.2.1 p.2.2.2

/-- The FE printer is called on the shape of the current level. -/
def levelParameters (a : CompilerScale) (p : PublicShape × ℕ) : FEParameters :=
  let d := dimensionsFor a p.1
  (d.mu, d.messageWidth p.2, d.T, d.levelOutput p.1.2.2.1 p.1.2.2.2 p.2)

@[fun_prop]
theorem computable_width (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).w)
      publicShapeEncoding encUnary := by
  change ComputableInPolyTime (fun p : PublicShape => a.width p.1 p.2.2.1 p.2.1 p.2.2.2)
    publicShapeEncoding encUnary
  polytime [CompilerScale.width, publicShapeEncoding]

@[fun_prop]
theorem computable_seed (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).d)
      publicShapeEncoding encUnary :=
  (ComputableInPolyTime.unary_pow a.seedExponent).comp (computable_width a)

@[fun_prop]
theorem computable_mu (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).mu)
      publicShapeEncoding encUnary :=
  (ComputableInPolyTime.unary_pow a.securityExponent).comp (computable_width a)

@[fun_prop]
theorem computable_sourceCap (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).S)
      publicShapeEncoding encUnary :=
  (ComputableInPolyTime.unary_pow a.circuitExponent).comp (computable_width a)

@[fun_prop]
theorem computable_programWidth (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).P)
      publicShapeEncoding encUnary := by
  let S := fun p => (dimensionsFor a p).S
  have hS : ComputableInPolyTime S publicShapeEncoding encUnary := computable_sourceCap a
  change ComputableInPolyTime (fun p => 2 ^ 20 * S p * Nat.clog 2 (S p + 2))
    publicShapeEncoding encUnary
  polytime

@[fun_prop]
theorem computable_functionCap (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).T)
      publicShapeEncoding encUnary := by
  let w := fun p => (dimensionsFor a p).w
  let P := fun p => (dimensionsFor a p).P
  have hw : ComputableInPolyTime w publicShapeEncoding encUnary := computable_width a
  have hP : ComputableInPolyTime P publicShapeEncoding encUnary := computable_programWidth a
  change ComputableInPolyTime (fun p => w p ^ (a.gateExponent + 10) * P p) publicShapeEncoding encUnary
  polytime

@[fun_prop]
theorem computable_rootCeil {α : Type} {input : α ↪ List Bool} {den x : α → ℕ}
    (hden : ComputableInPolyTime den input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun p => compilerRootCeil (den p) (x p)) input encUnary := by
  polytime [compilerRootCeil]

@[fun_prop]
theorem computable_tapeWidth (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).R)
      publicShapeEncoding encUnary := by
  let w := fun p => (dimensionsFor a p).w
  let T := fun p => (dimensionsFor a p).T
  have hw : ComputableInPolyTime w publicShapeEncoding encUnary := computable_width a
  have hT : ComputableInPolyTime T publicShapeEncoding encUnary := computable_functionCap a
  change ComputableInPolyTime (fun p => compilerRootCeil a.savingDenominator
    (w p ^ ((a.gateExponent + 3) * a.succinctExponent * a.savingDenominator) *
      T p ^ (a.savingDenominator - 1))) publicShapeEncoding encUnary
  polytime

@[fun_prop]
theorem computable_rawKeyCap (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).secretKeyCap)
      publicShapeEncoding encUnary :=
  (ComputableInPolyTime.unary_pow a.secretKeyExponent).comp (computable_width a)

@[fun_prop]
theorem computable_secretWidth (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).secretWidth)
      publicShapeEncoding encUnary :=
  (ComputableInPolyTime.unary_pow a.secretExponent).comp (computable_width a)

@[fun_prop]
theorem computable_outputCap (a : CompilerScale) :
    ComputableInPolyTime (fun p : PublicShape => (dimensionsFor a p).outputSize)
      publicShapeEncoding encUnary :=
  (ComputableInPolyTime.unary_pow a.workExponent).comp (computable_width a)

@[fun_prop]
theorem computable_levelParameters (a : CompilerScale) :
    ComputableInPolyTime (levelParameters a) (encProd publicShapeEncoding encUnary)
      feParameterEncoding := by
  let input := encProd publicShapeEncoding encUnary
  have hFirst := ComputableInPolyTime.fst publicShapeEncoding encUnary
  have hLevel := ComputableInPolyTime.snd publicShapeEncoding encUnary
  have hMu := (computable_mu a).comp hFirst
  have hSeed := (computable_seed a).comp hFirst
  have hT := (computable_functionCap a).comp hFirst
  have hR := (computable_tapeWidth a).comp hFirst
  have hN := ComputableInPolyTime.unary_add' hLevel
    (ComputableInPolyTime.unary_add' hSeed (ComputableInPolyTime.const 1))
  have hTop : ComputableInPolyTime (fun p : PublicShape × ℕ => p.1.2.2.1) input encUnary := by
    polytime [input, publicShapeEncoding]
  have hO : ComputableInPolyTime (fun p : PublicShape × ℕ => p.1.2.2.2) input encUnary := by
    polytime [input, publicShapeEncoding]
  have hEqual := ComputableInPolyTime.decide_eq' hLevel hTop
  have hOut := ComputableInPolyTime.ite_decide hEqual hO (ComputableInPolyTime.unary_add' hR hR)
  exact hMu.prod (hN.prod (hT.prod hOut))

/-- Read one complete field from a concatenation of framed words. -/
def descriptionField (n : ℕ) (word : List Bool) : List Bool :=
  (frames word).getD n []

/-- Read a binary natural field. The chosen default on a malformed description is zero. -/
def descriptionNat (n : ℕ) (word : List Bool) : ℕ :=
  ofBits (descriptionField n word)

@[fun_prop]
theorem computable_descriptionField (n : ℕ) :
    ComputableInPolyTime (descriptionField n) encBits encBits := by
  unfold descriptionField
  exact ComputableInPolyTime.listGetDWithInput computableInPolyTime_frames (ComputableInPolyTime.const n) []

@[fun_prop]
theorem computable_descriptionNat (n : ℕ) :
    ComputableInPolyTime (descriptionNat n) encBits encNat :=
  ComputableInPolyTime.bitsToNat.comp (computable_descriptionField n)

private theorem descriptionNat_FEJoint {mu N T o : ℕ} (E : def_fe_1key mu N T o) :
    descriptionNat 3 (FECircuitDescriptions E) = E.joint.coins := by
  rw [descriptionNat, descriptionField, FECircuitDescriptions, frames_encList_append]
  exact ofBits_encNat _

private theorem descriptionNat_GenSampler {k : ℕ} (G : def_gen k) :
    descriptionNat 1 (GenCircuitDescriptions G) = G.sampleWiring.coins := by
  rw [descriptionNat, descriptionField, GenCircuitDescriptions, frames_encList_append]
  exact ofBits_encNat _

private def metadataCoinWidth (a : CompilerScale) (printFE : FEParameters → List Bool)
    (printG : ℕ → List Bool) (p : PublicShape × ℕ) : ℕ :=
  let d := dimensionsFor a p.1
  let sampler := descriptionNat 1 (printG d.d)
  let joint := descriptionNat 3 (printFE (levelParameters a p))
  LevelCoins.width d.d sampler p.2 joint

private theorem computable_metadataCoinWidth (a : CompilerScale)
    {printFE : FEParameters → List Bool} {printG : ℕ → List Bool}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits)
    (hG : ComputableInPolyTime printG encUnary encBits) :
    ComputableInPolyTime (metadataCoinWidth a printFE printG)
      (encProd publicShapeEncoding encUnary) encNat := by
  let input := encProd publicShapeEncoding encUnary
  have hSeed := (computable_seed a).comp (ComputableInPolyTime.fst publicShapeEncoding encUnary)
  have hNatSeed := ComputableInPolyTime.unary_to_binary.comp hSeed
  have hLevel := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.snd publicShapeEncoding encUnary)
  have hSampler := (computable_descriptionNat 1).comp (hG.comp hSeed)
  have hJoint := (computable_descriptionNat 3).comp (hFE.comp (computable_levelParameters a))
  change ComputableInPolyTime (fun p : PublicShape × ℕ =>
    2 * ((dimensionsFor a p.1).d + descriptionNat 1 (printG (dimensionsFor a p.1).d)) + 1 +
      (dimensionsFor a p.1).d + (p.2 + 1) * descriptionNat 1 (printG (dimensionsFor a p.1).d) +
      descriptionNat 3 (printFE (levelParameters a p))) input encNat
  open ComputableInPolyTime in
  exact binary_add'
    (binary_add'
      (binary_add' (binary_add' (binary_mul' (const 2) (binary_add' hNatSeed hSampler)) (const 1))
        hNatSeed)
      (binary_mul' (binary_add' hLevel (const 1)) hSampler))
    hJoint

private def metadataCoins (a : CompilerScale) (printFE : FEParameters → List Bool)
    (printG : ℕ → List Bool) (p : PublicShape) : ℕ :=
  ((List.range (p.2.2.1 - 1)).map fun j => metadataCoinWidth a printFE printG (p, j + 2)).sum

private theorem computable_metadataCoins (a : CompilerScale)
    {printFE : FEParameters → List Bool} {printG : ℕ → List Bool}
    (hFE : ComputableInPolyTime printFE feParameterEncoding encBits)
    (hG : ComputableInPolyTime printG encUnary encBits) :
    ComputableInPolyTime (metadataCoins a printFE printG) publicShapeEncoding encNat := by
  have _ := computable_metadataCoinWidth a hFE hG
  polytime [metadataCoins, publicShapeEncoding]

private theorem coinWidth_sum {d : CompilerDimensions} {n o : ℕ} (I : Input d n o) (k : ℕ) :
    I.coinWidth k = ((List.range (k - 1)).map fun j =>
      LevelCoins.width d.d I.generator.sampleWiring.coins (j + 2) (I.feAt (j + 2)).joint.coins).sum := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k _ ih =>
    rw [Input.coinWidth, ih]
    change _ = ((List.range (k + 1)).map _).sum
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    exact Nat.add_comm _ _

private theorem metadataCoins_eq (a : CompilerScale) (E : FEFamily) (G : GenFamily)
    (hSeed : 0 < a.seedExponent)
    {printFE : FEParameters → List Bool} {printG : ℕ → List Bool}
    (hFE : ∀ mu N tau o, 0 < mu → 0 < tau → printFE (mu, N, tau, o) =
      FECircuitDescriptions (E mu N tau o))
    (hG : ∀ k ≥ 2, printG k = GenCircuitDescriptions (G k))
    (p : PublicShape) :
    metadataCoins a printFE printG p = (def_compiler_io a E G p.1 p.2.1 p.2.2.1 p.2.2.2).coins := by
  change _ = (compilerInput a p.1 p.2.1 p.2.2.1 p.2.2.2 E G).coinWidth p.2.2.1
  rw [coinWidth_sum]
  unfold metadataCoins
  congr 1
  apply List.map_congr_left
  intro j _
  let d := dimensionsFor a p
  have hw : 32 ≤ d.w := by
    change 32 ≤ a.width p.1 p.2.2.1 p.2.1 p.2.2.2
    unfold CompilerScale.width
    omega
  have hk : 2 ≤ d.d := (show 2 ≤ d.w by omega).trans (Nat.le_pow hSeed)
  have hmu : 0 < d.mu := Nat.pow_pos (show 0 < d.w by omega)
  have hT := (compilerDimensions_circuitCaps a p.1 p.2.2.1 p.2.1 p.2.2.2).2.1
  unfold metadataCoinWidth levelParameters
  dsimp only
  rw [hFE d.mu (d.messageWidth (j + 2)) d.T (d.levelOutput p.2.2.1 p.2.2.2 (j + 2))
    hmu hT, hG d.d hk, descriptionNat_FEJoint, descriptionNat_GenSampler]
  rfl

/-- The compiler's metadata machine obtains the primitive coin lengths from the
supplied uniform descriptions and sums the level widths. -/
theorem computable_compiler_metadata (a : CompilerScale) (E : FEFamily) (G : GenFamily)
    (hSeed : 0 < a.seedExponent) (hFE : FEUniform E) (hG : GenUniform G) :
    ComputableInPolyTime
      (fun p : PublicShape =>
        let O := def_compiler_io a E G p.1 p.2.1 p.2.2.1 p.2.2.2
        [O.outSize, O.coins]) publicShapeEncoding (encList encNat) := by
  obtain ⟨printFE, hFEtime, hFEspec⟩ := hFE
  obtain ⟨printG, hGtime, hGspec⟩ := hG
  have hCoins := computable_metadataCoins a hFEtime hGtime
  have hOut := ComputableInPolyTime.unary_to_binary.comp (computable_outputCap a)
  have h : ComputableInPolyTime (fun p => [(dimensionsFor a p).outputSize,
    metadataCoins a printFE printG p]) publicShapeEncoding (encList encNat) := by
    polytime
  exact h.of_enc_eq fun p => by
    rw [metadataCoins_eq a E G hSeed hFEspec hGspec p]
    rfl

end Obfuscation.Compiler
