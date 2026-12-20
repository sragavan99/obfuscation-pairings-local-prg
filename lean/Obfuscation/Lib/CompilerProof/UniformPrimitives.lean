module

public import Obfuscation.Lib.CompilerProof.UniformMetadata
public import Obfuscation.Lib.CompilerProof.UniformLevelCode
public import Obfuscation.Lib.CompilerProof.UniformTapeCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM

/-- Public generator wiring width, sampler tape width, sampler circuit and step circuit. -/
abbrev GeneratorWords := ℕ × ℕ × RawCode × RawCode

abbrev generatorWordsEncoding : GeneratorWords ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd Boolean.encCode Boolean.encCode))

/-- FE key/ciphertext widths and coin widths, followed by Joint, Dec and Comp codes. -/
abbrev FEWords := ℕ × ℕ × ℕ × ℕ × ℕ × RawCode × RawCode × RawCode

abbrev feWordsEncoding : FEWords ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
    (encProd Boolean.encCode (encProd Boolean.encCode Boolean.encCode))))))

def defGenWords {k : ℕ} (G : def_gen k) : GeneratorWords :=
  (G.wiringWidth, G.sampleWiring.coins, G.sampleWiring.circuit.code, G.step.code)

def defFEWords {mu N T o : ℕ} (E : def_fe_1key mu N T o) : FEWords :=
  (E.pkLen, E.keyLen, E.ctLen, E.joint.coins, E.enc.coins, E.joint.circuit.code, E.dec.code, E.comp.code)

/-- Decode a public binary width with a unary cap, including on malformed descriptions. -/
def readBoundedWidth (cap : ℕ) (field : ℕ) (word : List Bool) : ℕ :=
  min (descriptionNat field word) cap

@[fun_prop]
theorem computable_readBoundedWidth {α : Type} {input : α ↪ List Bool}
    {cap : α → ℕ} {word : α → List Bool} (field : ℕ)
    (hCap : ComputableInPolyTime cap input encUnary) (hWord : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun p => readBoundedWidth (cap p) field (word p)) input encUnary := by
  have hField := (computable_descriptionNat field).comp hWord
  have hCapB := ComputableInPolyTime.unary_to_binary.comp hCap
  have hMin : ComputableInPolyTime (fun p => min (descriptionNat field (word p)) (cap p))
      input encNat := by
    exact ((ComputableInPolyTime.binary_le' hField hCapB).ite_decide hField hCapB).of_enc_eq
      (fun p => by simp only [Function.comp_apply, Nat.min_def])
  exact ComputableInPolyTime.binary_to_unary_bounded hMin hCap (fun _ => min_le_right _ _)

/-- Read the generator description supplied by the uniform printer. -/
def readGeneratorWords (cap : ℕ) (word : List Bool) : GeneratorWords :=
  (readBoundedWidth cap 0 word, readBoundedWidth cap 1 word,
    projectCodeDecoder.decode (descriptionField 2 word), projectCodeDecoder.decode (descriptionField 3 word))

@[fun_prop]
theorem computable_readGeneratorWords {α : Type} {input : α ↪ List Bool}
    {cap : α → ℕ} {word : α → List Bool}
    (hCap : ComputableInPolyTime cap input encUnary) (hWord : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun p => readGeneratorWords (cap p) (word p)) input generatorWordsEncoding := by
  have h0 := computable_readBoundedWidth 0 hCap hWord
  have h1 := computable_readBoundedWidth 1 hCap hWord
  have h2 := computable_projectCodeDecoder.comp ((computable_descriptionField 2).comp hWord)
  have h3 := computable_projectCodeDecoder.comp ((computable_descriptionField 3).comp hWord)
  exact h0.prod (h1.prod (h2.prod h3))

private theorem generatorDescription_frames {k : ℕ} (G : def_gen k) :
    frames (GenCircuitDescriptions G) =
      [encNat G.wiringWidth, encNat G.sampleWiring.coins,
        circuitWord G.sampleWiring.circuit, circuitWord G.step] := by
  rw [GenCircuitDescriptions, frames_encList_append, frames_encList]
  rfl

theorem readGeneratorWords_eq {k cap : ℕ} (G : def_gen k) (hW : G.wiringWidth ≤ cap)
    (hC : G.sampleWiring.coins ≤ cap) :
    readGeneratorWords cap (GenCircuitDescriptions G) = defGenWords G := by
  simp only [readGeneratorWords, readBoundedWidth, descriptionNat, descriptionField, defGenWords,
    generatorDescription_frames]
  change (min (ofBits (encNat G.wiringWidth)) cap, min (ofBits (encNat G.sampleWiring.coins)) cap,
    projectCodeDecoder.decode (circuitWord G.sampleWiring.circuit),
    projectCodeDecoder.decode (circuitWord G.step)) = _
  rw [ofBits_encNat, ofBits_encNat, Nat.min_eq_left hW, Nat.min_eq_left hC]
  rw [circuitWord, circuitWord, projectCodeDecoder.decode_enc, projectCodeDecoder.decode_enc]

/-- Read FE widths and the three supplied circuit descriptions. -/
def readFEWords (ctCap keyCap : ℕ) (word : List Bool) : FEWords :=
  (readBoundedWidth ctCap 0 word, readBoundedWidth keyCap 1 word, readBoundedWidth ctCap 2 word,
    readBoundedWidth keyCap 3 word, readBoundedWidth ctCap 4 word,
    projectCodeDecoder.decode (descriptionField 6 word), projectCodeDecoder.decode (descriptionField 7 word),
    projectCodeDecoder.decode (descriptionField 8 word))

@[fun_prop]
theorem computable_readFEWords {α : Type} {input : α ↪ List Bool}
    {ctCap keyCap : α → ℕ} {word : α → List Bool}
    (hCt : ComputableInPolyTime ctCap input encUnary)
    (hKey : ComputableInPolyTime keyCap input encUnary)
    (hWord : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun p => readFEWords (ctCap p) (keyCap p) (word p)) input feWordsEncoding := by
  have h0 := computable_readBoundedWidth 0 hCt hWord
  have h1 := computable_readBoundedWidth 1 hKey hWord
  have h2 := computable_readBoundedWidth 2 hCt hWord
  have h3 := computable_readBoundedWidth 3 hKey hWord
  have h4 := computable_readBoundedWidth 4 hCt hWord
  have h6 := computable_projectCodeDecoder.comp ((computable_descriptionField 6).comp hWord)
  have h7 := computable_projectCodeDecoder.comp ((computable_descriptionField 7).comp hWord)
  have h8 := computable_projectCodeDecoder.comp ((computable_descriptionField 8).comp hWord)
  exact h0.prod (h1.prod (h2.prod (h3.prod (h4.prod (h6.prod (h7.prod h8))))))

private theorem feDescription_frames {mu N T o : ℕ} (E : def_fe_1key mu N T o) :
    frames (FECircuitDescriptions E) =
      [encNat E.pkLen, encNat E.keyLen, encNat E.ctLen, encNat E.joint.coins, encNat E.enc.coins,
        encNat E.encSizeCap, circuitWord E.joint.circuit, circuitWord E.dec, circuitWord E.comp] := by
  rw [FECircuitDescriptions, frames_encList_append, frames_encList]
  rfl

theorem readFEWords_eq {mu N T o ctCap keyCap : ℕ} (E : def_fe_1key mu N T o)
    (hPk : E.pkLen ≤ ctCap) (hKey : E.keyLen ≤ keyCap) (hCt : E.ctLen ≤ ctCap)
    (hJoint : E.joint.coins ≤ keyCap) (hEnc : E.enc.coins ≤ ctCap) :
    readFEWords ctCap keyCap (FECircuitDescriptions E) = defFEWords E := by
  simp only [readFEWords, readBoundedWidth, descriptionNat, descriptionField, defFEWords,
    feDescription_frames]
  change (min (ofBits (encNat E.pkLen)) ctCap, min (ofBits (encNat E.keyLen)) keyCap,
    min (ofBits (encNat E.ctLen)) ctCap, min (ofBits (encNat E.joint.coins)) keyCap,
    min (ofBits (encNat E.enc.coins)) ctCap, projectCodeDecoder.decode (circuitWord E.joint.circuit),
    projectCodeDecoder.decode (circuitWord E.dec), projectCodeDecoder.decode (circuitWord E.comp)) = _
  simp only [ofBits_encNat, Nat.min_eq_left hPk, Nat.min_eq_left hKey, Nat.min_eq_left hCt,
    Nat.min_eq_left hJoint, Nat.min_eq_left hEnc, circuitWord, projectCodeDecoder.decode_enc]

/-- Run the wiring sampler on the given tape without a separate data input. -/
def sampleWiringWord (G : GeneratorWords) (coins : List Bool) : List Bool :=
  evalCircuitOutputs G.2.2.1 coins

@[fun_prop]
theorem computable_sampleWiringWord {α : Type} {input : α ↪ List Bool}
    {G : α → GeneratorWords} {coins : α → List Bool}
    (hGen : ComputableInPolyTime G input generatorWordsEncoding)
    (hCoins : ComputableInPolyTime coins input encBits) :
    ComputableInPolyTime (fun p => sampleWiringWord (G p) (coins p)) input encBits :=
  computableInPolyTime_evalCircuitOutputs hGen.snd'.snd'.fst' hCoins

@[simp]
theorem sampleWiringWord_eq {k : ℕ} (G : def_gen k) (coins : def_bits G.sampleWiring.coins) :
    sampleWiringWord (defGenWords G) (List.ofFn coins) =
      List.ofFn (G.sampleWiring.run Fin.elim0 coins) := by
  rw [sampleWiringWord, defGenWords, def_algo.run]
  rw [← List.nil_append (List.ofFn coins), ← List.ofFn_zero (f := Fin.elim0),
    ← List.ofFn_fin_append, evalCircuitOutputs_code]

end Obfuscation.Compiler
