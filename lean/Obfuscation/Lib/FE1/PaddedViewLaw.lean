module

public import Obfuscation.Defs.FE1.Padded
public import Obfuscation.Lib.FE1.PaddedEndpoint
import Obfuscation.Lib.FE1.PaddedSetupTape
import Obfuscation.Lib.FE1.PublicWorkSetup
import Obfuscation.Lib.CompilerExpansionCircuits
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Probability.PMF.Uniform

/-!
Checks equality of the padded and native selective views after applying
the specified parser circuit. The uniform padded setup and encryption
tapes have the required native prefixes at each conditional draw.
Outside Lean: Mathlib's PMF map, bind and support equations and
cslib-frontier's `PMF.bind_congr_on_support` and finite uniform support.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Probability

variable {C : Configuration} {I : Instance} {o : ℕ}

private def joinedTape {a b n : ℕ} (h : n = a + b) (front : def_bits a) (back : def_bits b) :
    def_bits n := fun j => bitsAppend front back (Fin.cast h j)

private theorem list_joinedTape {a b n : ℕ} (h : n = a + b) (front : def_bits a) (back : def_bits b) :
    List.ofFn (joinedTape h front back) = List.ofFn front ++ List.ofFn back := by
  subst n
  exact List.ofFn_fin_append ..

private theorem uniform_joinedTape {a b n : ℕ} (h : n = a + b) :
    uniformBits n = (uniformBits a).bind (fun front => (uniformBits b).map (joinedTape h front)) := by
  subst n
  exact (Compiler.uniformBits_append_expansion a b).symm

private theorem ofFn_prefix_append {width : ℕ} {word : List Bool} (fit : word.length ≤ width) :
    ∃ suffix : List Bool, List.ofFn (BitString.ofList width word) = word ++ suffix :=
  ⟨_, ofFn_ofList_of_fit fit⟩

theorem padSelectiveWord_nativeSample (valid : C.Valid) {E : def_fe_1key I.security I.messageWidth I.functionCap o}
    (keyBound width : ℕ) (fits : NativeViewFits C I width)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (head : def_bits (C.setupPrefixWidth I))
    (S : SetupPlan C I o) (prepared : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head) = some S)
    (tail : def_bits S.tailWidth) (x : def_bits I.messageWidth)
    (r : def_bits (S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I))) :
    let key := S.issue (List.ofFn tail)
    let ct := encrypt C I key.publicKey.word x (List.ofFn r)
    padSelectiveWord C I o keyBound E
        (List.ofFn (BitString.ofList width (key.publicKey.word ++ key.word ++ ct))) =
      paddedIssuedView E keyBound key ct := by
  intro key ct
  let word := key.publicKey.word ++ key.word ++ ct
  have ht : word ∈ (selectiveWords C I f x).support := by
    unfold selectiveWords
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨head, PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [prepared]
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨tail, PMF.mem_support_uniformOfFintype _, ?_⟩
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨r, PMF.mem_support_uniformOfFintype _, rfl⟩
  obtain ⟨suffix, hSuffix⟩ := ofFn_prefix_append (fits f x word ht)
  change padSelectiveWord C I o keyBound E (List.ofFn (BitString.ofList width word)) = _
  rw [hSuffix]
  exact padSelectiveWord_of_issued E keyBound key ct suffix (issuedCiphertext_length valid S _ _ x)

set_option maxHeartbeats 1000000 in
private theorem issued_view_at_padded_tape (valid : C.Valid)
    {E : def_fe_1key I.security I.messageWidth I.functionCap o} {budget : ℝ} {keyBound tailBound : ℕ}
    (impl : PaddedFEImplementation C I o E budget keyBound tailBound)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (head : def_bits (C.setupPrefixWidth I))
    (S : SetupPlan C I o) (hS : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head) = some S)
    (tail : def_bits tailBound) (x : def_bits I.messageWidth) :
    let j := joinedTape impl.2.1 head tail
    let key := S.issue (List.ofFn tail)
    let tape := S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    let issued := FEJoint E f j
    ∃ (hTail : S.tailWidth ≤ tailBound) (hTape : tape ≤ E.enc.coins),
      ∀ r : def_bits E.enc.coins,
        bitsAppend (bitsAppend issued.1 issued.2) (FEEnc E issued.1 x r) =
          paddedIssuedView E keyBound
            (S.issue (List.ofFn (fun i : Fin S.tailWidth => tail (Fin.castLE hTail i))))
            (encrypt C I key.publicKey.word x (List.ofFn (fun i : Fin tape => r (Fin.castLE hTape i)))) := by
  intro j key tape issued
  have hTapeWord : List.ofFn j = List.ofFn head ++ List.ofFn tail := list_joinedTape impl.2.1 head tail
  have hActual : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn j) = some S := by
    rw [hTapeWord, prepareSetup_append_exactPrefix valid, hS]
  have hNative : (feScheme C I).setup o (List.ofFn (def_code f)) (List.ofFn j) =
      (key.publicKey.word, key.word) := by
    change setup C I o (List.ofFn (def_code f)) (List.ofFn j) = _
    rw [hTapeWord, publicWork_setup_issue valid f head S hS]
  obtain ⟨S', hS', hTail, _, _, _, _, pk, sk, _, hTape, _, _, _, _, _, hEnc⟩ := impl.2.2.2.2 f j
  have same : S' = S := Option.some.inj (hS'.symm.trans hActual)
  subst S'
  refine ⟨hTail, hTape, fun r => ?_⟩
  change issued.1 = BitString.ofList E.pkLen ((feScheme C I).setup o
    (List.ofFn (def_code f)) (List.ofFn j)).1 at pk
  change List.ofFn issued.2 = padFunctionalKey keyBound ((feScheme C I).setup o
    (List.ofFn (def_code f)) (List.ofFn j)).2 at sk
  rw [hNative] at pk sk
  have hKey : issued.2 = BitString.ofList E.keyLen (padFunctionalKey keyBound key.word) := by
    rw [← sk, BitString.ofList_ofFn]
  have hEnc' := (hEnc x r).1
  change FEEnc E issued.1 x r = BitString.ofList E.ctLen
    ((feScheme C I).encrypt ((feScheme C I).setup o (List.ofFn (def_code f)) (List.ofFn j)).1 x
      ((List.ofFn r).take tape)) at hEnc'
  rw [hNative, ← ofFn_restrict hTape] at hEnc'
  have truncate : S.issue (List.ofFn (fun i : Fin S.tailWidth => tail (Fin.castLE hTail i))) = key := by
    rw [ofFn_restrict hTail, S.issue_take]
  rw [hEnc', pk, hKey, truncate]
  rfl

set_option maxHeartbeats 1500000 in
/-- The public padding processor pushes the actual native view forward to the
fixed-width FE view, including all tape and layout choices. -/
theorem paddedView_eq_FEView (valid : C.Valid) (shape : C.ValidInstance I)
    {E : def_fe_1key I.security I.messageWidth I.functionCap o} {budget : ℝ} {keyBound tailBound width : ℕ}
    (impl : PaddedFEImplementation C I o E budget keyBound tailBound)
    (fits : NativeViewFits C I width)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (processor : def_circuit width ((E.pkLen + E.keyLen) + E.ctLen))
    (hEval : ∀ word, evalCircuit processor word = padSelectiveWord C I o keyBound E (List.ofFn word)) :
    (selectiveView C I f x width).map (evalCircuit processor) = FEView E f x := by
  unfold selectiveView selectiveWords FEView
  rw [PMF.map_comp, PMF.map_bind, uniform_joinedTape impl.2.1, PMF.bind_bind]
  congr 1
  funext head
  obtain ⟨S, prepared⟩ := prepareSetup_some valid shape f (List.ofFn head)
  rw [prepared, PMF.map_bind, PMF.bind_map]
  have split (tail : def_bits tailBound) := issued_view_at_padded_tape valid impl f head S prepared tail x
  obtain ⟨hTail, hTape, _⟩ := split (fun _ => false)
  let tape := S.plan.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
  let native (tail : def_bits S.tailWidth) (r : def_bits tape) :=
    let key := S.issue (List.ofFn tail)
    paddedIssuedView E keyBound key (encrypt C I key.publicKey.word x (List.ofFn r))
  trans (uniformBits S.tailWidth).bind (fun tail => (uniformBits tape).map (native tail))
  · congr 1
    funext tail
    rw [PMF.map_comp]
    congr 1
    funext r
    rw [Function.comp_apply, Function.comp_apply, hEval]
    exact padSelectiveWord_nativeSample valid keyBound width fits f head S prepared tail x r
  · rw [← SPRG.uniformBits_map_prefix hTail, PMF.bind_map]
    congr 1
    funext tail
    rw [Function.comp_apply, ← SPRG.uniformBits_map_prefix hTape, PMF.map_comp]
    congr 1
    funext r
    obtain ⟨hTail', hTape', hWord⟩ := split tail
    have h := (hWord r).symm
    have hKey := S.issue_take (List.ofFn tail)
    rw [← ofFn_restrict hTail] at hKey
    simpa only [Function.comp_def, native, hKey] using h

end Obfuscation.FE1

end
