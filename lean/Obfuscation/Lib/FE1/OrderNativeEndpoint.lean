module

public import Obfuscation.Defs.FE1.NativeView
public import Obfuscation.Defs.FE1.OrderHonest
import Obfuscation.Lib.FE1.NativeReadLaw
import Obfuscation.Lib.CompilerExpansionCircuits
import Obfuscation.Lib.SPRG.TapeWiringLaw
import Obfuscation.Proofs.lem_dims
import Obfuscation.Proofs.lem_group_params

/-!
Outside Lean: cslib-frontier's `PMF.pi_map` and `PMF.pi_uniformOfFintype`, 
`Cslib.BitString.blocksEquiv`, `Cslib.Circuits.Circuit.ofCode_code`,
and Lean's list and PMF bind/map laws.
Checks that the bounded selective view is the mixture of the bounded views
with the sampled public index tuple fixed.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Circuits

variable {C : Configuration} {I : Instance} {o n : ℕ}

theorem Configuration.matrixFits (C : Configuration) (I : Instance) (shape : C.ValidInstance I) :
    C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch := by
  rw [show C.matrixSide I = I.matrixWidth C.generator C.compression C.constants from
    I.routingWidth_eq _ _ _]
  exact (lem_dims C.generator C.compression C.constants I shape).2.2.2.2.1

theorem Configuration.seedFits (C : Configuration) (I : Instance) (valid : C.Valid) :
    (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I := by
  have hn : 0 < C.nativeLength I := pow_pos (Nat.two_pow_pos _) _
  exact ((C.nativeGenerator I).tapeFits_of_seedCosts (valid.1.2.2.1 _ hn).2.2
    valid.2.2.2).2.1

theorem Configuration.wiringsFromIndices_some (C : Configuration) (I : Instance)
    (shape : C.ValidInstance I) (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) :
    ∃ wirings, C.wiringsFromIndices I indices = some wirings := by
  unfold Configuration.wiringsFromIndices
  rw [dite_eq_left (C.matrixFits I shape)]
  exact ⟨_, rfl⟩

private theorem tapeWord_append_head {a b : ℕ} (left : def_bits a) (right : def_bits b) :
    tapeWord a 0 (List.ofFn (bitsAppend left right)) = left := by
  change Cslib.BitString.ofList a (List.ofFn (Fin.append left right)) = left
  rw [List.ofFn_fin_append, ← Cslib.BitString.ofList_take]
  have ht : (List.ofFn left ++ List.ofFn right).take a = List.ofFn left := by
    simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn left) (l₂ := List.ofFn right))
  rw [ht, Cslib.BitString.ofList_ofFn]

private theorem tapeWord_ofFn_block {k b : ℕ} (bits : def_bits (k * b)) (i : Fin k) :
    tapeWord b (i.val * b) (List.ofFn bits) = Cslib.BitString.block bits i := by
  funext j
  let ij := finProdFinEquiv (i, j)
  have h : i.val * b + j.val = ij.val := by change _ = _ + _; ac_rfl
  simp only [tapeWord, Cslib.BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop,
    h, Cslib.BitString.block_apply, List.getElem?_ofFn, dite_eq_left ij.isLt, Option.getD_some]
  rfl

private theorem tapeWord_append_block {a k b : ℕ} (left : def_bits a)
    (right : def_bits (k * b)) (i : Fin k) :
    tapeWord b (a + i.val * b) (List.ofFn (bitsAppend left right)) = Cslib.BitString.block right i := by
  unfold tapeWord
  change Cslib.BitString.ofList b ((List.ofFn (Fin.append left right)).drop (a + i.val * b)) = _
  rw [List.ofFn_fin_append, ← List.drop_drop]
  have hd : (List.ofFn left ++ List.ofFn right).drop a = List.ofFn right := by
    simpa only [List.length_ofFn] using (List.drop_append_length (l₁ := List.ofFn left) (l₂ := List.ofFn right))
  rw [hd]
  exact tapeWord_ofFn_block right i

private def groupsFromBits (C : Configuration) (I : Instance)
    (bits : def_bits (C.levels * C.groupTapeWidth I)) : C.LevelDescriptions I :=
  groupsOnTape C.implementation C.levels (C.groupIndex I) (Cslib.BitString.block bits)

private theorem prepareSetup_split (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hasRoot : 0 < C.levels) (idTape : def_bits (C.indexTapeWidth I))
    (groupsTape : def_bits (C.levels * C.groupTapeWidth I)) :
    prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn (bitsAppend idTape groupsTape)) =
    (C.wiringsFromIndices I (C.indicesFromTape I idTape)).bind fun wirings =>
      prepareSetupFromPublic C I o f hasRoot wirings (groupsFromBits C I groupsTape) := by
  simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code, bind, Option.bind_some,
    dite_eq_left f.property, dite_eq_left hasRoot, Configuration.wiringsFromIndexTape, tapeWord_append_head,
    groupsFromBits, tapeWord_append_block]
  rfl

private theorem indicesFromTape_law (C : Configuration) (I : Instance) :
    (uniformBits (C.indexTapeWidth I)).map (C.indicesFromTape I) = orderIndexLaw C I := by
  let A := C.nativeGenerator I
  unfold orderIndexLaw Configuration.indicesFromTape
  change (uniformBits (C.shares I * A.idSampler.coins)).map (fun tape share =>
    A.idSampler.run Fin.elim0 (Cslib.BitString.block tape share)) =
    PMF.pi fun _ : Fin (C.shares I) => (uniformBits A.idSampler.coins).map (A.idSampler.run Fin.elim0)
  rw [PMF.pi_map]
  unfold uniformBits
  rw [PMF.pi_uniformOfFintype]
  rw [← PMF.uniformOfFintype_map_equiv
    (Cslib.BitString.blocksEquiv.symm : (Fin (C.shares I) → def_bits A.idSampler.coins) ≃
      def_bits (C.shares I * A.idSampler.coins))]
  simp only [PMF.map_comp, Function.comp_def, Cslib.BitString.block_blocksEquiv_symm]

private theorem groupsFromBits_law (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) :
    (uniformBits (C.levels * C.groupTapeWidth I)).map (groupsFromBits C I) = orderDescriptionLaw C I := by
  have hg := (lem_group_params C.implementation C.generator C.compression C.constants I
    C.groupExponent valid.2.1 shape valid.2.2.1).1
  refine Eq.trans ?_ hg
  let b := (C.implementation.setupCircuit (C.groupIndex I)).coins
  let cut : (Fin C.levels → def_bits b) ≃ def_bits (C.levels * b) := Cslib.BitString.blocksEquiv.symm
  change (PMF.uniformOfFintype (def_bits (C.levels * b))).map (fun bits =>
    groupsOnTape C.implementation C.levels (C.groupIndex I) (Cslib.BitString.block bits)) =
    (PMF.uniformOfFintype (Fin C.levels → def_bits b)).map
      (groupsOnTape C.implementation C.levels (C.groupIndex I))
  rw [← PMF.uniformOfFintype_map_equiv cut, PMF.map_comp]
  simp only [Function.comp_def, cut, Cslib.BitString.block_blocksEquiv_symm]

private theorem setupPrefix_law (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hasRoot : 0 < C.levels) (valid : C.Valid) (shape : C.ValidInstance I) :
    (uniformBits (C.setupPrefixWidth I)).map
      (fun fstTape => prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn fstTape)) =
    (orderIndexLaw C I).bind (orderSetupGivenIndices f hasRoot) := by
  unfold Configuration.setupPrefixWidth
  rw [← Compiler.uniformBits_append_expansion, PMF.map_bind]
  let idxTape := uniformBits (C.indexTapeWidth I)
  let groupTape := uniformBits (C.levels * C.groupTapeWidth I)
  let make := fun indices groups => (C.wiringsFromIndices I indices).bind fun wirings =>
    prepareSetupFromPublic C I o f hasRoot wirings groups
  calc
    _ = idxTape.bind fun tape => groupTape.map fun grp =>
        make (C.indicesFromTape I tape) (groupsFromBits C I grp) := by
      simp only [PMF.map_comp, Function.comp_def, prepareSetup_split (C := C) f hasRoot, idxTape, groupTape, make]
    _ = (idxTape.map (C.indicesFromTape I)).bind fun indices =>
        (groupTape.map (groupsFromBits C I)).map (make indices) := by
      simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    _ = _ := by
      change ((uniformBits (C.indexTapeWidth I)).map (C.indicesFromTape I)).bind (fun indices =>
        ((uniformBits (C.levels * C.groupTapeWidth I)).map (groupsFromBits C I)).map (make indices)) = _
      rw [indicesFromTape_law, groupsFromBits_law C I valid shape]
      rfl

private theorem nativeView_from_some (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (tail tape : List Bool) (seedFits : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I) :
    let key := S.issue tail
    let pk := key.publicKey
    Cslib.BitString.ofList n (pk.word ++ key.word ++ encrypt C I pk.word x tape) =
      ((encryptionState pk x tape).map fun enc =>
        (⟨tail, {enc with pk}, rfl⟩ : OrderHonestState S).sentView (n := n)).getD (fun _ => false) := by
  have hread : PublicKey.read C I (S.issue tail).publicKey.word = some ((S.issue tail).publicKey, []) := by
    simpa using PublicKey.read_word (S.issue tail).publicKey []
  simp only [encrypt, hread, bind, Option.bind_some, List.isEmpty_nil, guard, ite_true, Option.pure_def]
  simp only [encryptionState, dite_eq_left seedFits, Option.map_some, Option.getD_some, Option.bind_some,
    OrderHonestState.sentView, viewWord, Ciphertext.word]

private def finishBoundedSetup (x : def_bits I.messageWidth) (ready : Option (SetupPlan C I o)) : BitLaw n :=
  ready.elim (PMF.pure (fun _ => false)) fun S =>
    (S.orderState x false).bind fun honest =>
      honest.elim (PMF.pure (fun _ => false)) fun state => PMF.pure state.sentView

theorem selectiveView_eq_orderBounded (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (valid : C.Valid) (shape : C.ValidInstance I) :
    selectiveView C I f x n =
      (orderIndexLaw C I).bind (orderBoundedViewGiven f x (C.levels_pos valid)) := by
  let hasRoot := C.levels_pos valid
  have hf := C.seedFits I valid
  calc
    _ = ((uniformBits (C.setupPrefixWidth I)).map
        (fun fstTape => prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn fstTape))).bind
        (finishBoundedSetup x) := by
      unfold selectiveView selectiveWords
      rw [PMF.map_bind, PMF.bind_map]
      apply congrArg (uniformBits (C.setupPrefixWidth I)).bind
      funext fstTape
      dsimp only [Function.comp_apply]
      cases h : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn fstTape) with
      | none =>
        simp only [finishBoundedSetup, Option.elim_none, ← PMF.bind_pure_comp, PMF.pure_bind]
        rfl
      | some S =>
        simp only [finishBoundedSetup, Option.elim_some, SetupPlan.orderState, Bool.false_eq_true,
          ite_false, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
        apply congrArg (uniformBits S.tailWidth).bind
        funext tail
        apply congrArg ((uniformBits (S.plan.instructions.tapeWidth
          C.pairing (C.groupIndex I) (C.scalarTapeWidth I))).bind)
        funext tape
        have hview := nativeView_from_some (n := n) S x (List.ofFn tail) (List.ofFn tape) hf
        simp only [Function.comp_apply, encryptionState, dite_eq_left hf, Option.map_some,
          Option.elim_some, Option.getD_some] at hview ⊢
        exact congrArg (PMF.pure : def_bits n → BitLaw n) hview
    _ = _ := by
      rw [setupPrefix_law f hasRoot valid shape, PMF.bind_bind]
      rfl

end Obfuscation.FE1

end
