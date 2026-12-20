module

public import Obfuscation.Statements.lem_canonical_description
public import Obfuscation.Proofs.lem_prg_lfn
public import Obfuscation.Lib.SPRG.ProbeUniform
public import CslibFrontier.Foundations.Data.List.ListsUpTo

/-!
Outside Lean: `CslibFrontier.Foundations.Data.List.ListsUpTo` (`List.mem_listsUpTo`,
`List.length_listsUpTo_le`), `Mathlib.Data.Finset.Card` (`Finset.card_le_card`,
`List.toFinset_card_le`), and `Mathlib.Data.Finset.Sort` (`Finset.mem_sort`,
`Finset.length_sort`). `CslibFrontier.Foundations.Data.BitString.EssentialVars`
supplies `mem_essVars_iff` and `eq_of_agree_on_essVars`.

The finite clauses use the canonical probing circuit and its all-seed evaluation
theorem. `Obfuscation.Lib.SPRG.ProbeUniform` supplies the uniform machine and
its agreement with the finite probing definition, with the outside declarations
named there.
-/

@[expose] public section

namespace Obfuscation.Theorem

open Cslib

private theorem probeCount (n d : ℕ) : (prgProbeSets n d).card ≤ (n + 1) ^ d := by
  let words := (List.finRange n).listsUpTo d
  have hsub : prgProbeSets n d ⊆ (words.map List.toFinset).toFinset := by
    intro S hS
    simp only [List.mem_toFinset, List.mem_map]
    refine ⟨S.sort, ?_, ?_⟩
    · apply List.mem_listsUpTo.mpr
      rw [Finset.length_sort]
      exact ⟨(mem_prgProbeSets_iff S).mp hS, fun a _ => by simp⟩
    · ext a
      simp
  calc (prgProbeSets n d).card ≤ (words.map List.toFinset).toFinset.card := Finset.card_le_card hsub
    _ ≤ (words.map List.toFinset).length := List.toFinset_card_le _
    _ = words.length := List.length_map _
    _ ≤ (n + 1) ^ d := by simpa [words] using (List.finRange n).length_listsUpTo_le d

private theorem essentialTable {n d : ℕ} (f : def_bits n → Bool) {S : Finset (Fin n)}
    (hCard : S.card ≤ d)
    (hLocal : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    (BitString.essVars f).card ≤ d ∧
    ∃! table : (↑(BitString.essVars f) → Bool) → Bool,
      ∀ seed, table (fun i => seed i.val) = f seed := by
  have hSub : BitString.essVars f ⊆ S := by
    intro i hi
    obtain ⟨x, hx⟩ := (BitString.mem_essVars_iff f i).1 hi
    by_contra hOutside
    exact hx (hLocal _ _ fun a ha =>
      (Function.update_of_ne (ne_of_mem_of_not_mem ha hOutside) _ _).symm)
  let extend (bits : ↑(BitString.essVars f) → Bool) : def_bits n :=
    fun i => if hi : i ∈ BitString.essVars f then bits ⟨i, hi⟩ else false
  refine ⟨(Finset.card_le_card hSub).trans hCard, fun bits => f (extend bits), ?_, ?_⟩
  · intro seed
    exact BitString.eq_of_agree_on_essVars f fun i hi => by simp only [extend, dite_eq_left hi]
  · intro table hTable
    funext bits
    have hRestriction : (fun i : ↑(BitString.essVars f) => extend bits i.val) = bits := by
      funext i
      simp only [extend, dite_eq_left i.property]
    simpa only [hRestriction] using hTable (extend bits)

private theorem prgProbedRow_congr {n out otherOut width otherWidth d : ℕ} (hn : 0 < n)
    {E : def_circuit (width + n) out} {I : def_bits width}
    {E' : def_circuit (otherWidth + n) otherOut} {I' : def_bits otherWidth}
    (j : Fin out) (j' : Fin otherOut)
    (heval : ∀ seed, localPRGEval E I seed j = localPRGEval E' I' seed j') :
    BitString.block (k := localBlockLength n d) (prgProbedDescription (d := d) hn E I) j =
      BitString.block (k := localBlockLength n d) (prgProbedDescription (d := d) hn E' I') j' := by
  have hAddresses : prgAddressList E d j I = prgAddressList E' d j' I' := by
    unfold prgAddressList
    congr 2
    simp only [prgProbeAddresses, heval]
  unfold prgProbedDescription localDescEncode localBlockLength
  rw [congrFun (BitString.block_blocksEquiv_symm _) j,
    congrFun (BitString.block_blocksEquiv_symm _) j']
  simp only [hAddresses, heval]

end Obfuscation.Theorem

namespace Obfuscation

theorem lem_canonical_description : Statements.lem_canonical_description := by
  intro d hd
  refine ⟨SPRG.canonicalDescriptionUniform d, ?_, ?_⟩
  · intro n _
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Theorem.probeCount n d)) _
  · intro n out width hn E
    refine ⟨prgProbeCircuit hn hd E le_rfl, ?_⟩
    intro I hlocal
    refine ⟨?_, prgProbed_eval hn E I hlocal, fun _ _ j j' heval =>
      Theorem.prgProbedRow_congr hn j j' heval⟩
    intro j
    obtain ⟨_, hCard, hLocal⟩ := hlocal j
    exact ⟨prgProbeAddresses_eq_essVars E I j hlocal,
      Theorem.essentialTable (fun seed => localPRGEval E I seed j) hCard hLocal⟩

end Obfuscation

end
