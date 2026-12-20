module

public import Obfuscation.Defs.Theorem.MainConstruction
public import Obfuscation.Lib.CompilerProof.UniformCompiler
public import Obfuscation.Lib.CompilerProof.UniformMetadata

/-!
Outside Lean: Mathlib.Algebra.Polynomial.Eval.Defs (Polynomial.eval_C, eval_X, eval_mul, eval_add, eval_pow).
This proves the implementation conjunct of Theorem 1 from the uniform and concrete compiler bounds.
-/

@[expose] public section

namespace Obfuscation.Theorem.MainProof

theorem implementsIO_of_compiler (compiler : Statements.thm_compiler)
    (universal : UnivUniform paddedUniversal) (C : MainConstruction) (delta : ℝ)
    (resources : Statements.CompilerResources C.scale delta C.fe C.generator)
    (feUniform : FEUniform C.fe) (genUniform : GenUniform C.generator) :
    ImplementsIO C.obfuscator := by
  refine ⟨⟨Compiler.computable_compiler_output C.scale delta C.fe C.generator resources
      feUniform genUniform universal,
    Compiler.computable_compiler_metadata C.scale C.fe C.generator resources.2.1
      feUniform genUniform⟩, ?_, ?_⟩
  · refine ⟨Polynomial.C 2 *
      (Polynomial.C 2 * Polynomial.X + Polynomial.C (C.scale.width 0 0 0 0)) ^
        C.scale.workExponent, ?_⟩
    rintro lambda s n o _ positive ⟨circuit⟩
    have ports := (ports_le_circuitSize circuit.val).trans circuit.property
    have width : C.scale.width lambda n s o ≤ 2 * (lambda + s) + C.scale.width 0 0 0 0 := by
      unfold CompilerScale.width
      omega
    have coins := (compiler C.scale delta C.fe C.generator resources lambda s n o positive).2.2.1.2
    change C.scale.width lambda n s o ^ C.scale.workExponent +
      (C.obfuscator lambda s n o).coins ≤ _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    rw [Nat.two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left width _) (coins.trans (Nat.pow_le_pow_left width _))
  · intro lambda s n o _ positive
    exact (compiler C.scale delta C.fe C.generator resources lambda s n o positive).2.1

end Obfuscation.Theorem.MainProof

end
