module

public import Obfuscation.Lib.FE1.PaddedNativeParserColumns
public import Obfuscation.Lib.FE1.TerminalRootCoefficient
import Obfuscation.Lib.FE1.PublicWorkInputShares
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier's unary arithmetic and logarithm machines, and
mathlib's finite product and sum numbering laws.
Checks the public root-template dimensions and the arithmetic decoding of root columns and template ordinals.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower Sharing Turing.MultiTapeTM ComputableInPolyTime

/-- Grid log, scalar tape width, group scale, share index, formula bound, input width and grid side. -/
abbrev RootAdviceDimensions := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

abbrev rootAdviceDimensionsEncoding : RootAdviceDimensions ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))))

namespace RootAdviceDimensions

abbrev q (d : RootAdviceDimensions) := d.1
abbrev draw (d : RootAdviceDimensions) := d.2.1
abbrev group (d : RootAdviceDimensions) := d.2.2.1
abbrev shareIndex (d : RootAdviceDimensions) := d.2.2.2.1
abbrev formulaBound (d : RootAdviceDimensions) := d.2.2.2.2.1
abbrev messageWidth (d : RootAdviceDimensions) := d.2.2.2.2.2.1
abbrev side (d : RootAdviceDimensions) := d.2.2.2.2.2.2
abbrev shares (d : RootAdviceDimensions) := d.shareIndex + 1
abbrev padding (d : RootAdviceDimensions) := formulaPaddingIndex d.formulaBound
abbrev locals (d : RootAdviceDimensions) := JLoc d.q d.draw d.group
abbrev scalars (d : RootAdviceDimensions) := AM d.q d.draw
abbrev wordWidth (d : RootAdviceDimensions) := openedWidth d.draw d.group d.shares
abbrev inputWidth (d : RootAdviceDimensions) := d.messageWidth + NB d.draw
abbrev emitted (d : RootAdviceDimensions) := emittedTemplates d.q d.draw d.group d.shareIndex d.formulaBound
abbrev types (d : RootAdviceDimensions) := outputTypeCount d.q d.draw d.group d.shareIndex d.formulaBound
abbrev templates (d : RootAdviceDimensions) := templateCount d.q d.draw d.group d.shareIndex d.formulaBound
abbrev roots (d : RootAdviceDimensions) (arity : ℕ) := rootCount d.q d.draw d.group d.shareIndex d.formulaBound arity

end RootAdviceDimensions

def rootAdviceDimensions (C : Configuration) (shape : Shape) : RootAdviceDimensions :=
  let I := instanceOfShape shape
  (C.gridLog I, C.scalarTapeWidth I, C.groupW I, C.sharingIndex I,
    C.formulaBound I, I.messageWidth, C.matrixSide I)

theorem computable_rootAdviceDimensions (C : Configuration) :
    ComputableInPolyTime (rootAdviceDimensions C) shapeEncoding rootAdviceDimensionsEncoding :=
  (computable_gridLog C).prod ((computable_drawBits C).prod ((computable_groupW C).prod
    ((computable_sharingIndex C).prod ((computable_nativeFormulaBound C).prod
      ((id' (encIn := shapeEncoding)).snd'.fst'.prod (computable_matrixSide C))))))

theorem computable_rootAdviceShares :
    ComputableInPolyTime RootAdviceDimensions.shares rootAdviceDimensionsEncoding encUnary :=
  unary_add' (id' (encIn := rootAdviceDimensionsEncoding)).snd'.snd'.snd'.fst' (const 1)

theorem computable_rootAdvicePadding :
    ComputableInPolyTime RootAdviceDimensions.padding rootAdviceDimensionsEncoding encUnary :=
  unary_sub' (unary_mul' (const 2) (id' (encIn := rootAdviceDimensionsEncoding)).snd'.snd'.snd'.snd'.fst') (const 2)

theorem computable_rootAdviceScalars :
    ComputableInPolyTime RootAdviceDimensions.scalars rootAdviceDimensionsEncoding encUnary := by
  let d := id' (encIn := rootAdviceDimensionsEncoding)
  have tracks := unary_add' (const 1) (unary_mul' (const 4) (unary_mul' (const 2) d.fst'))
  have label := unary_add' (unary_mul' (const 2) d.snd'.fst') (const 1)
  exact unary_mul' tracks (unary_add' (unary_mul' (const 65) label) (const 1))

theorem computable_rootAdviceWireCoins :
    ComputableInPolyTime (fun d : RootAdviceDimensions => wireCoinCount d.q d.draw) rootAdviceDimensionsEncoding encUnary := by
  let d := id' (encIn := rootAdviceDimensionsEncoding)
  have tracks := unary_add' (const 1) (unary_mul' (const 4) (unary_mul' (const 2) d.fst'))
  exact unary_mul' tracks (unary_add' (unary_mul' (const 4) d.snd'.fst') (const 1))

theorem computable_rootAdviceMaskWidth :
    ComputableInPolyTime (fun d : RootAdviceDimensions => maskWidth d.draw d.group) rootAdviceDimensionsEncoding encUnary := by
  let d := id' (encIn := rootAdviceDimensionsEncoding)
  exact unary_add' (unary_add' (unary_mul' (const 2) d.snd'.fst')
    (unary_mul' (const 2) ((unary_pow 4).comp d.snd'.snd'.fst'))) (const 8)

theorem computable_rootAdviceWordWidth :
    ComputableInPolyTime RootAdviceDimensions.wordWidth rootAdviceDimensionsEncoding encUnary :=
  unary_add' computable_rootAdviceMaskWidth
    ((unary_clog_const 2).comp (unary_add' computable_rootAdviceShares (const 1)))

theorem computable_rootAdviceInputWidth :
    ComputableInPolyTime RootAdviceDimensions.inputWidth rootAdviceDimensionsEncoding encUnary := by
  let d := id' (encIn := rootAdviceDimensionsEncoding)
  have label := unary_add' (unary_mul' (const 2) d.snd'.fst') (const 1)
  have b := unary_mul' (const (6 * 32)) label
  exact unary_add' d.snd'.snd'.snd'.snd'.snd'.fst' (unary_mul' (unary_mul' (const 2) b) d.snd'.fst')

theorem computable_rootAdviceLocals :
    ComputableInPolyTime RootAdviceDimensions.locals rootAdviceDimensionsEncoding encUnary := by
  let d := id' (encIn := rootAdviceDimensionsEncoding)
  have offsets := unary_add' (const 1) (unary_mul' (const 2) d.fst')
  exact unary_add' (unary_mul' offsets computable_rootAdviceWireCoins)
    (unary_mul' computable_rootAdviceScalars computable_rootAdviceMaskWidth)

theorem computable_rootAdviceScalarCount :
    ComputableInPolyTime (fun d : RootAdviceDimensions => scalarCount d.padding) rootAdviceDimensionsEncoding encUnary :=
  unary_mul' (unary_add' computable_rootAdvicePadding (const 1)) (unary_add' computable_rootAdvicePadding (const 2))

theorem computable_rootAdviceInner :
    ComputableInPolyTime (fun d : RootAdviceDimensions => innerCount d.padding d.locals) rootAdviceDimensionsEncoding encUnary :=
  unary_mul' computable_rootAdviceScalarCount (unary_add' computable_rootAdviceLocals (const 1))

theorem computable_rootAdviceLeaves :
    ComputableInPolyTime (fun d : RootAdviceDimensions => connectorLeafCount d.padding d.shareIndex d.locals)
      rootAdviceDimensionsEncoding encUnary := by
  let d := id' (encIn := rootAdviceDimensionsEncoding)
  have mentioning := unary_sub' ((unary_pow 3).comp computable_rootAdviceShares)
    ((unary_pow 3).comp d.snd'.snd'.snd'.fst')
  exact unary_mul' computable_rootAdviceInner mentioning

theorem computable_rootAdviceVertices :
    ComputableInPolyTime (fun d : RootAdviceDimensions => scalarVertexCount d.padding d.shareIndex d.locals)
      rootAdviceDimensionsEncoding encUnary :=
  unary_add' (unary_mul' computable_rootAdviceInner ((unary_pow 3).comp computable_rootAdviceShares))
    (unary_mul' computable_rootAdviceShares computable_rootAdviceLeaves)

theorem computable_rootAdviceEmitted :
    ComputableInPolyTime RootAdviceDimensions.emitted rootAdviceDimensionsEncoding encUnary :=
  unary_mul' (unary_mul' computable_rootAdviceScalars computable_rootAdviceWordWidth)
    (unary_mul' computable_rootAdviceScalarCount computable_rootAdviceVertices)

theorem computable_rootAdviceTemplateCount :
    ComputableInPolyTime RootAdviceDimensions.templates rootAdviceDimensionsEncoding encUnary :=
  unary_add' computable_rootAdviceEmitted
    (unary_mul' computable_rootAdviceShares
      (unary_mul' computable_rootAdviceScalars computable_rootAdviceMaskWidth))

theorem computable_rootAdviceRootCount (arity : ℕ) :
    ComputableInPolyTime (fun d : RootAdviceDimensions => d.roots arity) rootAdviceDimensionsEncoding encUnary :=
  unary_mul' computable_rootAdviceTemplateCount (const (2 ^ (6 * arity)))

theorem computable_rootAdviceTypes :
    ComputableInPolyTime RootAdviceDimensions.types rootAdviceDimensionsEncoding encUnary := by
  have wire := computable_rootAdviceWireCoins
  have mask := unary_mul' computable_rootAdviceScalars computable_rootAdviceMaskWidth
  have encoded := unary_mul' computable_rootAdviceScalars computable_rootAdviceWordWidth
  have edges := unary_add' computable_rootAdviceLeaves (unary_sub' computable_rootAdviceLeaves (const 1))
  have masks := (unary_pow 2).comp (unary_add' computable_rootAdvicePadding (const 2))
  have slots := unary_add' masks (unary_mul' computable_rootAdviceScalarCount edges)
  exact unary_add' (unary_add' wire mask) (unary_mul' encoded slots)

def rootOrdinalPair (size ordinal : ℕ) : ℕ × ℕ := (ordinal / size, ordinal % size)

theorem computable_rootOrdinalPair {α : Type} {enc : α ↪ List Bool} {size ordinal : α → ℕ}
    (hs : ComputableInPolyTime size enc encUnary) (hi : ComputableInPolyTime ordinal enc encUnary) :
    ComputableInPolyTime (fun p => rootOrdinalPair (size p) (ordinal p)) enc (encProd encUnary encUnary) :=
  (unary_div' hi hs).prod (unary_mod' hi hs)

theorem rootOrdinalPair_prod {m n : ℕ} (p : Fin m × Fin n) :
    rootOrdinalPair n (finProdFinEquiv p).val = (p.1.val, p.2.val) := by
  have nPos := Nat.zero_lt_of_lt p.2.isLt
  simp only [rootOrdinalPair, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ nPos,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt p.2.isLt, Nat.zero_add]

abbrev RawRootColumn := (ℕ × ℕ) × ℕ
abbrev rawRootColumnEncoding : RawRootColumn ↪ List Bool := encProd (encProd encUnary encUnary) encUnary

def rawRootColumnAt (d : RootAdviceDimensions) (ordinal : ℕ) : RawRootColumn :=
  let outer := rootOrdinalPair (d.emitted + d.scalars) ordinal
  (rootOrdinalPair d.side outer.1, outer.2)

theorem computable_rawRootColumnAt :
    ComputableInPolyTime (fun p : RootAdviceDimensions × ℕ => rawRootColumnAt p.1 p.2)
      (encProd rootAdviceDimensionsEncoding encUnary) rawRootColumnEncoding := by
  have d := fst rootAdviceDimensionsEncoding encUnary
  have code := snd rootAdviceDimensionsEncoding encUnary
  have width := unary_add' (computable_rootAdviceEmitted.comp d) (computable_rootAdviceScalars.comp d)
  have outer := computable_rootOrdinalPair width code
  have grid := computable_rootOrdinalPair d.snd'.snd'.snd'.snd'.snd'.snd' outer.fst'
  exact grid.prod outer.snd'

theorem rawRootColumnAt_eq {q ell W h S X : ℕ} (column : RootColumnIndex q ell W h S) :
    rawRootColumnAt (q, ell, W, h, S, X, Routing.M q) (rootColumnOrdinal q ell W h S column).val =
      ((column.1.1.val, column.1.2.val), (finSumFinEquiv
        (column.2.map (emissionOrdinal q ell W h S) id)).val) := by
  let entry : Fin (emittedTemplates q ell W h S + AM q ell) :=
    finSumFinEquiv (column.2.map (emissionOrdinal q ell W h S) id)
  let value := (finProdFinEquiv (finProdFinEquiv column.1, entry)).val
  change (rootOrdinalPair (Routing.M q) (rootOrdinalPair (emittedTemplates q ell W h S + AM q ell) value).1,
    (rootOrdinalPair (emittedTemplates q ell W h S + AM q ell) value).2) = _
  dsimp only [value]
  rw [rootOrdinalPair_prod, rootOrdinalPair_prod]

abbrev RawRootEmission := ℕ × (ℕ × ℕ) × ℕ
abbrev rawRootEmissionEncoding : RawRootEmission ↪ List Bool :=
  encProd encUnary (encProd (encProd encUnary encUnary) encUnary)

def rawRootEmissionAt (d : RootAdviceDimensions) (ordinal : ℕ) : RawRootEmission :=
  let vertexCount := scalarVertexCount d.padding d.shareIndex d.locals
  let bitAddress := rootOrdinalPair (scalarCount d.padding * vertexCount) ordinal
  let scalarAddress := rootOrdinalPair vertexCount bitAddress.2
  (bitAddress.1, rootOrdinalPair (d.padding + 2) scalarAddress.1, scalarAddress.2)

theorem computable_rawRootEmissionAt :
    ComputableInPolyTime (fun p : RootAdviceDimensions × ℕ => rawRootEmissionAt p.1 p.2)
      (encProd rootAdviceDimensionsEncoding encUnary) rawRootEmissionEncoding := by
  have d := fst rootAdviceDimensionsEncoding encUnary
  have ordinal := snd rootAdviceDimensionsEncoding encUnary
  have vertex := computable_rootAdviceVertices.comp d
  have bit := computable_rootOrdinalPair (unary_mul' (computable_rootAdviceScalarCount.comp d) vertex) ordinal
  have scalar := computable_rootOrdinalPair vertex bit.snd'
  have position := computable_rootOrdinalPair (unary_add' (computable_rootAdvicePadding.comp d) (const 2)) scalar.fst'
  exact bit.fst'.prod (position.prod scalar.snd')

theorem rawRootEmissionAt_eq {q ell W h S X : ℕ} (emission : Emission q ell W h S) :
    rawRootEmissionAt (q, ell, W, h, S, X, Routing.M q) (emissionOrdinal q ell W h S emission).val =
      (emission.1.val, (emission.2.1.1.val, emission.2.1.2.val),
        (scalarVertexOrdinal (formulaPaddingIndex S) h (JLoc q ell W) emission.2.2).val) := by
  let vertex := scalarVertexOrdinal (formulaPaddingIndex S) h (JLoc q ell W) emission.2.2
  let position := finProdFinEquiv emission.2.1
  let address := finProdFinEquiv (position, vertex)
  let value := (finProdFinEquiv (emission.1, address)).val
  let count := scalarVertexCount (formulaPaddingIndex S) h (JLoc q ell W)
  let enclosing := scalarCount (formulaPaddingIndex S) * count
  change ((rootOrdinalPair enclosing value).1,
    rootOrdinalPair (formulaPaddingIndex S + 2) (rootOrdinalPair count (rootOrdinalPair enclosing value).2).1,
    (rootOrdinalPair count (rootOrdinalPair enclosing value).2).2) = _
  dsimp only [value, enclosing, count, address, position, scalarCount]
  rw [rootOrdinalPair_prod, rootOrdinalPair_prod, rootOrdinalPair_prod]

end Obfuscation.FE1.PublicWorkNetwork

end
