module

public import Obfuscation.Defs.OpenPower.Opening

/-!
Provenance: new-here — `def:local-variables`.

The formula inputs at a cell are the global bits of `X = (x, raw(B))`, the
XOR-aggregated wire coins at every permitted offset, and the individual bits
of every share's word `R_u` at the cell. The local wire bits use one bit per
share. A raw mask bit uses its designated share and is zero in all others.
There are `(1+b_M) n_trk(4ℓ_p+1) + A_m L_ω` possible local type-and-offset pairs,
independent of the share count. The raw-mask *variables* include a share
index. Their middle positions drop this index, so each raw type has one
formal position. Index zero is reserved for constants and global variables.
The Lean enumeration uses the offset ordinal, then the wire type, then the
unshifted mask types. The same local references select the same array bits.
-/

@[expose] public section

namespace Obfuscation.LocalVariables

open ExpGarbling OpenPower Routing

abbrev WireVariable (q ellP : ℕ) := Offset q × Fin (wireCoinCount q ellP)
abbrev RawVariable (q ellP W hS : ℕ) := Fin hS × Fin (maskTypeCount q ellP W)
abbrev LocalVariable (q ellP W hS : ℕ) := WireVariable q ellP ⊕ RawVariable q ellP W hS
abbrev Variable (q ellP W hS XLen : ℕ) := Fin XLen ⊕ LocalVariable q ellP W hS

abbrev wireVariableCount (q ellP : ℕ) : ℕ := (1 + bM q) * wireCoinCount q ellP

/-- The common reservation of one slot for each possible local type and offset. -/
abbrev JLoc (q ellP W : ℕ) : ℕ := wireVariableCount q ellP + maskTypeCount q ellP W

/-- The number of formula variables, including each individual share's mask bits. -/
abbrev variableCount (q ellP W hS XLen : ℕ) : ℕ :=
  XLen + (wireVariableCount q ellP + hS * maskTypeCount q ellP W)

/-- Movement code zero is the identity, followed by the `b_M` bit flips. -/
def offsetEquiv (q : ℕ) : Offset q ≃ Fin (1 + bM q) :=
  (finSuccEquiv (bM q)).symm.trans (finCongr (Nat.add_comm _ _))

def wireVariableEquiv (q ellP : ℕ) : WireVariable q ellP ≃ Fin (wireVariableCount q ellP) :=
  (Equiv.prodCongr (offsetEquiv q) (Equiv.refl _)).trans finProdFinEquiv

/-- View a formula's flat variable indices as global, wire, or designated-share mask inputs. -/
def variableEquiv (q ellP W hS XLen : ℕ) :
    Fin (variableCount q ellP W hS XLen) ≃ Variable q ellP W hS XLen :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) <|
    finSumFinEquiv.symm.trans (Equiv.sumCongr (wireVariableEquiv q ellP).symm finProdFinEquiv.symm)))

/-- A wire's type-and-offset ordinal, or a raw mask type at identity offset. -/
def localPosition {q ellP W hS : ℕ} : LocalVariable q ellP W hS → Fin (JLoc q ellP W)
  | .inl wire => finSumFinEquiv (.inl (wireVariableEquiv q ellP wire))
  | .inr raw => finSumFinEquiv (.inr raw.2)

/-- Middle entry position zero is for global input bits and constants. -/
def middlePosition {q ellP W hS XLen : ℕ} :
    Variable q ellP W hS XLen → Fin (JLoc q ellP W + 1)
  | .inl _ => 0
  | .inr entry => (localPosition entry).succ

/-- The physical type and movement for an eligible share's bit. -/
def shareRead {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0) (share : Fin hS) :
    LocalVariable q ellP W hS → Option (Fin P0 × Offset q)
  | .inl (offset, typ) => some (typ.castLE (Nat.le_trans (Nat.le_add_right _ _) fits), offset)
  | .inr (owner, typ) => if share = owner then some (maskSlot fits typ, none) else none

/-- Value of one share's contribution at the address selected by the public offset. -/
def localShareBit {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (share : Fin hS)
    (v : LocalVariable q ellP W hS) : Bool :=
  match shareRead fits share v with
  | none => false
  | some (typ, offset) =>
    let address := applyOffset offset site
    matrix share typ address.column address.row

/-- A wire bit XORs all its shares. A raw mask bit reads its one eligible share. -/
def localValue {q ellP W hS P0 : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) : LocalVariable q ellP W hS → Bool
  | .inl wire => (List.finRange hS).foldl
      (fun bit u => bit ^^ localShareBit fits matrix site u (.inl wire)) false
  | .inr raw => localShareBit fits matrix site raw.1 (.inr raw)

/-- All inputs to the cell formula in its flat indexing. -/
def assignment {q ellP W hS P0 XLen : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (X : def_bits XLen) :
    def_bits (variableCount q ellP W hS XLen) :=
  fun i => match variableEquiv q ellP W hS XLen i with
    | .inl global => X global
    | .inr entry => localValue fits matrix site entry

/-- The same assignment in the binary field used by the numerical encoding. -/
def fieldAssignment {q ellP W hS P0 XLen : ℕ}
    (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (X : def_bits XLen) :
    Fin (variableCount q ellP W hS XLen) → ZMod 2 :=
  fun i => if assignment fits matrix site X i then 1 else 0

end Obfuscation.LocalVariables

end
