module

public import Obfuscation.Lib.FE1.TerminalQuadCircuit
public import Obfuscation.Lib.FE1.TerminalRowClasses
public import Obfuscation.Lib.FE1.TerminalTapeCodec

/-!
Outside Lean: Mathlib's `BitVec.toNat_ofNat`, `Prod.ext_iff` and
`finProdFinEquiv_apply_val`; cslib-frontier's fixed-width block equivalence.
Checks the live shape guards and the fair-tape block reader, including
agreement with the terminal codec on the native quadratic suffix.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {α : Type} {n : ℕ} {src : α → def_bits n}

/-- Compare a live finite ordinal to a fixed one through its binary encoding. -/
theorem terminalFinEq_computes {m w cost : ℕ} {a : α → Fin m}
    (fits : m ≤ 2 ^ w)
    (read : QuadComputes src (fun x => pairingNatWord w (a x).val) cost)
    (b : Fin m) :
    QuadComputes src (fun x (_ : Fin 1) => decide (a x = b)) (cost + (2 * w + 1)) := by
  refine (terminalWordEqConst_computes read (BitVec.ofNat w b.val)).eq_output fun x => ?_
  funext i
  simp only [quadEquivBitVec_natWord, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((a x).isLt.trans_le fits), Nat.mod_eq_of_lt (b.isLt.trans_le fits), Fin.val_inj]

/-- Guard the dispatcher by comparing its three independently encoded dimensions. -/
theorem terminalQuadShapeGuard_computes {U V Q a b c uCost vCost qCost : ℕ}
    (live : α → TerminalQuadShape U V Q) (shape : TerminalQuadShape U V Q)
    (hu : U + 1 ≤ 2 ^ a) (hv : V + 1 ≤ 2 ^ b) (hq : Q + 1 ≤ 2 ^ c)
    (readU : QuadComputes src (fun x => pairingNatWord a (live x).left) uCost)
    (readV : QuadComputes src (fun x => pairingNatWord b (live x).right) vCost)
    (readQ : QuadComputes src (fun x => pairingNatWord c (live x).keys) qCost) :
    QuadComputes src (fun x (_ : Fin 1) => decide (live x = shape))
      (uCost + vCost + qCost + 2 * (a + b + c) + 11) := by
  have hU := terminalFinEq_computes hu readU shape.1
  have hV := terminalFinEq_computes hv readV shape.2.1
  have hQ := terminalFinEq_computes hq readQ shape.2.2
  refine (hU.mux (hV.mux hQ QuadComputes.zero) QuadComputes.zero |>.eq_output fun x => ?_).budget (by omega)
  by_cases h₁ : (live x).1 = shape.1 <;>
    by_cases h₂ : (live x).2.1 = shape.2.1 <;>
    by_cases h₃ : (live x).2.2 = shape.2.2 <;>
    simp [Prod.ext_iff, h₁, h₂, h₃]

/-- Read a consecutive bit word at an offset, with zeros after the end of the tape. -/
def terminalReadWordAt {capacity : ℕ} (tape : def_bits capacity) (offset width : ℕ) : def_bits width :=
  fun bit => if h : offset + bit.val < capacity then tape ⟨offset + bit.val, h⟩ else false

/-- A fixed range from a computed word costs only wiring. -/
theorem terminalReadWordAt_fixed_computes {capacity width tapeCost : ℕ}
    {tape : α → def_bits capacity} (read : QuadComputes src tape tapeCost) (offset : ℕ) :
    QuadComputes src (fun x => terminalReadWordAt (tape x) offset width) tapeCost := by
  let wires (i : Fin width) : Fin (capacity + 1) :=
    if h : offset + i.val < capacity
    then Fin.castAdd 1 ⟨offset + i.val, h⟩ else Fin.natAdd capacity 0
  refine ((read.append (QuadComputes.zero (w := 1))).select wires |>.eq_output fun x => ?_).budget (by omega)
  funext i
  by_cases h : offset + i.val < capacity
  · simp only [terminalReadWordAt, wires, dite_eq_left h, bitsAppend, Fin.append_left]
  · simp only [terminalReadWordAt, wires, dite_eq_right h, bitsAppend, Fin.append_right]

/-- A live starting offset chooses amongst all bounded ranges with fixed wiring. -/
theorem terminalReadWordAt_computes {capacity width tapeCost guardCost : ℕ}
    {tape : α → def_bits capacity} {start : α → Fin (capacity + 1)}
    (read : QuadComputes src tape tapeCost)
    (guard : ∀ i, QuadComputes src (fun x (_ : Fin 1) => decide (start x = i)) guardCost)
    (shift : ℕ) :
    QuadComputes src (fun x => terminalReadWordAt (tape x) ((start x).val + shift) width)
      ((capacity + 1) * (guardCost + tapeCost + 4 * width)) := by
  simpa only [Fintype.card_fin] using terminalShape_computes start
    (fun i x => terminalReadWordAt (tape x) (i.val + shift) width) guard
    (fun i => terminalReadWordAt_fixed_computes read (i.val + shift))

/-- The quadratic fair-word blocks share the native sum/product slot ordering. -/
def terminalQuadRawAt {u v capacity : ℕ} (tape : def_bits capacity)
    (start w : ℕ) (slot : QuadSimulatorSlot u v) : def_bits w :=
  terminalReadWordAt tape (start + (terminalQuadSlotOrdinal u v slot).val * w) w

/-- Compile every native quadratic tape slot from the same bounded live starting offset. -/
theorem terminalQuadRawAt_computes {u v capacity w tapeCost guardCost : ℕ}
    {tape : α → def_bits capacity} {start : α → Fin (capacity + 1)}
    (read : QuadComputes src tape tapeCost)
    (guard : ∀ i, QuadComputes src (fun x (_ : Fin 1) => decide (start x = i)) guardCost)
    (slot : QuadSimulatorSlot u v) :
    QuadComputes src (fun x => terminalQuadRawAt (tape x) (start x).val w slot)
      ((capacity + 1) * (guardCost + tapeCost + 4 * w)) :=
  terminalReadWordAt_computes read guard ((terminalQuadSlotOrdinal u v slot).val * w)

/-- Cutting out a fitting quadratic tape block reads the exact codec's slot functions. -/
theorem terminalQuadRawAt_eq_codec {u v capacity w start : ℕ} (tape : def_bits capacity)
    (fits : start + (9 + 9 * (u + v)) * w ≤ capacity)
    (slot : QuadSimulatorSlot u v) :
    terminalQuadRawAt tape start w slot =
      (TerminalTapeCodec.uniformBlocks (terminalQuadSlotOrdinal u v)).read
        (fun (i : Fin ((9 + 9 * (u + v)) * w)) => tape ⟨start + i.val, by omega⟩) slot := by
  funext j
  let pos := finProdFinEquiv (terminalQuadSlotOrdinal u v slot, j)
  have pos_eq : pos.val = (terminalQuadSlotOrdinal u v slot).val * w + j.val := by
    change (finProdFinEquiv (terminalQuadSlotOrdinal u v slot, j)).val = _
    simp only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  have h : start + (terminalQuadSlotOrdinal u v slot).val * w + j.val < capacity := by
    have hpos := pos.isLt
    rw [pos_eq] at hpos
    omega
  simp only [terminalQuadRawAt, terminalReadWordAt, TerminalTapeCodec.uniformBlocks, Equiv.trans_apply,
    Equiv.arrowCongr_apply, Equiv.symm_symm, BitString.blocksEquiv_apply]
  rw [dite_eq_left h]
  apply congrArg tape
  apply Fin.ext
  change start + (terminalQuadSlotOrdinal u v slot).val * w + j.val = start + pos.val
  rw [pos_eq, Nat.add_assoc]

end Obfuscation.FE1

end
