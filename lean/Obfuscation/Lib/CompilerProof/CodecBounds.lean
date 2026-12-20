module

public import Obfuscation.Lib.CompilerProof.SerializeCircuitTable
public import Obfuscation.Lib.CompilerProof.TableCodeCombinators
import Mathlib.Tactic.GCongr

public section

namespace Obfuscation.Compiler

private theorem polynomial_powers (M : ℕ) (h : 1 ≤ M) :
    1 ≤ M ^ 2 ∧ M ≤ M ^ 2 ∧ M ^ 2 ≤ M ^ 3 := by
  exact ⟨Nat.one_le_pow _ _ h, Nat.le_pow (by decide), Nat.pow_le_pow_right h (by decide)⟩

private theorem frame_pop_bound {w M : ℕ} (hw : w ≤ M) (h : 1 ≤ M) :
    (2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3) ≤ 64 * M ^ 2 := by
  obtain ⟨_, hb, _⟩ := polynomial_powers M h
  calc
    _ ≤ (2 * M + 1) * (3 * M + 9) + 1 + M * (6 * (M + 1) + 3) := by gcongr
    _ ≤ _ := by nlinarith

private theorem wire_pop_extra_bound {w wires M : ℕ} (hw : w ≤ M) (hWires : wires ≤ M) (h : 1 ≤ M) :
    wires * (12 * w + 9) ≤ 21 * M ^ 2 := by
  obtain ⟨_, hb, _⟩ := polynomial_powers M h
  calc
    _ ≤ M * (12 * M + 9) := by gcongr
    _ ≤ _ := by nlinarith

theorem gateCost_circuitStreams_le_polynomial {s n o M : ℕ}
    (hM : 3 ≤ M) (hCode : codeWordBound s n o ≤ M) :
    circuitGateCost (circuitStreams s n o) ≤ 128 * M ^ 2 := by
  let w := circuitStreamWidth s n o
  let c := codeWordBound s n o
  have hw : w ≤ M := max_le hM hCode
  have hc : c ≤ M := hCode
  have hW := frame_pop_bound hw (by omega)
  have hC := frame_pop_bound hc (by omega)
  have hb := gateCost_circuitStreams_le s n o
  change circuitGateCost (circuitStreams s n o) ≤ (2 * c + 1) * (3 * c + 9) + 1 +
    ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3)) at hb
  omega

theorem gateCost_decodeCircuitTable_le_polynomial {s n o M : ℕ}
    (hM : 3 ≤ M) (hWires : n + s ≤ M) (hOutputs : o ≤ M) (hCode : codeWordBound s n o ≤ M) :
    circuitGateCost (decodeCircuitTable s n o) ≤ 576 * M ^ 3 := by
  let w := circuitStreamWidth s n o
  let c := codeWordBound s n o
  have hw : w ≤ M := max_le hM hCode
  have hpos : 1 ≤ M := by omega
  obtain ⟨hOne, hSq, hCube⟩ := polynomial_powers M hpos
  have hw' := hw.trans hSq
  have hs : s ≤ M := by omega
  have hFrame := frame_pop_bound hw hpos
  have hOuter := frame_pop_bound hCode hpos
  have hWireExtra := wire_pop_extra_bound hw hWires hpos
  have hWire : (2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3) +
      (n + s) * (12 * w + 9) ≤ 85 * M ^ 2 := by omega
  have hGate : circuitGateCost (popGate w (n + s)) ≤ 320 * M ^ 2 := by
    have h := gateCost_popGate_le w (n + s)
    omega
  have hGate' : s * circuitGateCost (popGate w (n + s)) ≤ 320 * M ^ 3 := calc
    _ ≤ M * (320 * M ^ 2) := Nat.mul_le_mul hs hGate
    _ = _ := by ring
  have hWire' : o * ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3) +
      (n + s) * (12 * w + 9)) ≤ 85 * M ^ 3 := calc
    _ ≤ M * (85 * M ^ 2) := Nat.mul_le_mul hOutputs hWire
    _ = _ := by ring
  have hb := gateCost_decodeCircuitTable_le s n o
  change circuitGateCost (decodeCircuitTable s n o) ≤
    ((2 * c + 1) * (3 * c + 9) + 1 + ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3))) +
      s * circuitGateCost (popGate w (n + s)) +
      o * ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3) +
        (n + s) * (12 * w + 9)) at hb
  change (2 * c + 1) * (3 * c + 9) + 1 + c * (6 * (c + 1) + 3) ≤ 64 * M ^ 2 at hOuter
  omega

theorem gateCost_decodeCountedCircuitTable_le_polynomial {s n o M : ℕ}
    (hM : 3 ≤ M) (hWires : n + s ≤ M) (hOutputs : o ≤ M) (hCode : codeWordBound s n o ≤ M) :
    circuitGateCost (decodeCountedCircuitTable s n o) ≤ 1024 * M ^ 3 := by
  let w := circuitStreamWidth s n o
  have hpos : 1 ≤ M := by omega
  obtain ⟨hOne, hSq, hCube⟩ := polynomial_powers M hpos
  have hw : w ≤ M := max_le hM hCode
  have hs : s ≤ M := by omega
  have hF : s * ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3)) ≤ 64 * M ^ 3 := calc
    _ ≤ M * (64 * M ^ 2) := Nat.mul_le_mul hs (frame_pop_bound hw hpos)
    _ = _ := by ring
  have hStream := gateCost_circuitStreams_le_polynomial hM hCode
  have hTable := gateCost_decodeCircuitTable_le_polynomial hM hWires hOutputs hCode
  have hMain := gateCost_decodeCountedCircuitTable_le s n o
  change circuitGateCost (decodeCountedCircuitTable s n o) ≤
    circuitGateCost (decodeCircuitTable s n o) + circuitGateCost (circuitStreams s n o) +
      s * ((2 * w + 1) * (3 * w + 9) + 1 + w * (6 * (w + 1) + 3)) + 9 * (s + 1) at hMain
  omega

theorem gateCost_evaluatePaddedCode_le_polynomial {s n o M : ℕ}
    (hM : 3 ≤ M) (hWires : n + s ≤ M) (hOutputs : o ≤ M) (hCode : codeWordBound s n o ≤ M) :
    circuitGateCost (evaluatePaddedCode s n o) ≤ 768 * M ^ 3 := by
  have hpos : 1 ≤ M := by omega
  obtain ⟨_, hSq, hCube⟩ := polynomial_powers M hpos
  have hs : s ≤ M := by omega
  have hGate : s * (12 * (n + s) + 66) ≤ 78 * M ^ 2 := calc
    _ ≤ M * (12 * M + 66) := by gcongr
    _ ≤ _ := by nlinarith
  have hOut : o * (6 * (n + s) + 3) ≤ 9 * M ^ 2 := calc
    _ ≤ M * (6 * M + 3) := by gcongr
    _ ≤ _ := by nlinarith
  have hTable := gateCost_decodeCircuitTable_le_polynomial hM hWires hOutputs hCode
  have hMain := gateCost_evaluatePaddedCode_le s n o
  omega

theorem gateCost_serializeCountedCircuitTable_le_polynomial {s n o M : ℕ}
    (hM : 3 ≤ M) (hWires : n + s ≤ M) (hOutputs : o ≤ M) (hCode : codeWordBound s n o ≤ M) :
    circuitGateCost (serializeCountedCircuitTable s n o) ≤ 2048 * M ^ 3 := by
  let c := codeWordBound s n o
  have hc : c ≤ M := hCode
  have hs : s ≤ M := by omega
  have hpos : 1 ≤ M := by omega
  obtain ⟨hOne, hSq, hCube⟩ := polynomial_powers M hpos
  apply (gateCost_serializeCountedCircuitTable_le s n o).trans
  calc
    _ ≤ encodeGateRowsCost M M M + (2 * M + 1) +
        M * (wireTokenCost M M + appendWordCost M) + frameWordCost M M +
        appendWordCost M + (2 * M + 1) * (6 * M + 12) := by
      change encodeGateRowsCost s (n + s) c + (2 * c + 1) +
        o * (wireTokenCost (n + s) c + appendWordCost c) + frameWordCost c c +
        appendWordCost c + (2 * c + 1) * (6 * c + 12) ≤ _
      unfold encodeGateRowsCost gateTokenCost wireTokenCost appendWordCost frameWordCost
      gcongr
    _ ≤ _ := by
      unfold encodeGateRowsCost gateTokenCost wireTokenCost appendWordCost frameWordCost
      nlinarith only [hOne, hSq, hCube, hpos]

theorem countedTableWidth_le_polynomial {n s o M : ℕ}
    (hM : 1 ≤ M) (hWires : n + s ≤ M) (hOutputs : o ≤ M) :
    countedTableWidth n s o ≤ 8 * M ^ 2 := by
  have hs : s ≤ M := by omega
  obtain ⟨hOne, hSq, _⟩ := polynomial_powers M hM
  change s * (3 + ((n + s) + (n + s))) + o * (n + s) + (s + 1) ≤ _
  calc
    _ ≤ M * (3 + (M + M)) + M * M + (M + 1) := by gcongr
    _ ≤ _ := by nlinarith only [hOne, hSq]

private theorem routeCircuitTableCharge_le_polynomial {u v t o M : ℕ}
    (hM : 1 ≤ M) (hu : u ≤ M) (hv : v ≤ M) (ht : t ≤ M) (ho : o ≤ M) :
    u * v + (3 * (t * (circuitTableGateWidth u + 2 * (v * (6 * u + 3)))) +
      3 * (o * (v * (6 * u + 3))) + 1) ≤ 98 * M ^ 3 := by
  obtain ⟨hOne, hSq, hCube⟩ := polynomial_powers M hM
  change u * v + (3 * (t * ((3 + (u + u)) + 2 * (v * (6 * u + 3)))) +
    3 * (o * (v * (6 * u + 3))) + 1) ≤ _
  calc
    _ ≤ M * M + (3 * (M * ((3 + (M + M)) + 2 * (M * (6 * M + 3)))) +
      3 * (M * (M * (6 * M + 3))) + 1) := by gcongr
    _ ≤ _ := by nlinarith only [hOne, hSq, hCube]

theorem gateCost_routeCircuitTable_le_polynomial {n s o m t M : ℕ}
    (hM : 1 ≤ M) (hSource : n + s ≤ M) (hTarget : m + t ≤ M) (hOutputs : o ≤ M) :
    circuitGateCost (routeCircuitTable n s o m t) ≤ 98 * M ^ 3 := by
  apply (gateCost_routeCircuitTable_le _ _ _ _ _).trans
  exact (Nat.le_add_left _ _).trans
    (routeCircuitTableCharge_le_polynomial hM hSource hTarget (by omega) hOutputs)

theorem gateCost_resizeCircuitTable_le_polynomial {n s o t M : ℕ}
    (hM : 1 ≤ M) (hSource : n + s ≤ M) (hTarget : n + t ≤ M) (hOutputs : o ≤ M) :
    circuitGateCost (resizeCircuitTable n s o t) ≤ 98 * M ^ 3 :=
  (gateCost_resizeCircuitTable_le _ _ _ _).trans
    (routeCircuitTableCharge_le_polynomial hM hSource hTarget (by omega) hOutputs)

theorem gateCost_mapInputsCircuitTable_le_polynomial {n s o m M : ℕ} (f : Fin n → Fin m)
    (hM : 1 ≤ M) (hSource : n + s ≤ M) (hTarget : m + s ≤ M) (hOutputs : o ≤ M) :
    circuitGateCost (mapInputsCircuitTable n s o m f) ≤ 98 * M ^ 3 :=
  (gateCost_mapInputsCircuitTable_le _ _ _ _ f).trans
    (routeCircuitTableCharge_le_polynomial hM hSource hTarget (by omega) hOutputs)

end Obfuscation.Compiler

end
