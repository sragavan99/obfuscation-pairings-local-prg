module

public import Obfuscation.Defs.Routing.Compiler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
Outside Lean: cslib-frontier's multi-tape `Complexity.PolyTime.Nat` and its
`.Div`, `.Log`, `.Binary` and `.BinaryDiv` modules (`unary_add'`, `unary_mul'`,
`unary_sub'`, `unary_div'`, `unary_mod'`, `unary_log_const`, `binary_two_pow`,
`binary_add'`, `binary_mul'`, `binary_sub'`, `binary_div'`, `binary_xor'`),
`Internal.PolyTimeNatFrontends` (`unary_to_binary`, `binary_testBit`),
`Internal.EqualityPrimitives` (`decide_eq'`, `beq`) and
`Internal.PolyTimePrimitives` (`ite`, `ite_decide`). Lean's arithmetic facts
include `Nat.log_pow`, `Nat.mul_add_div` and `Nat.mod_eq_of_lt`.

Converts unary side length and vertex numbers to machine data and certifies the
arithmetic used in the block keys and incident records.
-/

@[expose] public section

namespace Obfuscation.Routing.NetworkTime

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Address width and number of sites. Both are available in unary. -/
abbrev Dimensions := ℕ × ℕ

abbrev encDimensions : Dimensions ↪ List Bool := encProd encUnary encUnary

def addressBits (side : ℕ) : ℕ := 2 * Nat.log 2 side

theorem addressBits_polyTime : ComputableInPolyTime addressBits encUnary encUnary :=
  unary_mul' (const 2) (unary_log_const 2)

theorem addressBits_eq (q : ℕ) : addressBits (M q) = bM q := by
  simp [addressBits, Nat.log_pow (by decide : 1 < 2)]

def dimensions (side : ℕ) : Dimensions := (addressBits side, side * side)

theorem dimensions_polyTime : ComputableInPolyTime dimensions encUnary encDimensions :=
  addressBits_polyTime.prod (unary_mul' id' id')

theorem dimensions_eq (q : ℕ) : dimensions (M q) = (bM q, siteCount q) := by
  rw [dimensions, addressBits_eq, siteCount_eq]

/-- A track's block kind (incoming, computation or outgoing), level and port. -/
abbrev TrackData := ℕ × ℕ × ℕ

abbrev encTrackData : TrackData ↪ List Bool := encProd encUnary (encProd encUnary encUnary)

abbrev Vertex := TrackData × ℕ

abbrev encVertex : Vertex ↪ List Bool := encProd encTrackData encNat

abbrev VertexInput := Dimensions × Vertex

abbrev encVertexInput : VertexInput ↪ List Bool := encProd encDimensions encVertex

def trackData {q : ℕ} : Track q → TrackData
  | .computation => (1, 0, 0)
  | .outgoing r a => (2, r.val, a.val)
  | .incoming r a => (0, r.val, a.val)

def vertexData {q : ℕ} (v : Position q) : Vertex := (trackData v.track, v.site.val)

def trackNumber (t : TrackData) : ℕ :=
  if t.1 = 1 then 0 else 4 * t.2.1 + t.2.2 + (if t.1 = 2 then 1 else 3)

theorem trackNumber_polyTime : ComputableInPolyTime trackNumber encTrackData encUnary := by
  let kind := fst encUnary (encProd encUnary encUnary)
  let fields := snd encUnary (encProd encUnary encUnary)
  exact ite_decide (decide_eq' kind (const 1)) (const 0)
    (unary_add' (unary_add' (unary_mul' (const 4) fields.fst') fields.snd')
      (ite_decide (decide_eq' kind (const 2)) (const 1) (const 3)))

theorem trackNumber_data {q : ℕ} (t : Track q) : trackNumber (trackData t) = t.number.val := by
  cases t <;> simp [trackNumber, trackData, Track.number, Nat.add_comm, Nat.add_left_comm]

def vertexNumber (sites : ℕ) (v : Vertex) : ℕ := trackNumber v.1 * sites + v.2

theorem vertexNumber_polyTime :
    ComputableInPolyTime (fun p : ℕ × Vertex => vertexNumber p.1 p.2)
      (encProd encUnary encVertex) encNat := by
  let vertex := snd encUnary encVertex
  exact binary_add' (binary_mul' (unary_to_binary.comp (trackNumber_polyTime.comp vertex.fst'))
                       (unary_to_binary.comp (fst encUnary encVertex)))
    vertex.snd'

theorem vertexNumber_data {q : ℕ} (v : Position q) :
    vertexNumber (siteCount q) (vertexData v) = v.number.val := by
  unfold vertexNumber vertexData Position.number
  rw [trackNumber_data]

def trackOfNumber (t : ℕ) : TrackData :=
  if t = 0 then (1, 0, 0) else
    (if (t - 1) % 4 < 2 then 2 else 0, (t - 1) / 4, (t - 1) % 2)

theorem trackOfNumber_polyTime : ComputableInPolyTime trackOfNumber encUnary encTrackData := by
  let index := unary_sub' id' (const 1)
  let kind := ite_decide (encB := encUnary)
    (unary_lt' (unary_mod' index (const 4)) (const 2)) (const 2) (const 0)
  exact ite_decide (decide_eq' id' (const 0)) (const (1, 0, 0))
    (kind.prod ((unary_div' index (const 4)).prod (unary_mod' index (const 2))))

theorem trackOfNumber_data {q : ℕ} (t : Track q) : trackOfNumber t.number.val = trackData t := by
  have eq (i : Fin (D q)) : trackOfNumber i.val = trackData (Track.ofNumber i) := by
    unfold trackOfNumber Track.ofNumber
    by_cases h : i.val = 0
    · simp [h, trackData]
    · by_cases hk : (i.val - 1) % 4 < 2 <;> simp [h, hk, trackData]
  rw [eq, Track.ofNumber_number]

def vertexOfNumber (sites number : ℕ) : Vertex :=
  (trackOfNumber (number / sites), number % sites)

theorem vertexOfNumber_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => vertexOfNumber p.1 p.2)
      (encProd encUnary encUnary) encVertex := by
  let sites := fst encUnary encUnary
  let number := snd encUnary encUnary
  exact (trackOfNumber_polyTime.comp (unary_div' number sites)).prod
    (unary_to_binary.comp (unary_mod' number sites))

theorem vertexOfNumber_data {q : ℕ} (v : Position q) :
    vertexOfNumber (siteCount q) v.number.val = vertexData v := by
  have h : 0 < siteCount q := Nat.two_pow_pos _
  have hy := v.site.isLt
  simp [vertexOfNumber, vertexData, Position.number, Nat.mul_comm v.track.number.val,
    Nat.mul_add_div h, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy, trackOfNumber_data]

theorem blockLow_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => blockLow p.1 p.2)
      (encProd encUnary encNat) encNat := by
  let power := binary_two_pow.comp (fst encUnary encNat)
  exact binary_mul' (binary_div' (snd encUnary encNat) power) power

theorem blockHigh_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => blockHigh p.1 p.2)
      (encProd encUnary encNat) encNat :=
  binary_add' blockLow_polyTime
    (binary_sub' (binary_two_pow.comp (fst encUnary encNat)) (const 1))

def flipAddress (r y : ℕ) : ℕ := y ^^^ 2 ^ r

theorem flipAddress_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => flipAddress p.1 p.2)
      (encProd encUnary encNat) encNat :=
  binary_xor' (snd encUnary encNat) (binary_two_pow.comp (fst encUnary encNat))

def pairAddress (r : ℕ) (upper : Bool) (y : ℕ) : ℕ :=
  if y.testBit r == upper then y else flipAddress r y

theorem pairAddress_polyTime :
    ComputableInPolyTime (fun p : ℕ × Bool × ℕ => pairAddress p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBool encNat)) encNat := by
  let level := fst encUnary (encProd encBool encNat)
  let payload := snd encUnary (encProd encBool encNat)
  exact ComputableInPolyTime.ite (beq (binary_testBit payload.snd' level) payload.fst')
    payload.snd' (flipAddress_polyTime.comp (level.prod payload.snd'))

theorem pairAddress_data {q : ℕ} (r : Fin (bM q)) (upper : Bool) (y : Site q) :
    pairAddress r.val upper y.val = (pairSite r upper y).val := by
  simp only [pairAddress, pairSite, flipAddress]
  split <;> rfl

end Obfuscation.Routing.NetworkTime

end
