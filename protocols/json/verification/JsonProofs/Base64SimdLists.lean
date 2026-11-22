module

public import JsonProtoSpec.Base64
public import SimdSpec.Lanes
import all JsonProtoSpec.Base64

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

open SimdSpec

/-- The unsigned octet values of the SIMD block in input order. -/
def lanesNats (bytes : Lanes n) : List Nat :=
  bytes.toList.map BitVec.toNat

/-- The octet value at a lane position. -/
def laneNat (bytes : Lanes n) (index : Nat) : Nat :=
  (bytes.getD index 0).toNat

/-- Read a group of consecutive lanes in increasing position order. -/
def groupNats (bytes : Lanes n) (width group : Nat) : List Nat :=
  (List.range' (width * group) width).map (laneNat bytes)

private theorem lanesNats_as_range (bytes : Lanes n) :
    lanesNats bytes = (List.range n).map (laneNat bytes) := by
  apply List.ext_getElem (by simp [lanesNats])
  intro i hi _
  have bound : i < n := by simpa [lanesNats] using hi
  simp only [lanesNats, List.getElem_map, Vector.getElem_toList, List.getElem_range, laneNat,
    Vector.getD, _root_.Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
    Vector.getD_getElem?, dite_eq_left bound]

private theorem lanesNats_at (bytes : Lanes n) (i : Nat) (hi : i < n) :
    (lanesNats bytes)[i]! = laneNat bytes i := by
  rw [lanesNats_as_range]
  have h : i < ((List.range n).map (laneNat bytes)).length := by simpa using hi
  rw [getElem!_pos ((List.range n).map (laneNat bytes)) i h, List.getElem_map, List.getElem_range]

/-- Four consecutive three-byte reference groups give the expected sixteen
encoded lanes. -/
theorem encode_lists {raw result : Lanes 16}
    (groups : ∀ g, g < 4 → groupNats result 4 g = encode (groupNats raw 3 g)) :
    lanesNats result = encode ((lanesNats raw).take 12) := by
  have hresult : lanesNats result =
      groupNats result 4 0 ++ groupNats result 4 1 ++
        groupNats result 4 2 ++ groupNats result 4 3 := by
    rw [lanesNats_as_range]
    rfl
  rw [hresult, groups 0 (by decide), groups 1 (by decide), groups 2 (by decide),
    groups 3 (by decide), lanesNats_as_range raw]
  rfl

private theorem mapM_some {f : Nat → Option Nat} (input output : List Nat)
    (hlen : input.length = output.length)
    (all : ∀ i, i < input.length → f input[i]! = some output[i]!) :
    input.mapM f = some output := by
  induction input generalizing output with
  | nil =>
    cases output <;> simp_all
  | cons first input ih =>
    cases output with
    | nil => simp at hlen
    | cons byte output =>
      have hfirst : f first = some byte := all 0 (by simp)
      have hrest : ∀ i, i < input.length → f input[i]! = some output[i]! := by
        intro i hi
        simpa using all (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hlength : input.length = output.length := by simpa using hlen
      simp [List.mapM_cons, hfirst, ih output hlength hrest]

private theorem mapM_none {f : Nat → Option Nat} (input : List Nat) (i : Nat)
    (hi : i < input.length) (bad : f input[i]! = none) :
    input.mapM f = none := by
  induction input generalizing i with
  | nil => simp at hi
  | cons byte input ih =>
    cases i with
    | zero =>
      have hfirst : f byte = none := bad
      simp [List.mapM_cons, hfirst]
    | succ i =>
      have ih' := ih i (by simpa using hi) (by simpa using bad)
      cases h : f byte <;> simp [List.mapM_cons, h, ih']

/-- Each complete four-sextet group is unpacked in RFC byte order. -/
def decodedGroup (sextets : Lanes 16) (group : Nat) : List Nat :=
  let p := laneNat sextets (4 * group)
  let q := laneNat sextets (4 * group + 1)
  let r := laneNat sextets (4 * group + 2)
  let s := laneNat sextets (4 * group + 3)
  [p * 4 + q / 16, q % 16 * 16 + r / 4, r % 4 * 64 + s]

/-- A sixteen-character block with an invalid digit is refused by the reference. -/
theorem decode_list_invalid (text : Lanes 16) (i : Nat) (hi : i < 16)
    (invalid : digit (laneNat text i) = none) :
    decode (lanesNats text) = none := by
  have h : i < (lanesNats text).length := by simpa [lanesNats] using hi
  have error := mapM_none (f := digit) (lanesNats text) i h
    (by rw [lanesNats_at text i hi]; exact invalid)
  simp [decode, error]

/-- Four valid complete digit groups yield exactly the twelve decoded lanes. -/
theorem decode_lists (text sextets : Lanes 16) (result : Lanes 12)
    (valid : ∀ i, i < 16 → digit (laneNat text i) = some (laneNat sextets i))
    (groups : ∀ g, g < 4 → groupNats result 3 g = decodedGroup sextets g) :
    decode (lanesNats text) = some (lanesNats result) := by
  have hdigits : (lanesNats text).mapM digit = some (lanesNats sextets) := by
    apply mapM_some _ _ (by simp [lanesNats])
    intro i hi
    have bound : i < 16 := by simpa [lanesNats] using hi
    rw [lanesNats_at text i bound, lanesNats_at sextets i bound]
    exact valid i bound
  have hresult : lanesNats result =
      groupNats result 3 0 ++ groupNats result 3 1 ++
        groupNats result 3 2 ++ groupNats result 3 3 := by
    rw [lanesNats_as_range]
    rfl
  simp only [decode, hdigits]
  rw [hresult, groups 0 (by decide), groups 1 (by decide), groups 2 (by decide),
    groups 3 (by decide), lanesNats_as_range sextets]
  rfl

end JsonProtoSpec.Base64.Simd
