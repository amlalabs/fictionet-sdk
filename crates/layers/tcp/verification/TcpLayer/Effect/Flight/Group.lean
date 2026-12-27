import FictionetLayerTcp.Groups.flight_Flight_group
import Library

/-! # `Flight::group`, the one place proofs read it

Reads the packet group at `offset`: returns `self.tail` when `offset + 1 = len`,
or unpacks the arena slot at `flight.index head capacity offset` (or
`PacketRun.EMPTY` when `arena = none`).

`flight_group_effect` states a run as `FlightGroupRun`. This is the only file
that unfolds `flight.Flight.group`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::group` answers. -/
inductive FlightGroupRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (self : flight.Flight E) (offset : Usize) : flight.PacketRun → Prop
  /-- Last group (`offset + 1 = len`): returns `self.tail`. -/
  | tail {next : Usize}
      (add_ok : offset + 1#usize = ok next)
      (is_last : next = self.len) :
      FlightGroupRun eR self offset self.tail
  /-- Earlier group with no arena: returns `PacketRun.EMPTY`. -/
  | no_arena {next : Usize}
      (add_ok : offset + 1#usize = ok next)
      (not_last : next ≠ self.len)
      (is_none : self.arena = none) :
      FlightGroupRun eR self offset flight.PacketRun.EMPTY
  /-- Earlier group with an arena: unpacks `s[index(head, capacity, offset)]`. -/
  | from_arena {next idx : Usize} {arena : E} {s : Slice assemble.Run}
      {slot : assemble.Run} {out : flight.PacketRun}
      (add_ok : offset + 1#usize = ok next)
      (not_last : next ≠ self.len)
      (is_some : self.arena = some arena)
      (as_ref_ok : eR.as_ref arena = ok s)
      (idx_ok : flight.index self.head self.capacity offset = ok idx)
      (read_ok : Slice.index_usize s idx = ok slot)
      (unpack_ok : flight.PacketRun.unpack slot = ok out) :
      FlightGroupRun eR self offset out

/-- The effect lemma of `Flight::group`, the only proof that unfolds it. -/
theorem flight_group_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (offset : Usize) (out : flight.PacketRun) :
    flight.Flight.group eR eM self offset = ok out ↔ FlightGroupRun eR self offset out := by
  constructor
  · intro h
    unfold flight.Flight.group at h
    obtain ⟨next, hadd, h⟩ := Library.bind_ok_inv h
    by_cases hlast : next = self.len
    · simp only [hlast, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .tail hadd hlast
    · simp only [hlast, ↓reduceIte] at h
      cases ha : self.arena with
      | none =>
        simp only [ha] at h
        cases Library.ok_inj h
        exact .no_arena hadd hlast ha
      | some arena =>
        simp only [ha] at h
        obtain ⟨s, href, h⟩ := Library.bind_ok_inv h
        obtain ⟨idx, hidx, h⟩ := Library.bind_ok_inv h
        obtain ⟨slot, hread, hunpack⟩ := Library.bind_ok_inv h
        exact .from_arena hadd hlast ha href hidx hread hunpack
  · intro run
    unfold flight.Flight.group
    match run with
    | .tail (add_ok := hadd) (is_last := hlast) =>
      rw [hadd, bind_ok]
      simp only [hlast, ↓reduceIte]
    | .no_arena (add_ok := hadd) (not_last := hlast) (is_none := ha) =>
      rw [hadd, bind_ok]
      simp only [hlast, ↓reduceIte, ha]
    | .from_arena (add_ok := hadd) (not_last := hlast) (is_some := ha)
        (as_ref_ok := href) (idx_ok := hidx) (read_ok := hread) (unpack_ok := hunpack) =>
      rw [hadd, bind_ok]
      simp only [hlast, ↓reduceIte, ha, href, bind_ok, hidx, hread, hunpack]

end TcpEffect
