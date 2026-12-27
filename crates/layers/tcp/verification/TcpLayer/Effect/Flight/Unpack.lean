import FictionetLayerTcp.Groups.flight_PacketRun_unpack
import Library

/-! # `PacketRun::unpack`, the one place proofs read it

Unpacks a stored `assemble.Run` slot back into a `flight.PacketRun` with
`start := slot.start`, `end := slot.start + (slot.end >>> 32)`, and
`packet_len := slot.end &&& u32::MAX`.

`packet_run_unpack_effect` states a run as `PacketRunUnpackRun`. This is the
only file that unfolds `flight.PacketRun.unpack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `PacketRun::unpack` answers. -/
inductive PacketRunUnpackRun (slot : assemble.Run) : flight.PacketRun → Prop
  | mk {width «end» : U64}
      (shift_ok : slot.end >>> 32#i32 = ok width)
      (end_ok : slot.start + width = ok «end») :
      PacketRunUnpackRun slot
        { start := slot.start,
          «end»,
          packet_len := slot.end &&& core.convert.num.FromU64U32.from core.num.U32.MAX }

/-- The effect lemma of `PacketRun::unpack`, the only proof that unfolds it. -/
theorem packet_run_unpack_effect (slot : assemble.Run) (out : flight.PacketRun) :
    flight.PacketRun.unpack slot = ok out ↔ PacketRunUnpackRun slot out := by
  constructor
  · intro h
    unfold flight.PacketRun.unpack at h
    obtain ⟨width, hshift, h⟩ := Library.bind_ok_inv h
    obtain ⟨e, he, h⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h
    cases Library.ok_inj h
    exact .mk hshift he
  · intro run
    unfold flight.PacketRun.unpack
    match run with
    | .mk (shift_ok := hshift) (end_ok := he) =>
      simp only [hshift, bind_ok, he, lift]

end TcpEffect
