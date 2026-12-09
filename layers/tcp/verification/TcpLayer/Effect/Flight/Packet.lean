import FictionetLayerTcp.Groups.flight_PacketRun_packet
import Library

/-! # `PacketRun::packet`, the one place proofs read it

Locates the `packet_len`-sized packet within a uniform group `self` containing
`position` (or the first packet when `position ≤ self.start`).

`packet_run_packet_effect` states a run as `PacketRunPacketRun`. This is the
only file that unfolds `flight.PacketRun.packet`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `PacketRun::packet` answers. -/
inductive PacketRunPacketRun (self : flight.PacketRun) (position : U64) : assemble.Run → Prop
  | mk {quot prod start «end» : U64}
      (div_ok : core.num.U64.saturating_sub position self.start / self.packet_len = ok quot)
      (mul_ok : quot * self.packet_len = ok prod)
      (start_ok : self.start + prod = ok start)
      (end_ok : start + self.packet_len = ok «end») :
      PacketRunPacketRun self position { start, «end» }

/-- The effect lemma of `PacketRun::packet`, the only proof that unfolds it. -/
theorem packet_run_packet_effect (self : flight.PacketRun) (position : U64) (out : assemble.Run) :
    flight.PacketRun.packet self position = ok out ↔ PacketRunPacketRun self position out := by
  constructor
  · intro h
    unfold flight.PacketRun.packet at h
    simp only [lift, bind_ok] at h
    obtain ⟨quot, hdiv, h⟩ := Library.bind_ok_inv h
    obtain ⟨prod, hmul, h⟩ := Library.bind_ok_inv h
    obtain ⟨start, hst, h⟩ := Library.bind_ok_inv h
    obtain ⟨e, he, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact .mk hdiv hmul hst he
  · intro run
    unfold flight.PacketRun.packet
    match run with
    | .mk (div_ok := hdiv) (mul_ok := hmul) (start_ok := hst) (end_ok := he) =>
      simp only [lift, bind_ok, hdiv, hmul, hst, he]

end TcpEffect
