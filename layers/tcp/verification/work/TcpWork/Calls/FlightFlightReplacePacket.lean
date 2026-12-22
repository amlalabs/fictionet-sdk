import TcpWork.Calls.FlightFlightReplaceGroups
import FictionetLayerTcp.Groups.flight_Flight_replace_packet
import FictionetLayerTcp.Groups.flight_PacketRun_single
import FictionetLayerTcpCounted.seq_max64
import FictionetLayerTcpCounted.flight_Flight_replace_packet
import FictionetLayerTcpCounted.flight_PacketRun_single

/-! # Work of `flight.Flight.replace_packet`

The five parts made, then `replace_groups` with them: the table grows by at
most five groups. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The parts `replace_packet` and `retransmitted` write are five. -/
theorem flight.five_parts {s : Slice flight.PacketRun} {a : Std.Array flight.PacketRun 5#usize}
    (h : Std.lift (Std.Array.to_slice a) = ok s) : s.length = 5 := by
  simp only [Std.lift, ok.injEq] at h
  subst h
  scalar_tac

theorem flight.Flight.replace_packet.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (offset : Std.Usize) (group : flight.PacketRun)
    (packet repaired : assemble.Run) (una : Std.U64) :
    Bounded (flight.Flight.replace_packet i1 i2 self offset group packet repaired una)
      (36 + seq.max64.cost + 2 * flight.PacketRun.single.cost + flight.Flight.clear_groups.cost +
        flight.Flight.cancel_retry.cost + flight.PacketRun.pack.cost + 2 * flight.index.cost +
        flight.PacketRun.unpack.cost + 3 * self.len.val) := by
  have five := @flight.five_parts
  unfold flight.Flight.replace_packet
  bound_done

theorem flight.Flight.replace_packet_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (offset : Std.Usize) (group : flight.PacketRun)
    (packet repaired : assemble.Run) (una : Std.U64) {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.replace_packet i1 i2 self offset group packet repaired una).run =
      ok (r, c)) :
    r.len.val ≤ self.len.val + 5 := by
  have five := @flight.five_parts
  have replaced := @flight.Flight.replace_groups_len E i1 i2
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.replace_packet at h
  run_walk_split h
  all_goals run_leaf h

end fictionet_layer_tcp.Counted
