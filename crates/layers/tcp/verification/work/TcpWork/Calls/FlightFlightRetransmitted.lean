import TcpWork.Calls.FlightFlightReplacePacket
import TcpWork.Calls.FlightFlightDiscardAckedGroups
import TcpWork.Flight.FlightOversized
import FictionetLayerTcp.Groups.flight_Flight_retransmitted
import FictionetLayerTcpCounted.flight_Flight_retransmitted
import FictionetLayerTcpCounted.flight_PacketRun_single

/-! # Work of `flight.Flight.retransmitted`

The acknowledged groups dropped (`discard_acked_groups`), the groups holding
`start` and `end` found (`first_after`, two searches), and the five parts
written in their place (`replace_groups`): linear in the groups, and the
table grows by at most five groups. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))

theorem flight.Flight.retransmitted.work (self : flight.Flight E) (start «end» una : Std.U64) :
    Bounded (flight.Flight.retransmitted i1 i2 self start «end» una)
      (80 + flight.Flight.initialize_capacity.cost + 2 * flight.Flight.clear_groups.cost +
        2 * flight.Flight.cancel_retry.cost + 3 * flight.PacketRun.single.cost +
        2 * flight.Flight.group.cost + 2 * flight.PacketRun.packet.cost +
        flight.PacketRun.pack.cost + 2 * flight.index.cost + flight.PacketRun.unpack.cost +
        20 * self.len.val) := by
  have initialized := flight.Flight.initialize_capacity_len i1 i2
  have discarded := flight.Flight.discard_acked_groups_len i1 i2
  have discarded_log : ∀ (f : flight.Flight E) (una : Std.U64) (r : flight.Flight E) (c : Nat),
      (flight.Flight.discard_acked_groups i1 i2 f una).run = ok (r, c) →
      Nat.log2 r.len.val ≤ r.len.val :=
    fun _ _ _ _ _ => Nat.log2_le_self _
  have five := @flight.five_parts
  unfold flight.Flight.retransmitted
  bound_done_split

theorem flight.Flight.retransmitted_len (self : flight.Flight E) (start «end» una : Std.U64)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.retransmitted i1 i2 self start «end» una).run = ok (r, c)) :
    r.len.val ≤ self.len.val + 5 := by
  have initialized := flight.Flight.initialize_capacity_len i1 i2
  have discarded := flight.Flight.discard_acked_groups_len i1 i2
  have replaced := flight.Flight.replace_groups_len i1 i2
  have five := @flight.five_parts
  have cleared := @flight.Flight.clear_groups_len E
  have cancelled := @flight.Flight.cancel_retry_len E
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.retransmitted at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  dsimp only at h
  split at h
  · run_leaf h
  · obtain ⟨self1, _, _, sized, h, -⟩ := Counted.run_bind_inv_explicit h
    have kept : self1.len.val = self.len.val := by
      run_walk sized
      all_goals run_leaf sized
    run_walk h
    all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
