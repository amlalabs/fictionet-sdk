import TcpWork.Calls.FlightFlightReplacePacket
import TcpWork.Flight.FlightOversized
import FictionetLayerTcp.Groups.flight_Flight_repaired
import FictionetLayerTcpCounted.flight_Flight_repaired
import FictionetLayerTcpCounted.flight_Flight_replace_packet
import FictionetLayerTcpCounted.flight_PacketRun_single
import FictionetLayerTcpCounted.icmp_MTU_MIN_V4

/-! # Work of `flight.Flight.repaired`

The packet holding `start` found (`first_after`, a search of the groups),
replaced by its parts (`replace_packet`), then the groups walked for the next
oversized packet (`oversized`): linear in the groups, and the table grows by
at most five groups. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))

theorem flight.Flight.repaired.work (self : flight.Flight E) (una start «end» mss : Std.U64) :
    Bounded (flight.Flight.repaired i1 i2 self una start «end» mss)
      (160 + flight.Flight.group.cost + flight.PacketRun.packet.cost + flight.SMALLEST_MSS.cost +
        seq.max64.cost + 2 * flight.PacketRun.single.cost + flight.Flight.clear_groups.cost +
        2 * flight.Flight.cancel_retry.cost + flight.PacketRun.pack.cost + 2 * flight.index.cost +
        flight.PacketRun.unpack.cost + 25 * self.len.val) := by
  have hlog := Nat.log2_le_self self.len.val
  have replaced := flight.Flight.replace_packet_len i1 i2
  have replaced_log : ∀ (f : flight.Flight E) (offset : Std.Usize) (group : flight.PacketRun)
      (packet repaired : assemble.Run) (una : Std.U64) (r : flight.Flight E) (c : Nat),
      (flight.Flight.replace_packet i1 i2 f offset group packet repaired una).run = ok (r, c) →
      Nat.log2 r.len.val ≤ r.len.val :=
    fun _ _ _ _ _ _ _ _ _ => Nat.log2_le_self _
  unfold flight.Flight.repaired
  bound_done_split

theorem flight.Flight.repaired_len (self : flight.Flight E) (una start «end» mss : Std.U64)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.repaired i1 i2 self una start «end» mss).run = ok (r, c)) :
    r.len.val ≤ self.len.val + 5 := by
  have replaced := flight.Flight.replace_packet_len i1 i2
  have cancelled := @flight.Flight.cancel_retry_len E
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.repaired at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  dsimp only at h
  obtain ⟨offset, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨self1, _, _, updated, h, -⟩ := Counted.run_bind_inv_explicit h
  have grown : self1.len.val ≤ self.len.val + 5 := by
    run_walk updated
    all_goals run_leaf updated
  run_walk h
  all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
