import FictionetLayerTcpCounted.icmp_Conn_report_icmp
import TcpWork.Calls.FlightFlightBeginRetry
import TcpLayer.Effect.Icmp.PathMtu
import FictionetLayerTcpCounted.icmp_Conn_icmp_error_with_quote
import FictionetLayerTcpCounted.icmp_Conn_resolution_failed_v6

/-! # The work of `icmp.Conn.icmp_error_with_quote`

An ICMP error read for the connection: a fixed number of steps, and for a
Packet Too Big that lowers the MSS, a retry of the flight from SND.UNA
(`begin_retry`, linear in the flight's `len`). Applying the path limit keeps the flight. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem icmp.Conn.path_mtu_flight_eq {B E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (mtu : Std.U32) (quoted_total_len quoted_ihl_bytes : Std.U16) :
    ∀ s1 c, (icmp.Conn.path_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mtu quoted_total_len
      quoted_ihl_bytes).run = ok (s1, c) → s1.flight = self.flight := by
  intro s1 c h
  have hd := icmp.Conn.path_mtu.down coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
    coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mtu quoted_total_len
    quoted_ihl_bytes
  unfold Counted.Down at hd
  cases (TcpEffect.path_mtu_effect _ _ _ _ self mtu quoted_total_len quoted_ihl_bytes s1).mp
    (hd s1 c h) <;> rfl

theorem icmp.Conn.path_limit_flight_eq {B E : Type}
    (bufferRead : core.convert.AsRef B (Slice U8))
    (bufferWrite : core.convert.AsMut B (Slice U8))
    (runsRead : core.convert.AsRef E (Slice assemble.Run))
    (runsWrite : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (mtu : U32) (total header : U16) :
    ∀ next cost, (icmp.Conn.limit_segment bufferRead bufferWrite runsRead runsWrite self
      (.PathMtu mtu) total header).run = ok (next, cost) → next.flight = self.flight := by
  intro next cost run
  have down := icmp.Conn.limit_segment.down bufferRead bufferWrite runsRead runsWrite self
    (.PathMtu mtu) total header
  unfold Counted.Down at down
  have native := down next cost run
  change fictionet_layer_tcp.icmp.Conn.path_mtu bufferRead bufferWrite runsRead runsWrite
    self mtu total header = ok next at native
  cases (TcpEffect.path_mtu_effect _ _ _ _ self mtu total header next).mp native <;> rfl

theorem icmp.Conn.icmp_error_with_quote.work {B E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (message : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quoted_seq : Std.U32) (quoted_total_len quoted_ihl_bytes : Std.U16) :
    Bounded (icmp.Conn.icmp_error_with_quote coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
      self message v6 quoted_seq quoted_total_len quoted_ihl_bytes)
      (30 + icmp.reading.cost + icmp.Conn.sent_unacknowledged.cost + icmp.Conn.limit_segment.cost +
        flight.Flight.fin_needs_repair.cost + flight.Flight.clear_groups.cost +
        flight.Flight.cancel_retry.cost + self.flight.len.val * 18) := by
  apply Bounded.mono
  case h =>
    unfold icmp.Conn.icmp_error_with_quote
    bound_walk
    all_goals
      rw [icmp.Conn.path_limit_flight_eq _ _ _ _ _ _ _ _ _ _
        ‹(icmp.Conn.limit_segment _ _ _ _ _ (.PathMtu _) _ _).run = ok _›]
      exact flight.Flight.begin_retry.work _ _ _ _ _ _ _
  case hle => bound_le

end fictionet_layer_tcp.Counted
