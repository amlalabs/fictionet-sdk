import FictionetLayerTcpCounted.icmp_Conn_lower_send_mss
import FictionetLayerTcpCounted.icmp_plateau_below
import TcpLayer.Effect.Icmp.PathMtu
import FictionetLayerTcpCounted.icmp_Conn_limit_segment
import FictionetLayerTcpCounted.icmp_Conn_path_mtu

/-! # `icmp.Conn.path_mtu` keeps the row's tables

It lowers the row's segment size (`TcpEffect.path_mtu_effect`: the row as it
was, or `pathWritten`, which changes the agreed sizes, the congestion state
and the owed mark): the flight table and the scoreboard it answers are the
ones it was given. `Tcp.too_large_chosen`'s work reads this. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {B E : Type}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))

theorem icmp.Conn.path_mtu_flight (self : conn.Conn B E) (mtu : Std.U32)
    (quoted_total_len quoted_ihl_bytes : Std.U16) {r : conn.Conn B E} {c : Nat}
    (h : (icmp.Conn.path_mtu i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes).run =
      ok (r, c)) :
    r.flight.len.val = self.flight.len.val := by
  have ran := (icmp.Conn.path_mtu.erase i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes
    r).mpr ⟨c, h⟩
  cases (TcpEffect.path_mtu_effect i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes r).mp
    ran <;> rfl

theorem icmp.Conn.path_mtu_sacked (self : conn.Conn B E) (mtu : Std.U32)
    (quoted_total_len quoted_ihl_bytes : Std.U16) {r : conn.Conn B E} {c : Nat}
    (h : (icmp.Conn.path_mtu i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes).run =
      ok (r, c)) :
    r.sacked.len.val = self.sacked.len.val := by
  have ran := (icmp.Conn.path_mtu.erase i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes
    r).mpr ⟨c, h⟩
  cases (TcpEffect.path_mtu_effect i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes r).mp
    ran <;> rfl

private theorem lower_send_mss_keeps_tables {before after : conn.Conn B E} {rawMss options : U64}
    (read : fictionet_layer_tcp.icmp.Conn.lower_send_mss i1 i2 i3 i4 before rawMss options = ok after) :
    after.flight = before.flight ∧ after.sacked = before.sacked := by
  unfold fictionet_layer_tcp.icmp.Conn.lower_send_mss at read
  obtain ⟨pathMss, _, read⟩ := Library.bind_ok_inv read
  obtain ⟨mss, _, read⟩ := Library.bind_ok_inv read
  obtain ⟨⟨sendMss, owes⟩, _, read⟩ := Library.bind_ok_inv read
  split at read
  · obtain ⟨⟨state, synReceived⟩, _, read⟩ := Library.bind_ok_inv read
    change (if (synReceived || decide (before.incarnation.send.una = before.incarnation.send.iss)) = true
      then _ else _) = ok after at read
    split at read
    · obtain ⟨_, _, written⟩ := Library.bind_ok_inv read
      cases Library.ok_inj written
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
      split at read
      · obtain ⟨_, _, written⟩ := Library.bind_ok_inv read
        cases Library.ok_inj written
        exact ⟨rfl, rfl⟩
      · cases Library.ok_inj read
        exact ⟨rfl, rfl⟩
  · cases Library.ok_inj read
    exact ⟨rfl, rfl⟩

/-- Both kinds of size limit leave the flight table and scoreboard unchanged. -/
theorem icmp.Conn.limit_segment_tables (before : conn.Conn B E) (limit : icmp.Limit)
    (total header : U16) {after : conn.Conn B E} {cost : Nat}
    (read : (icmp.Conn.limit_segment i1 i2 i3 i4 before limit total header).run = ok (after, cost)) :
    after.flight.len.val = before.flight.len.val ∧ after.sacked.len.val = before.sacked.len.val := by
  have call := (icmp.Conn.limit_segment.erase i1 i2 i3 i4 before limit total header after).mpr
    ⟨cost, read⟩
  unfold fictionet_layer_tcp.icmp.Conn.limit_segment at call
  cases limit with
  | PathMtu mtu =>
    cases (TcpEffect.path_mtu_effect i1 i2 i3 i4 before mtu total header after).mp call <;>
      exact ⟨rfl, rfl⟩
  | Segment cap =>
    obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
    obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
    split at call
    · cases Library.ok_inj call
      exact ⟨rfl, rfl⟩
    · obtain ⟨⟨stamp, options⟩, _, lowered⟩ := Library.bind_ok_inv call
      obtain ⟨flight, sacked⟩ := lower_send_mss_keeps_tables i1 i2 i3 i4 lowered
      exact ⟨congrArg (fun f => f.len.val) flight, congrArg (fun s => s.len.val) sacked⟩

end

end fictionet_layer_tcp.Counted
