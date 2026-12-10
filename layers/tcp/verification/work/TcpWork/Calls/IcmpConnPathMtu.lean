import FictionetLayerTcpCounted.icmp_plateau_below
import TcpWork.RunTree
import TcpWork.RunSplit

/-! # `icmp.Conn.path_mtu` keeps the row's tables

It lowers the row's segment size: the flight table and the scoreboard it
answers are the ones it was given. `Tcp.too_large_chosen`'s work reads this. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))

theorem icmp.Conn.path_mtu_flight (self : conn.Conn B E) (mtu : Std.U32)
    (quoted_total_len quoted_ihl_bytes : Std.U16) {r : conn.Conn B E} {c : Nat}
    (h : (icmp.Conn.path_mtu i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes).run =
      ok (r, c)) :
    r.flight.len.val = self.flight.len.val := by
  unfold icmp.Conn.path_mtu at h
  run_tree h
  all_goals run_leaf h

theorem icmp.Conn.path_mtu_sacked (self : conn.Conn B E) (mtu : Std.U32)
    (quoted_total_len quoted_ihl_bytes : Std.U16) {r : conn.Conn B E} {c : Nat}
    (h : (icmp.Conn.path_mtu i1 i2 i3 i4 self mtu quoted_total_len quoted_ihl_bytes).run =
      ok (r, c)) :
    r.sacked.len.val = self.sacked.len.val := by
  unfold icmp.Conn.path_mtu at h
  run_tree h
  all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
