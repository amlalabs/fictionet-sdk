import FictionetStack.Groups.sockets_tcp_calls_bad_remote

/-! The native IPv6 link limit is checked before selecting a source or changing a TCP socket. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

private theorem mtu_below_native_minimum {cx : iface.context.Context}
    (small : cx.device_ip_mtu.val < 1280) :
    cx.device_ip_mtu < fictionet_layer_link.nd.MIN_LINK_MTU := by
  have minimum : fictionet_layer_link.nd.MIN_LINK_MTU.val = 1280 := by
    unfold fictionet_layer_link.nd.MIN_LINK_MTU
    rfl
  change cx.device_ip_mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val
  rwa [minimum]

theorem native_tcp_active_ends_refuses_v6_below_mtu
    {cx : iface.context.Context} {remote : sockets.Endpoint}
    (localEnd : sockets.ListenEndpoint) (a : Std.Array U8 16#usize)
    (v6 : remote.address = .V6 a) (small : cx.device_ip_mtu.val < 1280) :
    sockets.tcp_calls.active_ends cx remote localEnd = ok (.Err .Unaddressable) := by
  unfold sockets.tcp_calls.active_ends iface.context.Context.impl.device_ip_mtu
  rw [v6]
  simp only [Std.bind_ok, ite_eq_left (mtu_below_native_minimum small)]

theorem native_tcp_connect_refuses_v6_below_mtu
    {TM Entries Buffer Runs Rows Owed : Type}
    (mem : sockets.TcpMemory TM Entries Buffer Runs Rows Owed)
    {ts : sockets.tcp.TcpSockets TM Entries Buffer Runs Rows Owed}
    {cx : iface.context.Context} {remote : sockets.Endpoint}
    {h : sockets.TcpHandle} {idx : Usize} {state : sockets.tcp.State}
    (row : sockets.tcp.TcpSockets.row_of mem ts h = ok (.Ok idx))
    (readState : sockets.tcp.TcpSockets.state_at mem ts idx = ok state)
    (canOpen : state = .Closed ∨ state = .Listen ∨ state = .TimeWait)
    (localEnd : sockets.ListenEndpoint) (a : Std.Array U8 16#usize)
    (v6 : remote.address = .V6 a) (small : cx.device_ip_mtu.val < 1280) :
    sockets.tcp_calls.TcpSockets.connect mem ts h cx remote localEnd =
      ok (.Err .Unaddressable, ts, cx) := by
  have ends := native_tcp_active_ends_refuses_v6_below_mtu localEnd a v6 small
  rcases canOpen with rfl | rfl | rfl <;>
    simp only [sockets.tcp_calls.TcpSockets.connect, row, readState, Std.bind_ok,
      ends, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      ite_eq_left True.intro, core.convert.FromSame.from] <;>
    simp only [Std.bind_tc_eq, Std.bind_ok]

#print axioms native_tcp_active_ends_refuses_v6_below_mtu
#print axioms native_tcp_connect_refuses_v6_below_mtu

end StackGlue.Poll
