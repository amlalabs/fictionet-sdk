import NetProofs.Lemmas.Calls.Refused
import StackProofs.Effect.SocketViewCalls

/-! # What a view does that reads or sets a socket

A view reaches the table through a reference of any kind: `lent` says which table it lends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-! ## TCP -/

/-- `Tcp::status` is the stack's `status` of the row. -/
theorem tcp_view_status_eq {p : PublicProfile} {T : Type} (read : core.ops.deref.Deref T p.TcpTable)
    {view : fictionet_net.net.view.Tcp T} {table : p.TcpTable} (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Tcp.status p.tcp read view =
      showing (sockets.tcp.TcpSockets.status p.tcp table view.h) (told dead id) := by
  simp only [fictionet_net.net.view.Tcp.status, lent, Std.bind_ok, showing]
  congr 1
  funext given
  cases given <;> simp [core.result.Result.map_err, told, from_dead_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleInvalidHandleError.call_once]

/-- `Tcp::options` is the stack's `options` of the row. -/
theorem tcp_view_options_eq {p : PublicProfile} {T : Type} (read : core.ops.deref.Deref T p.TcpTable)
    {view : fictionet_net.net.view.Tcp T} {table : p.TcpTable} (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Tcp.options p.tcp read view =
      showing (sockets.tcp.TcpSockets.options p.tcp table view.h) (told dead id) := by
  simp only [fictionet_net.net.view.Tcp.options, lent, Std.bind_ok, showing]
  congr 1
  funext given
  cases given <;> simp [core.result.Result.map_err, told, from_dead_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleInvalidHandleError.call_once]

/-- `Tcp::set_options` is the stack's `set_options` on the row. -/
theorem tcp_view_set_options_eq {p : PublicProfile} {T : Type} (write : core.ops.deref.DerefMut T p.TcpTable)
    {view : fictionet_net.net.view.Tcp T} {table : p.TcpTable} {back : p.TcpTable → T} (options : sockets.tcp.TcpOptions)
    (lent : write.deref_mut view.table = ok (table, back)) :
    fictionet_net.net.view.TcpTcpCalls.set_options p.tcp write view options = (do
      let r ← sockets.tcp.TcpSockets.set_options p.tcp table view.h options
      ok (told tcpOptionRefused id r.1, { view with table := back r.2 })) := by
  simp only [fictionet_net.net.view.TcpTcpCalls.set_options,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_set_options, lent, Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, told, from_tcp_options_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleOptionsErrorError.call_once]

/-- `Tcp::shutdown` is the stack's `close` of the row. -/
theorem tcp_view_shutdown_eq {p : PublicProfile} {T : Type} (write : core.ops.deref.DerefMut T p.TcpTable)
    {view : fictionet_net.net.view.Tcp T} {table : p.TcpTable} {back : p.TcpTable → T}
    (lent : write.deref_mut view.table = ok (table, back)) :
    fictionet_net.net.view.TcpTcpCalls.shutdown p.tcp write view = (do
      let r ← sockets.tcp_calls.TcpSockets.close p.tcp table view.h
      ok (told closeRefused id r.1, { view with table := back r.2 })) := by
  simp only [fictionet_net.net.view.TcpTcpCalls.shutdown,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_close, lent, Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, told, from_close_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleCloseErrorError.call_once]

/-- `Tcp::take_error` is the stack's `take_icmp_error` of the row. -/
theorem tcp_view_take_error_eq {p : PublicProfile} {T : Type} (write : core.ops.deref.DerefMut T p.TcpTable)
    {view : fictionet_net.net.view.Tcp T} {table : p.TcpTable} {back : p.TcpTable → T}
    (lent : write.deref_mut view.table = ok (table, back)) :
    fictionet_net.net.view.TcpTcpCalls.take_error p.tcp write view = (do
      let r ← sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp table view.h
      ok (told dead id r.1, { view with table := back r.2 })) := by
  simp only [fictionet_net.net.view.TcpTcpCalls.take_error,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_take_icmp_error, lent, Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, told, from_dead_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleInvalidHandleError.call_once]

/-- `Tcp::take_abandoned` is the stack's `take_abandoned` of the row. -/
theorem tcp_view_take_abandoned_eq {p : PublicProfile} {T : Type} (write : core.ops.deref.DerefMut T p.TcpTable)
    {view : fictionet_net.net.view.Tcp T} {table : p.TcpTable} {back : p.TcpTable → T}
    (lent : write.deref_mut view.table = ok (table, back)) :
    fictionet_net.net.view.TcpTcpCalls.take_abandoned p.tcp write view = (do
      let r ← sockets.tcp_calls.TcpSockets.take_abandoned p.tcp table view.h
      ok (told dead id r.1, { view with table := back r.2 })) := by
  simp only [fictionet_net.net.view.TcpTcpCalls.take_abandoned,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_take_abandoned, lent, Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, told, from_dead_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleInvalidHandleError.call_once]

/-! ## UDP -/

/-- `Udp::status` is the stack's `status` of the row. -/
theorem udp_view_status_eq {p : PublicProfile} {T : Type} (read : core.ops.deref.Deref T p.UdpTable)
    {view : fictionet_net.net.view.Udp T} {table : p.UdpTable} (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Udp.status p.udp read view =
      showing (sockets.udp_calls.UdpSockets.status p.udp table view.h) (told dead id) := by
  simp only [fictionet_net.net.view.Udp.status, lent, Std.bind_ok, showing]
  congr 1
  funext given
  cases given <;> simp [core.result.Result.map_err, told, from_dead_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleInvalidHandleError.call_once]

/-- `Udp::options` is the stack's `options` of the row. -/
theorem udp_view_options_eq {p : PublicProfile} {T : Type} (read : core.ops.deref.Deref T p.UdpTable)
    {view : fictionet_net.net.view.Udp T} {table : p.UdpTable} (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Udp.options p.udp read view =
      showing (sockets.udp_calls.UdpSockets.options p.udp table view.h) (told dead id) := by
  simp only [fictionet_net.net.view.Udp.options, lent, Std.bind_ok, showing]
  congr 1
  funext given
  cases given <;> simp [core.result.Result.map_err, told, from_dead_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleInvalidHandleError.call_once]

/-- `Udp::set_options` is the stack's `set_options` on the row. -/
theorem udp_view_set_options_eq {p : PublicProfile} {T K : Type} (write : core.ops.deref.DerefMut T p.UdpTable)
    {view : fictionet_net.net.view.Udp (fictionet_net.net.view.SocketsOn (sockets.calls.UdpCalls T) K)}
    {table : p.UdpTable} {back : p.UdpTable → T} (options : sockets.udp.UdpOptions)
    (lent : write.deref_mut view.table.sockets = ok (table, back)) :
    fictionet_net.net.view.UdpSocketsOnUdpCallsK.set_options p.udp write view options = (do
      let r ← sockets.udp_calls.UdpSockets.set_options p.udp table view.h options
      ok (told udpOptionRefused id r.1, { view with table.sockets := back r.2 })) := by
  simp only [fictionet_net.net.view.UdpSocketsOnUdpCallsK.set_options,
    StackEffect.udp_view_by_ref, StackEffect.udp_view_set_options, lent, Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, told, from_udp_options_error_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleUdpOptionsErrorError.call_once]

/-- `Udp::take_error` is the stack's `take_error` of the row. -/
theorem udp_view_take_error_eq {p : PublicProfile} {T K : Type} (write : core.ops.deref.DerefMut T p.UdpTable)
    {view : fictionet_net.net.view.Udp (fictionet_net.net.view.SocketsOn (sockets.calls.UdpCalls T) K)}
    {table : p.UdpTable} {back : p.UdpTable → T}
    (lent : write.deref_mut view.table.sockets = ok (table, back)) :
    fictionet_net.net.view.UdpSocketsOnUdpCallsK.take_error p.udp write view = (do
      let r ← sockets.udp_calls.UdpSockets.take_error p.udp table view.h
      ok (told dead id r.1, { view with table.sockets := back r.2 })) := by
  simp only [fictionet_net.net.view.UdpSocketsOnUdpCallsK.take_error,
    StackEffect.udp_view_by_ref, StackEffect.udp_view_take_error, lent, Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [core.result.Result.map_err, told, from_dead_eq,
    fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleInvalidHandleError.call_once]

end NetAccept
