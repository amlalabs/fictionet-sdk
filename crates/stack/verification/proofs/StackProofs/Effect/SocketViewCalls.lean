import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_abort
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_close
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_connect
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_consume
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_listen
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_peek_slice
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_recv_slice
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_send_room
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_send_slice
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_send_written
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_set_options
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_take_abandoned
import FictionetStack.Groups.sockets_calls_TcpCallsMutATcpSockets_take_icmp_error
import FictionetStack.Groups.sockets_calls_TcpCalls_by_ref
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_close
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_give_up_room
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_recv
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_recv_slice
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_send_room
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_send_slice
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_send_written
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_set_options
import FictionetStack.Groups.sockets_calls_UdpCallsMutAUdpSockets_take_error
import FictionetStack.Groups.sockets_calls_UdpCalls_by_ref

/-! # A call on the view of a table is the table's own

`TcpCalls` and `UdpCalls` hold a table and give out its calls alone. Each passes its arguments on, and
gives back what the table's call gave. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type}

/-- A view for one call is the reference's own loan. -/
theorem tcp_view_by_ref {T : Type} (memory : sockets.TcpMemory TM TE B G C O)
    (write : core.ops.deref.DerefMut T (sockets.tcp.TcpSockets TM TE B G C O)) :
    sockets.calls.TcpCalls.by_ref memory write = write.deref_mut := by
  funext _
  exact bind_pure (m := Result) _

theorem tcp_view_listen (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.listen memory = sockets.tcp_calls.TcpSockets.listen memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem tcp_view_connect {lm : _root_.Link.Calls.LinkMemory} {R MB : Usize} (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.connect (R := R) (MB := MB) memory lm.mem = sockets.tcp_calls.TcpSockets.connect
      (R := R) (MB := MB) memory lm.mem := by
  funext _ _ _ _ _
  exact bind_pure (m := Result) _

theorem tcp_view_close (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.close memory = sockets.tcp_calls.TcpSockets.close memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem tcp_view_abort (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.abort memory = sockets.tcp_calls.TcpSockets.abort memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem tcp_view_take_icmp_error (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.take_icmp_error memory
      = sockets.tcp_calls.TcpSockets.take_icmp_error memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem tcp_view_take_abandoned (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.take_abandoned memory
      = sockets.tcp_calls.TcpSockets.take_abandoned memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem tcp_view_set_options (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.set_options memory = sockets.tcp.TcpSockets.set_options memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem tcp_view_send_slice (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.send_slice memory = sockets.tcp_data.TcpSockets.send_slice memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem tcp_view_send_room (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.send_room memory = sockets.tcp_data.TcpSockets.send_room memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem tcp_view_send_written (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.send_written memory = sockets.tcp_data.TcpSockets.send_written memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem tcp_view_recv_slice (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.recv_slice memory = sockets.tcp_data.TcpSockets.recv_slice memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem tcp_view_consume (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.consume memory = sockets.tcp_data.TcpSockets.consume memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem tcp_view_peek_slice (memory : sockets.TcpMemory TM TE B G C O) :
    sockets.calls.TcpCallsMutATcpSockets.peek_slice memory = sockets.tcp_data.TcpSockets.peek_slice memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

/-- A view for one call is the reference's own loan. -/
theorem udp_view_by_ref {T : Type} (memory : sockets.UdpMemory UM UE U P Rows Addr)
    (write : core.ops.deref.DerefMut T (sockets.udp.UdpSockets UM UE U P Rows Addr)) :
    sockets.calls.UdpCalls.by_ref memory write = write.deref_mut := by
  funext _
  exact bind_pure (m := Result) _

theorem udp_view_close (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.close memory = sockets.udp_calls.UdpSockets.close memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem udp_view_set_options (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.set_options memory = sockets.udp_calls.UdpSockets.set_options memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem udp_view_take_error (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.take_error memory = sockets.udp_calls.UdpSockets.take_error memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem udp_view_send_slice {lm : _root_.Link.Calls.LinkMemory} {R MB : Usize} (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.send_slice (R := R) (MB := MB) memory lm.mem = sockets.udp_calls.UdpSockets.send_slice
      (R := R) (MB := MB) memory lm.mem := by
  funext _ _ _ _ _
  exact bind_pure (m := Result) _

theorem udp_view_send_room {lm : _root_.Link.Calls.LinkMemory} {R MB : Usize} (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.send_room (R := R) (MB := MB) memory lm.mem = sockets.udp_calls.UdpSockets.send_room
      (R := R) (MB := MB) memory lm.mem := by
  funext _ _ _ _ _
  exact bind_pure (m := Result) _

theorem udp_view_send_written {lm : _root_.Link.Calls.LinkMemory} {R MB : Usize} (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.send_written (R := R) (MB := MB) memory lm.mem
      = sockets.udp_calls.UdpSockets.send_written (R := R) (MB := MB) memory lm.mem := by
  funext _ _ _
  exact bind_pure (m := Result) _

theorem udp_view_give_up_room (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.give_up_room memory = sockets.udp_calls.UdpSockets.give_up_room memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem udp_view_recv (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.recv memory = sockets.udp_calls.UdpSockets.recv memory := by
  funext _ _
  exact bind_pure (m := Result) _

theorem udp_view_recv_slice (memory : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.calls.UdpCallsMutAUdpSockets.recv_slice memory = sockets.udp_calls.UdpSockets.recv_slice memory := by
  funext _ _ _
  exact bind_pure (m := Result) _

end StackEffect
