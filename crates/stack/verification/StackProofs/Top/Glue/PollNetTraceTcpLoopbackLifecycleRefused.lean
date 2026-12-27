import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleCalls
import StackProofs.Top.Glue.PollPublicTcpApplicationOps
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore

/-! # A handle that names no row is refused by every call

The trace makes each call once, with one buffer and one count. The native lookup of the row gives
the refusal for all of them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

theorem refused_of_names {handle : sockets.TcpHandle} {ss : Net.Sockets} (minted : handle.tag ≠ 0#u64)
    (names : sockets.tcp.TcpSockets.row_of Net.tcp ss.tcp handle = ok (.Err ())) (data out : Slice U8) :
    Refused handle data out ss where
  minted := minted
  names := names
  status := tcpSockets_status_err_of_row_of_err names
  read := tcpSockets_recv_slice_invalid_handle names
  peek := tcpSockets_peek_slice_invalid_handle names
  consume := tcpSockets_consume_invalid_handle names
  send := tcpSockets_send_slice_invalid_handle names
  close := tcpSockets_close_invalid_handle names
  release := socketSet_release_tcp_invalid_handle names

/-- Any octets, any buffer and any count are refused too. -/
theorem Refused.always {handle : sockets.TcpHandle} {data out : Slice U8} {ss : Net.Sockets}
    (r : Refused handle data out ss) :
    (∀ data' out', Refused handle data' out' ss) ∧
      ∀ count, sockets.tcp_data.TcpSockets.consume Net.tcp ss.tcp handle count = ok (.Err .InvalidHandle, ss.tcp) :=
  ⟨refused_of_names r.minted r.names, fun _ => tcpSockets_consume_invalid_handle r.names⟩

#print axioms refused_of_names
#print axioms Refused.always

end StackGlue.Poll.TcpLoopback
