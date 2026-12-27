import NetProofs.Acceptance.DataCalls
import NetProofs.Lemmas.Calls.Refused
import NetProofs.Top.Calls.Addresses
import NetProofs.Top.Calls.Broadcast
import NetProofs.Top.Calls.TcpRead
import NetProofs.Top.Calls.TcpWrite
import NetProofs.Top.Calls.UdpRead
import NetProofs.Top.Calls.UdpWrite

/-! # The calls that move octets are the stack's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

private theorem tookAnswer_eq {R : Type} (result : R) (r : core.result.Result Unit sockets.tcp.RecvError) :
    tookAnswer result r = told recvRefused (fun _ => result) r := by
  rcases r with _ | e
  · rfl
  · cases e <;> rfl

private theorem stream_meets : StreamMeets nativeData where
  fillBuf _ n stream := (tcp_fill_buf_eq n stream).trans (by rw [answerOf_eq, recvError_eq]; rfl)
  peek _ n stream max := (tcp_peek_eq n stream max).trans (by rw [answerOf_eq, recvError_eq]; rfl)
  peekSlice _ n stream out := (tcp_peek_slice_eq n stream out).trans (by rw [answerOf_eq, recvError_eq]; rfl)
  consume _ n stream count := (tcp_consume_eq n stream count).trans (by rw [answerOf_eq, recvError_eq]; rfl)
  recv _ n stream out := (tcp_recv_eq n stream out).trans (by rw [answerOf_eq, recvError_eq]; rfl)
  recvWith _ _ _ call n stream read :=
    (tcp_recv_with_eq call n stream read).trans (by simp only [tookAnswer_eq, recvError_eq]; rfl)
  send _ n stream data := (tcp_send_eq n stream data).trans (by rw [answerOf_eq, sendError_eq]; rfl)
  reserve _ n stream := by
    refine Eq.trans ?_ ((tcp_reserve_eq n stream).trans (by rw [answerOf_eq, sendError_eq, loanReturned_eq]; rfl))
    simp only [nativeData, tcpReserve, loanReturned_eq]
  commit _ n stream count := (tcp_commit_eq n stream count).trans (by rw [answerOf_eq, sendError_eq]; rfl)

private theorem datagrams_meet : DatagramsMeet nativeData where
  peek _ _ _ n _ _ names := (udp_peek_eq n names).trans (by rw [answerOf_eq, udpRecvError_eq]; rfl)
  peekOptions _ _ _ n _ _ names := (udp_peek_options_eq n names).trans (by rw [answerOf_eq, udpRecvError_eq]; rfl)
  peekSlice _ _ _ n _ _ out names := (udp_peek_slice_eq n out names).trans (by rw [answerOf_eq, udpRecvError_eq]; rfl)
  recvFrom _ _ _ n _ _ out names := (udp_recv_from_eq n out names).trans (by rw [answerOf_eq, udpRecvError_eq]; rfl)
  recvFromWith _ _ _ _ _ call n _ _ read names :=
    (udp_recv_from_with_eq call n read names).trans (by rw [udpRecvError_eq]; rfl)
  sendTo _ _ _ _ into n _ _ data to_ names :=
    (udp_send_to_eq into n data to_ names).trans (by rw [answerOf_eq, udpSendError_eq]; rfl)
  reserve _ _ _ _ into n _ _ len to_ names := by
    refine Eq.trans ?_ ((udp_reserve_eq into n len to_ names).trans
      (by rw [answerOf_eq, udpSendError_eq, loanReturned_eq]; rfl))
    simp only [nativeData, udpReserve, loanReturned_eq]
  commit _ _ _ n _ _ names := (udp_commit_eq n names).trans (by rw [answerOf_eq, udpSendError_eq]; rfl)
  sendBroadcast _ n socket port data :=
    (send_broadcast_eq n socket port data).trans (by rw [answerOf_eq, udpSendError_eq]; rfl)
  ofEndpoint := to_endpoint_eq
  ofPair := to_pair_eq
  ofUdpTo := to_udp_to_eq

/-- Each call of `net` that reads, takes or sends octets or a datagram is the stack's call its
documentation names, on every network and every socket. -/
theorem data_calls_are_the_stacks : DataCallsAreTheStacks := ⟨stream_meets, datagrams_meet⟩

#print axioms data_calls_are_the_stacks

end NetAccept
