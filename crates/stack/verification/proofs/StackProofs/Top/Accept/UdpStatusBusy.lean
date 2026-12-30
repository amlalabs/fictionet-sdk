import StackProofs.Top.Glue.DatagramsWait
import StackProofs.Top.Glue.PollReturnsUdpReceive
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpStatus
import StackProofs.Top.Glue.PollWakeInTime
import UdpLayer.Top.QueueNotEmpty

/-! # The wake while a socket has octets to send and UDP waits for nothing -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {handle : sockets.UdpHandle}
  {status : sockets.udp.UdpStatus} {wake : U64}

theorem PublicWakeInTime.at_once (inTime : PublicWakeInTime p state m wake) (reached : PublicReached p state m)
    (timed : DatagramsWait p state.ifaceState.stack state.sockets)
    (free : state.sockets.udp.udp.deferred_at = core.num.U64.MAX)
    (ran : sockets.udp_calls.UdpSockets.status p.udp state.sockets.udp handle = ok (.Ok status))
    (queued : 0 < status.send_queue.val) : wake.val = 0 := by
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran with
  | missing => exact absurd queued (Nat.lt_irrefl 0)
  | socket slot _ row _ _ _ _ _ _ _ _ at_ _ tx _ count =>
    have some_ := UdpLayerTop.queue_not_empty tx (count ▸ queued)
    have none_ : row.waiting = 0#usize := by
      by_contra waits
      exact (timed 0#u64).timed slot row at_.rowAt waits free
    refine inTime.udp slot row ⟨udp_row_inside p.storage.udpLayer.rows reached.udp.carrier.table.rowCount at_.rowAt, at_.rowAt,
      fun empty => ?_⟩ ?_
    · rw [empty] at some_
      exact absurd some_ (Nat.lt_irrefl 0)
    · rw [none_]
      exact some_

#print axioms PublicWakeInTime.at_once

end StackGlue.Poll
