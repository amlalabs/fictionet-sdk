import NetProofs.Acceptance.OpenCalls
import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable
import StackProofs.Top.Glue.PollReturnsTcpHost

/-! # A new handle named no socket before -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- A handle whose row was free, or was not there, named no socket: a free row has the tag 0. -/
theorem no_tcp {p : PublicProfile} {n : NetOf p} {h : sockets.TcpHandle}
    (counted : TcpEntriesCounted p.tcp n.sockets.tcp) (tag : h.tag ≠ 0#u64)
    (free : StackEffect.TcpRowOpen p.tcp n.sockets.tcp h) : NoTcp n h := by
  obtain ⟨_, read, _, blank⟩ := counted.read
  refine tcpSockets_status_err_of_row_of_err (tcpSockets_row_of_err_of_ne read fun e there same => ?_)
  have zero : e.tag = 0#u64 := blank _ e there (by rw [free.free read there]; exact fun h => nomatch h)
  exact tag (same.symm.trans zero)

end NetAccept
