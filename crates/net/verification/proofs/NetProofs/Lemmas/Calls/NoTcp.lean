import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.TcpNames
import StackProofs.Top.Glue.PollReturnsTcpHost

/-! # A new handle named no socket before -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- A handle whose row was free named no socket: such a row has the tag 0. -/
theorem no_tcp {p : PublicProfile} {n left : NetOf p} {h : sockets.TcpHandle}
    (counted : TcpEntriesCounted p.tcp n.sockets.tcp) (opened : TcpOpened n.sockets.tcp left.sockets.tcp h) :
    NoTcp n h := by
  obtain ⟨entries, old, read, was, free⟩ := opened.free
  obtain ⟨held, readHeld, _, blank⟩ := counted.read
  cases Library.ok_inj (readHeld.symm.trans read)
  have zero : old.tag = 0#u64 := blank _ old was (by rw [free]; exact fun h => nomatch h)
  refine tcpSockets_status_err_of_row_of_err (tcpSockets_row_of_err_of_ne read fun e there tag => ?_)
  cases there.symm.trans was
  exact opened.names.tag (tag.symm.trans zero)

end NetAccept
