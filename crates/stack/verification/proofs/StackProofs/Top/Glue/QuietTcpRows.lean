import StackProofs.Top.Glue.LoopQuiet
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollEgress

/-! # TCP rows after the quiet point of a poll -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp : Bool} {now : fictionet_core.Time} {mid out : p.State}

private theorem quiet_tcp_polled {asked marked : Bool} {answer : Bool × Bool}
    (settled : (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok (answer, out)) :
    EgressTcpPolled p.tcp mid.ifaceState mid.sockets out.ifaceState out.sockets := by
  rcases EgressEnd.settle_ran settled with ⟨turn, _⟩ | ⟨impossible, _⟩
  · cases turn with
    | turn => exact .of_tcp rfl rfl
    | told _ _ told => exact ⟨rfl, fun _ => socket_unblocked_tcp_polled p.storage.tcpLayer.rows told⟩
  · exact impossible.2.elim nofun nofun

/-- The resumed egress uses the same clock for its TCP calls. -/
theorem LoopAfter.tcp_polled (run : LoopAfter p isIp now mid out) :
    EgressTcpPolled p.tcp mid.ifaceState mid.sockets out.ifaceState out.sockets := by
  cases run with
  | ends settled => exact quiet_tcp_polled settled
  | again settled rest =>
    exact (quiet_tcp_polled settled).trans
      (resume_egress_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries rest.ran)

end StackGlue.Poll
