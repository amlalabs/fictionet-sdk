import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleReached
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSecondSend
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecyclePeerFin
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRowCloses
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleClosedRead

/-! # One TCP connection to either of its two ends

`full_echoed` and `rearmed_echoed` give all of `Runs` but the end with octets unread, and the state from
which that end begins. Its four parts follow one another from there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- From the state after the echo, the end with octets unread. -/
theorem RunsEchoed.runs {rows : Usize} {listens : Bool} {sources : fictionet_layer_link.Sources}
    {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32} {tcpKey : Std.Array U8 32#usize} {serverPort clientPort : U16}
    {scratch out : Slice U8} (distinct : serverPort ≠ clientPort) (outFits : 6 ≤ out.length)
    (run : RunsEchoed rows listens sources ports ipv4Ids id tcpKey serverPort clientPort scratch out) :
    Runs rows listens sources ports ipv4Ids id tcpKey serverPort clientPort scratch out := by
  obtain ⟨iface0, ss, start, o, listener, open_, rearm, e, started, opened, listens_, facts, ended_, _, still, ⟨echoed⟩⟩ := run
  obtain ⟨_, _, ⟨send⟩, ⟨after⟩⟩ := second_send distinct echoed
  exact ⟨iface0, ss, start, o, listener, open_, rearm, e, started, opened, listens_, facts, ended_,
    unread_end_of_parts peer_fin_runs row_closes_runs closed_read_runs distinct listener out outFits still send after⟩

/-- Two rows: the accept finds the table full. -/
theorem tcp_loopback_full_runs (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) (scratch out : Slice U8)
    (scratchFits : 6 ≤ scratch.length) (outFits : 6 ≤ out.length) :
    Runs 2#usize false sources ports ipv4Ids id tcpKey serverPort clientPort scratch out :=
  (full_echoed sources ports ipv4Ids id tcpKey serverPort clientPort serverNonzero clientNonzero distinct scratch out scratchFits
    outFits).runs distinct outFits

/-- Three rows: the listener listens again on the third. -/
theorem tcp_loopback_rearmed_runs (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) (scratch out : Slice U8)
    (scratchFits : 6 ≤ scratch.length) (outFits : 6 ≤ out.length) :
    Runs 3#usize true sources ports ipv4Ids id tcpKey serverPort clientPort scratch out :=
  (rearmed_echoed sources ports ipv4Ids id tcpKey serverPort clientPort serverNonzero clientNonzero distinct scratch out scratchFits
    outFits).runs distinct outFits

#print axioms RunsEchoed.runs
#print axioms tcp_loopback_full_runs
#print axioms tcp_loopback_rearmed_runs

end StackGlue.Poll.TcpLoopback
