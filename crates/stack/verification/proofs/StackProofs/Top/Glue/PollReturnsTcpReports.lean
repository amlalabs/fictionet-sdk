import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsReturns
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import TcpLayer.Top.Calls.IoAnswersCore

/-! # The TCP report reads, and the octets written into the send room: the calls return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicAsk.takeTcpIcmpError_returns (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) :
    (PublicAsk.takeTcpIcmpError handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_take_icmp_error]
  obtain ⟨answer, after, run, _⟩ := tcpSockets_take_icmp_error_returns p.storage.tcpEntries before.sockets.tcp handle
  exact ⟨answer, after, run⟩

theorem PublicAsk.takeAbandoned_returns (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) :
    (PublicAsk.takeAbandoned handle minted : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_take_abandoned]
  obtain ⟨answer, after, run, _⟩ := tcpSockets_take_abandoned_returns p.storage.tcpEntries before.sockets.tcp handle
  exact ⟨answer, after, run⟩

theorem PublicReached.tcpSendWritten_returns (reached : PublicReached p before model) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (count : Usize) :
    (PublicAsk.tcpSendWritten handle minted count : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_send_written]
  have rings : TcpSendRingsWf p.storage.tcpLayer before.sockets.tcp :=
    fun _ _ read owned => (TcpTop.row_wf_of_rel reached.tcp.1 read owned).1
  obtain ⟨answer, after, run, _⟩ :=
    tcpSockets_send_written_returns p.storage.tcpLayer p.storage.tcpEntries rings handle count
  exact ⟨answer, after, run⟩

#print axioms PublicAsk.takeTcpIcmpError_returns
#print axioms PublicAsk.takeAbandoned_returns
#print axioms PublicReached.tcpSendWritten_returns

end StackGlue.Poll
