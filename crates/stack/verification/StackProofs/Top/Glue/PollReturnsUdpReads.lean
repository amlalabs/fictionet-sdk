import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicReachedSettingsSource
import StackProofs.Top.Glue.PollPublicSocketObservationsUdp

/-! # The reads of a UDP socket return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

private theorem queues (reached : PublicReached p before model) : UdpQueuesRead p.udp before.sockets.udp :=
  udpQueuesRead_of_source_history p.storage.udpLayer reached.udp.carrier.rows

theorem PublicAsk.udpOptions_returns (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) :
    (PublicAsk.udpOptions handle minted : PublicAsk p).Returns before := by
  obtain ⟨answer, run, _⟩ := udpSockets_options_returns p.storage.udpEntries before.sockets.udp handle
  exact ⟨answer, run⟩

theorem PublicReached.udpStatus_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.udpStatus handle minted : PublicAsk p).Returns before := by
  obtain ⟨answer, run, _⟩ := udpSockets_status_returns p.storage.udpEntries p.storage.udpLayer (queues reached) handle
  exact ⟨answer, run⟩

theorem PublicReached.udpPeek_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.udpPeek handle minted : PublicAsk p).Returns before := by
  obtain ⟨answer, run, _⟩ := udpSockets_peek_returns p.storage.udpEntries p.storage.udpLayer (queues reached) handle
  exact ⟨answer, run⟩

theorem PublicReached.udpPeekOptions_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.udpPeekOptions handle minted : PublicAsk p).Returns before := by
  obtain ⟨answer, run, _⟩ :=
    udpSockets_peek_options_returns p.storage.udpEntries p.storage.udpLayer (queues reached) handle
  exact ⟨answer, run⟩

theorem PublicReached.udpPeekSlice_returns (reached : PublicReached p before model) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) (out : Slice U8) :
    (PublicAsk.udpPeekSlice handle minted out : PublicAsk p).Returns before := by
  obtain ⟨answer, filled, run, _⟩ :=
    udpSockets_peek_slice_returns p.storage.udpEntries p.storage.udpLayer (queues reached) handle out
  exact ⟨answer, filled, run⟩

#print axioms PublicAsk.udpOptions_returns
#print axioms PublicReached.udpStatus_returns
#print axioms PublicReached.udpPeek_returns
#print axioms PublicReached.udpPeekOptions_returns
#print axioms PublicReached.udpPeekSlice_returns

end StackGlue.Poll
