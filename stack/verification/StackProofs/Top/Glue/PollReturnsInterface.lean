import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollNetTraceStationCall

/-! # The interface's setters and reads return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- Nine setters and reads are one step of the translation: they return at any state. -/
theorem PublicAsk.setAddressing_returns (addressing : iface.Addressing) :
    (PublicAsk.setAddressing addressing : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.setReceiveLimit_returns (limit : Usize) :
    (PublicAsk.setReceiveLimit limit : PublicAsk p).Returns before := by
  unfold PublicAsk.Returns Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit
  simp only [Std.bind_ok]
  exact ⟨_, rfl⟩

theorem PublicAsk.setReassemblyTimeout_returns (ms : U64) :
    (PublicAsk.setReassemblyTimeout ms : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readMedium_returns : (PublicAsk.readMedium : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readReceiveLimit_returns : (PublicAsk.readReceiveLimit : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readReassemblyTimeout_returns : (PublicAsk.readReassemblyTimeout : PublicAsk p).Returns before :=
  ⟨_, rfl⟩

theorem PublicAsk.readAnyIp_returns : (PublicAsk.readAnyIp : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.deviceIpMtu_returns : (PublicAsk.deviceIpMtu : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readNow_returns : (PublicAsk.readNow : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.readAddressing_returns : (PublicAsk.readAddressing : PublicAsk p).Returns before := ⟨_, rfl⟩

theorem PublicAsk.sourceFor_returns (remote : addresses.Address) :
    (PublicAsk.sourceFor remote : PublicAsk p).Returns before := by
  have reads := public_context_reads before.ifaceState
  cases remote with
  | V4 octets => exact ⟨_, reads.source4 octets⟩
  | V6 octets =>
    by_cases zero : core.num.U128.from_be_bytes octets = 0#u128
    · exact ⟨_, reads.source6Unspecified octets zero⟩
    · obtain ⟨_, run, _⟩ := reads.source6 octets zero
      exact ⟨_, run⟩

theorem PublicAsk.directedBroadcast_returns (remote : U32) :
    (PublicAsk.directedBroadcast remote : PublicAsk p).Returns before :=
  ⟨_, (public_context_reads before.ifaceState).broadcast remote⟩

/-- The field `net` keeps beside the stack may be anything. -/
theorem PublicAsk.setHardwareAddr_returns (hardware wanted : NetHardwareAddress) :
    (PublicAsk.setHardwareAddr hardware wanted : PublicAsk p).Returns before := by
  obtain ⟨answer, after, kept, ran⟩ := netStationCall_returns before hardware wanted
  exact ⟨kept, answer, after, ran⟩

#print axioms PublicAsk.setAddressing_returns
#print axioms PublicAsk.setReceiveLimit_returns
#print axioms PublicAsk.setReassemblyTimeout_returns
#print axioms PublicAsk.readMedium_returns
#print axioms PublicAsk.readReceiveLimit_returns
#print axioms PublicAsk.readReassemblyTimeout_returns
#print axioms PublicAsk.readAnyIp_returns
#print axioms PublicAsk.deviceIpMtu_returns
#print axioms PublicAsk.readNow_returns
#print axioms PublicAsk.readAddressing_returns
#print axioms PublicAsk.sourceFor_returns
#print axioms PublicAsk.directedBroadcast_returns
#print axioms PublicAsk.setHardwareAddr_returns

end StackGlue.Poll
