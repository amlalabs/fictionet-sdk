import StackProofs.Top.Glue.UdpStackHolds
import StackProofs.Top.Glue.PollReturnsIp
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import UdpLayer.Top.Holds
import IpLayer.Top.Admission.Takes

/-! # The send check returns on every state whose IP and Link read

`holds_source_returns`: `Stack.holds_source` returns while IP's two address counts fit
their places, which `IpTablesRead` says. `unheld_returns`: so does the native `unheld`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerRfc

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem holds_source_returns {st : stackOn! lm im} (reads : IpTablesRead st.ip) (loc : addresses.Address) :
    ∃ b, Stack.holds_source lm.mem im.mem st loc = ok b := by
  have view := ipAdmissionView_reads st.ip.host reads.bounds.v4Len reads.bounds.v6Len
  have zeros := UdpLayerTop.holds_returns
    (fictionet_layer_udp.memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList
      (Array.Insts.CoreConvertAsRefSlice U32 4#usize) (Array.Insts.CoreConvertAsRefSlice U128 4#usize))
    { v4 := Array.repeat 4#usize 0#u32, v6 := Array.repeat 4#usize 0#u128, any_ip := st.ip.host.config.any_ip }
    0#u32 0#u128 ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ loc
  obtain ⟨r, hr⟩ := zeros
  unfold Stack.holds_source fictionet_layer_ip.Ip.any_ip
  cases loc <;> simp only [lift, Std.bind_ok, view.holds4_run, view.holds6_run, hr] <;> split <;> exact ⟨_, rfl⟩

/-- The send check returns while IP's tables read. -/
theorem unheld_returns {st : stackOn! lm im} (reads : IpTablesRead st.ip) (loc : addresses.Address) :
    ∃ u, sockets.udp_calls.unheld lm.mem im.mem st loc = ok u :=
  unheld_returns_of_holds (holds_source_returns reads loc).choose_spec

end StackGlue.Poll
