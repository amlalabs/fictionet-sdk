import StackProofs.Top.Glue.UdpStackHolds
import LinkLayer.Top.Nd.AssignedSource
import StackProofs.Top.Glue.PollReturnsIp
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollAnyIpTakes
import UdpLayer.Top.Holds

/-! # The send check returns on every state whose IP and Link read

`holds_source_returns`: `Stack.holds_source` returns while IP's two address counts fit
their places, which `IpTablesRead` says. `unheld_returns`: so does the native `unheld`,
when Link's own addresses fit theirs too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem holds_source_returns {st : Stack R MB} (reads : IpTablesRead st.ip) (loc : addresses.Address) :
    ∃ b, Stack.holds_source st loc = ok b := by
  have view := ipAdmissionView_reads st.ip.host reads.bounds.v4Len reads.bounds.v6Len
  have zeros := UdpLayerTop.holds_returns
    (fictionet_layer_udp.memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList
      (Array.Insts.CoreConvertAsRefSlice U32 4#usize) (Array.Insts.CoreConvertAsRefSlice U128 4#usize))
    { v4 := Array.repeat 4#usize 0#u32, v6 := Array.repeat 4#usize 0#u128, any_ip := st.ip.host.config.any_ip }
    0#u32 0#u128 ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ loc
  obtain ⟨r, hr⟩ := zeros
  unfold Stack.holds_source fictionet_layer_ip.Ip.any_ip
  cases loc with
  | V4 u =>
    simp only [lift, Std.bind_ok, view.holds4_run, hr]
    exact ⟨_, rfl⟩
  | V6 u =>
    simp only [lift, Std.bind_ok, view.holds6_run, hr]
    exact ⟨_, rfl⟩

/-- The send check returns while IP's tables read and Link's own addresses fit their places. -/
theorem unheld_returns {st : Stack R MB} (reads : IpTablesRead st.ip) (own : st.link.nd.own_len.val ≤ 4)
    (loc : addresses.Address) : ∃ u, sockets.udp_calls.unheld st loc = ok u := by
  obtain ⟨_, held⟩ := holds_source_returns reads loc
  obtain ⟨_, assigned, _⟩ := LinkLayerNdBridge.nd_assigned_source_spec st.link.nd own
  exact unheld_returns_of_reads held assigned

end StackGlue.Poll
