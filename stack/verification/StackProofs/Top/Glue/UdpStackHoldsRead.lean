import StackProofs.Top.Glue.UdpStackHolds
import StackProofs.Top.Glue.PollReturnsIp
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollAnyIpTakes
import UdpLayer.Top.Holds

/-! # The send check returns on every state whose IP reads

`holds_source_returns`: `Stack.holds_source` returns while IP's two address counts fit
their places, which `IpTablesRead` says. `unheld_eq`: the native `unheld` is then the
negation of `udpStackHolds`. -/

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

/-- The native `unheld` is the negation of `udpStackHolds` on every state whose IP reads. -/
theorem unheld_eq {st : Stack R MB} (reads : IpTablesRead st.ip) (loc : addresses.Address) :
    sockets.udp_calls.unheld st loc = ok (!udpStackHolds st loc) := by
  obtain ⟨b, hb⟩ := holds_source_returns reads loc
  unfold sockets.udp_calls.unheld udpStackHolds
  rw [unspecified_eq, Std.bind_ok, hb, Result.match.ok]
  cases (toAddress loc).zero <;> simp

end StackGlue.Poll
