import StackProofs.Top.Glue.PollAnyIpSender4Built
import StackProofs.Top.Glue.PollNativeIpAdmissionStack

/-! What the stack's host reads of its configuration, addresses and routes, on its invariant. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState im} {q : Whole.State}

/-- The stack's reading under the native invariant. -/
theorem IpNativeEvolvedInv.sender_reads (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    IpAdmissionReads (ipMem im) s.host (ipAdmissionView s.host) ∧
    (ipAdmissionView s.host).config = c ∧
    (ipAdmissionView s.host).addresses4 = e4 ∧
    (ipAdmissionView s.host).tried4 = r4 := by
  obtain ⟨addrs, read, fits, taken⟩ := inv.addr4
  obtain rfl : addrs = s.host.v4.to_slice := (Library.ok_inj read).symm
  obtain ⟨addrs6, read6, fits6, _⟩ := inv.addr6
  obtain rfl : addrs6 = s.host.v6.to_slice := (Library.ok_inj read6).symm
  exact ⟨ipAdmissionView_reads s.host (by simpa using fits) (by simpa using fits6), inv.cfgEq,
    by simpa [ipAdmissionView] using taken, inv.routes4_tried⟩

end StackGlue.Poll
