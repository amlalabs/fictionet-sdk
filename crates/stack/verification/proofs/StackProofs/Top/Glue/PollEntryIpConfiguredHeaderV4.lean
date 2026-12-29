import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import IpLayer.Top.Rfc.PreparedRefusal

/-! What IP's `header` and `headerRefusal` answer is what its host answers. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredHeaderV4

variable {im : IpMemory}

theorem configured_headerRefusal_ok (s : StackDriven.IpState im)
    (len : Usize) (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool) :
    ∃ g, Machines.Calls.headerRefusal (ipLayer im) s len selected f = ok g ∧
      sendRefusalOf g = sendRefusalOf f := by
  cases selected with
  | false => exact ⟨f, rfl, rfl⟩
  | true =>
    cases f with
    | TooLarge limit =>
      obtain ⟨payloadLimit, effect, _⟩ := prepared_size_refusal_rfc (ipMem im) s limit len
      exact ⟨.TooLarge payloadLimit, effect, rfl⟩
    | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => exact ⟨_, rfl, rfl⟩

theorem layer_header_of_host {s : StackDriven.IpState im} {rq : IpSend U32 Unit} {o}
    (h : Host.header_for (ipMem im) s.host rq = ok o) :
    (ipLayer im).header s rq = ok (o, s) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (ipMem im) s rq = _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  rw [h, bind_ok]

end ConfiguredHeaderV4

end StackGlue.Poll
