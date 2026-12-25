import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import IpLayer.Top.Rfc.PreparedRefusal
import IpLayer.Lemmas.Send.HeaderSpecV4
import IpLayer.Lemmas.Id4.SentCounted

/-! What IP's `header` and `headerRefusal` answer is what its host answers. -/

open Aeneas Aeneas.Std Result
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

variable {R MB : Usize}

theorem configured_headerRefusal_ok (s : StackDriven.IpState R MB)
    (len : Usize) (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool) :
    ∃ g, Machines.Calls.headerRefusal (ipLayer R MB) s len selected f = ok g ∧
      sendRefusalOf g = sendRefusalOf f := by
  cases selected with
  | false => exact ⟨f, rfl, rfl⟩
  | true =>
    cases f with
    | TooLarge limit =>
      obtain ⟨payloadLimit, effect, _⟩ := prepared_size_refusal_rfc (ipMem R MB) s limit len
      exact ⟨.TooLarge payloadLimit, effect, rfl⟩
    | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => exact ⟨_, rfl, rfl⟩

theorem layer_header_of_host {s : StackDriven.IpState R MB} {rq : IpSend U32 Unit} {o}
    (h : Host.header_for (ipMem R MB) s.host rq = ok o) :
    (ipLayer R MB).header s rq = ok (o, s) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (ipMem R MB) s rq = _
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  rw [h, bind_ok]

end ConfiguredHeaderV4

#print axioms configured_headerRefusal_ok
#print axioms layer_header_of_host

end StackGlue.Poll
