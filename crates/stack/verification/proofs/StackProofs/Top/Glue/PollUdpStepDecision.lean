import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollTcpFallbackPrep

/-! Classify the native UDP step by the actual UDP, IP and Link
prepare results, before matching its ordered calls against the join. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- IP header decisions use the native input IP state. -/
theorem udp_ip_header_keeps_state
    {s next : StackDriven.IpState im} {request : IpSend U32 fictionet_interface_datagrams.Leading}
    {answer : layer.Sending (Frame U32) SendRefusal}
    (header : (ipLayer im).header s request = ok (answer, next)) : next = s := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
    (ipMem im) s request = _ at header
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header at header
  obtain ⟨_, _, returned⟩ := Library.bind_ok_inv header
  exact (Library.ok_pair_inj returned).2.symm

/-- A ready Ethernet Link decision always uses the native header length
and minimum frame size. -/
theorem udp_ethernet_link_offer_size {link next : lm.State} {req : Frame U32}
    {header : layer.Header (Std.Array U8 6#usize)}
    (medium : link.medium = .Ethernet)
    (read : Link.prepare_header lm.mem link req = ok (.Now header, next)) :
    header = ⟨HEADER, header.requested, MIN_FRAME⟩ := by
  rcases header with ⟨len, mac, least⟩
  have linkHeader := (LinkEffect.send_to_header_now lm.mem link next req len least mac read).2
  have answer := LinkEffect.header_answer_of_ok lm.mem link next req _ linkHeader
  cases (LinkEffect.header_effect lm.mem link req _).mp answer with
  | bare _ _ bare =>
    rw [medium] at bare
    cases bare
  | v4 _ _ _ run => cases run; rfl
  | v6 _ _ _ _ run => cases run; rfl

#print axioms udp_ip_header_keeps_state
#print axioms udp_ethernet_link_offer_size
end StackGlue.Poll
