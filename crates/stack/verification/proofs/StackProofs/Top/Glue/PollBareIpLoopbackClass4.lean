import IpLayer.Top.Admission.ToItself4
import StackProofs.Top.Glue.PollBareIpLoopbackAddress

/-! What IP makes of a packet from the address of the bare IP loopback host to itself. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev addr := bareIpLoopbackCidr.address

/-- Native IPv4 classification accepts the configured local address as both
source and destination on the loopback host. -/
theorem bare_ip_loopback_classify_ipv4 {im : IpMemory} (h : StackHost im)
    (count : h.v4_len = 1#usize) (head : h.v4.val[0]? = some bareIpLoopbackCidr)
    (loopback : h.config.loopback = true) :
    v4.Host.addressed4 (ipMem im) h addr addr .Unicast = ok .Ours :=
  IpLayerTop.addressed4_to_itself (addresses := h.v4.to_slice) rfl count (by rwa [Array.val_to_slice]) rfl (by decide) loopback

end StackGlue.Poll
