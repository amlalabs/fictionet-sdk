import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.V6.Reasm.Turns6

/-! # A packet put together from fragments that is a fragment itself -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The packet that `v6.reassembled` puts together from the finished slot `i` is a fragment itself: the packet `made`
with its fields `h`, the table `r` with it in the slot, and the table `r1` with the slot freed. -/
structure V6MadeFragment
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (i : Usize)
    (k : FictionetSpec.Ip.Host.Key) (entry : FictionetSpec.Ip.Host.Reassembly)
    (r r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cast : fictionet_interface_packets.LinkCast)
    (made : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) : Prop where
  run : v6.reassembled mem s now i = (do
    let (next, ip) ← v6.nested mem { s with reasm := r } now i cast h at_f
    ok ((.Done, next), ip))
  wf : ReasmWf mem r
  inside : i.val < r.count.val
  used : IpLayerMoves.SlotUsed mem r.slots i.val
  not_held : r.holding.val ≠ i.val
  unit : reasm.Reassembly.unit mem r i = ok made
  freed : reasm.Reassembly.free mem r i = ok r1
  decoded : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes made =
    ok (.Ok h)
  tail : h.tail = .Fragment at_f
  long : 40 ≤ made.length
  version : v6Version (wire made.val) = 6
  addressed : Addressed6 cfg (wire made.val)
  source : h.source.val = v6Src (wire made.val)
  destination : h.destination.val = v6Dst (wire made.val)
  completes : Completes6 k entry (wire made.val) (cast != .Unicast)

end IpLayerV6
