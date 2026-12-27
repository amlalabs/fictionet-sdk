import IpWork.ReadV4
import IpWork.ReadV6Helpers
import FictionetLayerIpCounted.v6_transport
import FictionetLayerIpCounted.v4_Host_acquired4_loop
import FictionetLayerIpCounted.v6_held
import FictionetLayerIpCounted.v4_acquired

/-! # Work from independently composed read helpers

For the second reader, the decode cost is still explicit. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.v4.taken_ingress
counted_work fictionet_layer_ip.Counted.v4.acquired

namespace fictionet_layer_ip.Counted

theorem v6.held_work_from_decode
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8) (D : Nat)
    (hDecode : Bounded (fictionet_proto_ip.Counted.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit) D) :
    Bounded (v6.held cast unit) (D + 5000 + 500 * unit.length) := by
  unfold v6.held
  bound_done_split

end fictionet_layer_ip.Counted
