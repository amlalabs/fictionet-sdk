import IpWork.Loops.NextHop
import IpWork.Loops.Direct
import IpWork.AddressCalls
import FictionetLayerIpCounted.Host_kept_hop4
import FictionetLayerIpCounted.Host_next_hop4_for_at
import FictionetLayerIpCounted.Host_routes4_by
import FictionetLayerIpCounted.Host_next_hop6_at_loop

/-! # Work of routing lookups -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.Host.next_hop4_v4_at
counted_work fictionet_layer_ip.Counted.Host.next_hop6_at
counted_work fictionet_layer_ip.Counted.Host.is_direct4_at
counted_work fictionet_layer_ip.Counted.Host.is_direct4
counted_work fictionet_layer_ip.Counted.Host.routes4_by
counted_work fictionet_layer_ip.Counted.Host.kept_hop4

namespace fictionet_layer_ip.Counted

/-- The first hop of an IPv4 path, by its Redirect or by the routes. -/
theorem Host.next_hop4_for_at.work {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (source destination : U32) (tos : U8) (now : U64) :
    Bounded (Host.next_hop4_for_at mem self source destination tos now)
      (32 + routes.is_unicast4.cost + 14 * self.v4_len.val + 9 * self.routes4_len.val) := by
  unfold Host.next_hop4_for_at
  bound_done_split

end fictionet_layer_ip.Counted
