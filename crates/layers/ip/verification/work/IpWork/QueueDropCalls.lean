import IpWork.Loops.QueueDrop
import FictionetLayerIpCounted.Ip_unreachable

/-! # Work of dropping the messages for a hop that has no link address -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem Ip.unreachable_work (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (waits : icmp.Icmp.Waits mem self.host.icmp)
    (hop : fictionet_core.addresses.Address) :
    Bounded (Ip.unreachable mem self hop) (100 + self.host.icmp.len.val * icmp.Icmp.dropToRound) := by
  have drop := icmp.Icmp.drop_to.work waits hop
  unfold Ip.unreachable
  bound_done_split

end fictionet_layer_ip.Counted
