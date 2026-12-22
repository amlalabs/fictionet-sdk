import IpLayer.Lemmas.Host.TakenSource4
import IpLayer.Lemmas.Host.BroadcastHop4

/-! What `Host::is_direct4`, `Host::next_hop4_for_at` and `Host::next_hop6_at` read of the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem is_direct4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (s d : U32) :
    Host.is_direct4 mem a s d = Host.is_direct4 mem b s d := by
  unfold Host.is_direct4
  simp only [same.v4, same.v4_len, any_ip_ours4_reads mem same, holds4_reads mem same, on_arrival_net_reads mem same]

theorem next_hop4_for_at_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b)
    (s d : U32) (tos : U8) (now : U64) :
    Host.next_hop4_for_at mem a s d tos now = Host.next_hop4_for_at mem b s d tos now := by
  unfold Host.next_hop4_for_at
  simp only [is_direct4_reads mem same, gateway4_hop_reads mem same, same.config, same.routes4, same.routes4_len,
    same.redirect4_set, same.redirect4_src, same.redirect4_dst, same.redirect4_tos, same.redirect4_gw]

theorem next_hop6_at_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b)
    (d : U128) (now : U64) : Host.next_hop6_at mem a d now = Host.next_hop6_at mem b d now := by
  unfold Host.next_hop6_at
  simp only [same.config, same.v6, same.v6_len, same.routes6, same.routes6_len]

end IpLayerHost
