import IpWork.VersionReadWork
import IpWork.NestedAddressCalls
import FictionetLayerIp.Groups.v4_arrive
import FictionetLayerIp.Groups.v4_deliver
import FictionetLayerIp.Groups.v4_fragment
import FictionetLayerIpCounted.v4_arrive
import FictionetLayerIpCounted.v4_deliver
import FictionetLayerIpCounted.v4_fragment

/-! # Version-specific composition from actual reader and table bounds

Only the two remaining storage mutation subcalls have supplied costs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.arrive_work_from_branches
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (ip : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (link : fictionet_interface_packets.LinkCast) (p : Slice Std.U8) (D F : Nat)
    (hD : ∀ host t h arrived d, Bounded (v4.deliver memoryMemoryInst host t h arrived d) D)
    (hF : ∀ st t l bytes, Bounded (v4.fragment memoryMemoryInst st t l bytes) F) :
    Bounded (v4.arrive memoryMemoryInst ip now link p)
      (20000 + 2000 * p.length + 100 * ip.host.v4_len.val +
        ip.host.v4_len.val * (40 + 4 * ip.host.routes4_len.val + 2 * ip.host.groups4_len.val + 2 * ip.host.v4_len.val) + (40 + 4 * ip.host.routes4_len.val + 2 * ip.host.groups4_len.val + 2 * ip.host.v4_len.val) + D + F) := by
  unfold v4.arrive
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
