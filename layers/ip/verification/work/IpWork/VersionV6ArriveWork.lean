import IpWork.VersionOtherReads
import IpWork.NestedAddressCalls
import IpWork.DecodeProgress
import IpWork.SettlementFrame
import FictionetLayerIpCounted.v6_solicited_node
import FictionetLayerIpCounted.v6_arrive

/-! # Version work from actual reader and table costs -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v6.arrive_work_from_branches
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
  (link : fictionet_interface_packets.LinkCast) (p : Slice Std.U8) (D F G : Nat)
    (hD : ∀ host t h link fragments d,
      Bounded (v6.deliver memoryMemoryInst host t h link fragments d) D)
    (hF : ∀ st t cast bytes h atF,
      Bounded (v6.gather memoryMemoryInst st t cast bytes h atF) F)
    (hG : ∀ host t cast bytes problem,
      Bounded (v6.parameter memoryMemoryInst host t cast bytes problem) G) :
    Bounded (v6.arrive memoryMemoryInst ip now link p)
      (20000 + 2000 * p.length + fictionet_proto_ip.Counted.decodeInputBound p.length +
       ip.host.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
        icmp.Icmp.front.cost + icmp.Icmp.pop.cost) +
       ip.host.v6_len.val * (40 + 2 * ip.host.groups6_len.val + 4 * ip.host.routes6_len.val + 2 * ip.host.v6_len.val) +
       (40 + 2 * ip.host.groups6_len.val + 4 * ip.host.routes6_len.val + 2 * ip.host.v6_len.val) + D + F + G) := by
  have hDecode := fictionet_proto_ip.Counted.ipv6.decode.work p
  have hs₁ : ∀ h t out c, (Host.settle_owed memoryMemoryInst h t).run = ok (out, c) → out.v6_len = h.v6_len :=
    fun h t out c eq => (Host.settle_owed_sizes memoryMemoryInst h t eq).1
  have hs₂ : ∀ h t out c, (Host.settle_owed memoryMemoryInst h t).run = ok (out, c) → out.routes6_len = h.routes6_len :=
    fun h t out c eq => (Host.settle_owed_sizes memoryMemoryInst h t eq).2.1
  have hs₃ : ∀ h t out c, (Host.settle_owed memoryMemoryInst h t).run = ok (out, c) → out.groups6_len = h.groups6_len :=
    fun h t out c eq => (Host.settle_owed_sizes memoryMemoryInst h t eq).2.2
  unfold v6.arrive
  bound_walk_split
  all_goals
    bound_prep
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
