import IpWork.VersionReadWork
import IpWork.NestedAddressCalls
import IpWork.V4DeliveryCapacity
import IpWork.V4FragmentActual
import FictionetLayerIp.Groups.v4_arrive
import FictionetLayerIpCounted.v4_arrive

/-! # Composition from checked input and storage dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

noncomputable def v4.arriveBound (n bytes count size len v4 r4 g4 v6 r6 _g6 slots : Nat) : Nat :=
  20000 + 2000 * bytes + 100 * v4 +
    v4 * (40 + 4 * r4 + 2 * g4 + 2 * v4) + (40 + 4 * r4 + 2 * g4 + 2 * v4) +
    (20000 + 1000 * n + 1000 * bytes + 100 * count +
      expiryBound n count size v4 r4 g4 v6 r6 slots +
      fictionet_layer_ip.Counted.v4.reassembledBound n count size (len + (count + 1)) v4 r4 g4) +
    (100100 + 5000 * (size + bytes) + 1000 * (v4 + r4) +
      len * icmp.Icmp.dropRound +
      2 * len * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost))

theorem v4.arrive_actual_work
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
  (link : fictionet_interface_packets.LinkCast) (p : Slice Std.U8) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (fits : ip.host.icmp.len.val ≤ ip.host.icmp.count.val) :
    Bounded (v4.arrive memoryMemoryInst ip now link p)
      (v4.arriveBound N p.length ip.reasm.count.val ip.host.icmp.size.val ip.host.icmp.len.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val
        ip.host.routes6_len.val ip.host.groups6_len.val ip.host.icmp.count.val) := by
  have hFrag := fun t l bytes => v4.fragment_actual_work memoryMemoryInst ip t l bytes N hRead hMut fits
  unfold v4.arrive v4.arriveBound
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
