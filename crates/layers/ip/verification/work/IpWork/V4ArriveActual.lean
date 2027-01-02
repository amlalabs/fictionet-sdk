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

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

noncomputable def v4.arriveBound (n bytes count len v4 r4 g4 v6 r6 _g6 slots : Nat) : Nat :=
  20000 + 2000 * bytes + 100 * v4 +
    v4 * (40 + 4 * r4 + 2 * g4 + 2 * v4) + (40 + 4 * r4 + 2 * g4 + 2 * v4) +
    (20000 + 1000 * n + 1000 * bytes + 100 * count +
      expiryBound n count v4 r4 g4 v6 r6 slots +
      fictionet_layer_ip.Counted.v4.reassembledBound n count (len + (count + 1)) v4 r4 g4) +
    (100100 + 5000 * bytes + 1000 * (v4 + r4) + roomForAnswerBound len +
      2 * len * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost))

theorem v4.arrive_actual_work
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64)
  (link : fictionet_interface_packets.LinkCast) (p : Slice Std.U8) (N : Nat)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v4.arrive mem ip now link p)
      (v4.arriveBound N p.length ip.reasm.count.val ip.host.icmp.len.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val
        ip.host.routes6_len.val ip.host.groups6_len.val ip.host.icmp.count.val) := by
  have hFrag := fun t l bytes => v4.fragment_actual_work mem ip t l bytes N hRead hMut waits
  have hDeliver := v4.deliver_work waits
  unfold v4.arrive v4.arriveBound
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
