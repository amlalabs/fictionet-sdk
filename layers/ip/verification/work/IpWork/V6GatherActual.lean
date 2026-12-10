import IpWork.V6ReassembledCapacity
import IpWork.ExpireKeyActual
import IpWork.SlotCapacityFrame
import IpWork.ArenaPlacementFrame
import IpWork.ReassemblyAllocate
import IpWork.ProtocolHelpers
import FictionetLayerIpCounted.reasm_Reassembly_abandon

/-! # Actual arena composition under storage capacities and input length -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

def v6.gatherBound (n bytes count size v4 r4 g4 v6 r6 : Nat) : Nat :=
  200000 + 5000 * (n + bytes) + 100 * count +
  maintenanceHostBound n size v4 r4 g4 v6 r6 +
  fictionet_layer_ip.Counted.v6.reassembledBound n count size v6 r6

theorem v6.gather_capacity_work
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
  (cast : fictionet_interface_packets.LinkCast) (p : Slice Std.U8)
  (h : fictionet_proto_ip.ipv6.Packet) (at_f : Std.Usize) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N) :
    Bounded (v6.gather memoryMemoryInst ip now cast p h at_f)
      (v6.gatherBound N p.length ip.reasm.count.val ip.host.icmp.size.val ip.host.v4_len.val
        ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val) := by
  have hExpire := fun key => Ip.expire_key_actual_work memoryMemoryInst ip key now N hRead hMut
  have hExpireFrame := Ip.expire_key_capacity_sizes memoryMemoryInst ip
  have hComplete := fun r j => reasm.Reassembly.complete.work memoryMemoryInst r j N hRead
  have hKeep := fun r j headers => reasm.Reassembly.keep_headers.work memoryMemoryInst r j headers N hMut
  have hPlace := fun r j start data overlaps => reasm.Reassembly.place.work memoryMemoryInst r j start data overlaps N hRead hMut
  have hFree := fun r j => reasm.Reassembly.free.work memoryMemoryInst r j (hMut r.memory)
  have hReassembled := fun st t j => v6.reassembled_capacity_work memoryMemoryInst st t j N hRead hMut
  have hSlotCount := v4.slot_for_count memoryMemoryInst
  have hKeepCount := reasm.Reassembly.keep_headers_count memoryMemoryInst
  have hPlaceCount := reasm.Reassembly.place_count memoryMemoryInst
  have hMarkCount := reasm.Reassembly.mark_ecn_count memoryMemoryInst
  have hEndsCount := reasm.Reassembly.ends_count memoryMemoryInst
  have hFreeCount := reasm.Reassembly.free_count memoryMemoryInst
  have hAbandonCount := reasm.Reassembly.abandon_count memoryMemoryInst
  unfold v6.gather
  bound_walk_split
  bound_prep
  all_goals
    simp only [v6.gatherBound, v6.reassembledBound, maintenanceHostBound, v6.reportBound, Nat.mul_add]
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
