import IpWork.NestedWork
import FictionetLayerIpCounted.v6_keep

/-! # Work of keeping an IPv6 fragment that arrives -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

theorem v6.keep_kept {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {hd : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {next} {out} {cost : Nat}
    (run : (v6.keep mem ip now cast p hd at_f).run = ok ((next, out), cost)) : IpKept mem (ip.reasm.count.val + 1) ip out := by
  unfold v6.keep at run
  run_walk run
  all_goals cases (Counted.run_pure_value_ok run).1
  · exact .mono .refl (Nat.zero_le _)
  all_goals
    obtain ⟨count, host⟩ := Ip.expire_key_kept (by assumption)
    refine ⟨?_, by same_sizes host⟩
  · exact count
  all_goals
    have slot := v4.slot_for_count mem _ _ _ _ _ _ (by assumption)
    first
    | exact slot.trans count
    | (have joined := v6.join_count mem _ _ _ _ _ _ _ _ _ (by assumption)
       have placed := reasm.Reassembly.place_count mem _ _ _ _ _ _ _ (by assumption)
       exact joined.trans (placed.trans (slot.trans count)))

/-- The work of `v6.keep`. -/
noncomputable def v6.keepBound (n bytes count v4 r4 g4 v6 r6 slots : Nat) : Nat :=
  20000 + 200 * n + 50 * count + 20 * bytes + expiryBound n count v4 r4 g4 v6 r6 slots

theorem v6.keep.work (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hd : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) (N : Nat)
    (hRef : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) →
      bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v6.keep mem ip now cast p hd at_f)
      (v6.keepBound N p.length ip.reasm.count.val ip.host.v4_len.val ip.host.routes4_len.val
        ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val) := by
  have hExpire := fun key t => Ip.expire_key_actual_work mem ip key t N hRef hMut waits
  have hSizes := fun st key t out c h => (Ip.expire_key_kept (mem := mem) (ip := st) (key := key) (now := t) (out := out) (cost := c) h).slots
  have hUnplaced := fun ip key => Ip.unplaced.work mem ip key
  have hSlot := v4.slot_for_count mem
  have hSlotWork := fun r key t tout => v4.slot_for.work mem r key t tout N hMut
  have hPlace := fun r j start data overlaps => reasm.Reassembly.place.work mem r j start data overlaps N hRef hMut
  have hPlaced := reasm.Reassembly.place_count mem
  have hJoin := fun r j placed f hd cast head => v6.join.work mem r j placed f hd cast head N hRef hMut
  unfold v6.keep v6.keepBound
  bound_walk_split
  bound_prep
  all_goals scalar_tac

end fictionet_layer_ip.Counted
