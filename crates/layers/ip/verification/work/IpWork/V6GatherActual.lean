import IpWork.CompletedWork
import IpWork.KeepWork
import FictionetLayerIpCounted.v6_gather

/-! # Work of an IPv6 fragment that arrives -/

open Aeneas Aeneas.Std Result Counted IpLayerWire IpLayerMoves

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

noncomputable def v6.gatherBound (n bytes count own4 r4 g4 own6 r6 slots : Nat) : Nat :=
  1 + v6.keepBound n bytes count own4 r4 g4 own6 r6 slots + v6.completedBound n count own4 r4 g4 own6 r6 slots

theorem v6.gather_capacity_work {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hd : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) (N : Nat)
    (hRef : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) →
      bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v6.gather mem ip now cast p hd at_f)
      (v6.gatherBound N p.length ip.reasm.count.val ip.host.v4_len.val
        ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val ip.host.routes6_len.val ip.host.icmp.count.val) := by
  unfold v6.gather v6.gatherBound
  apply Bounded.bind_tick_sub
  · apply Bounded.bind_sub (v6.keep.work mem ip now cast p hd at_f N hRef hMut waits)
    · rintro ⟨finished, ip1⟩ c run
      cases finished with
      | none => exact Bounded.pure_le _ _
      | some i =>
        have ran := (v6.keep.erase mem ip now cast p hd at_f _).2 ⟨c, run⟩
        obtain ⟨slots, kept⟩ := v6.keep_kept mem run
        have work := v6.completed.work laws ip1 ip1.host.now i N hRef hMut rfl (v6_keep_inside laws ran)
          ((v6_keep_moves laws ran).used i rfl) (kept.waits waits)
        rw [slots, kept.v4, kept.routes4, kept.groups4, kept.v6, kept.routes6, kept.queue.count] at work
        exact work.mono (by omega)
    · omega
  · omega

end fictionet_layer_ip.Counted
