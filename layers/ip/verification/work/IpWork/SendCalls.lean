import IpWork.RouteCalls
import IpWork.ClockFrame
import IpWork.FixedWrites
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.id4_Identifications_new
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_header
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_want
import FictionetLayerIpCounted.routes_earliest_expiry6_loop
import FictionetLayerIpCounted.id4_Entry_deadline
import FictionetLayerIpCounted.id4_Identifications_slot_loop
import FictionetLayerIpCounted.id4_Identifications_take
import FictionetLayerIpCounted.id4_Identifications_wait
import FictionetLayerIpCounted.id4_Tuple_bucket
import FictionetLayerIpCounted.id4_Tuple_matches
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wrap
import FictionetLayerIpCounted.wrap6
import IpLayer.Effect.Constants

/-! # Work of outbound call composition -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

/-- At most one deadline read, one comparison and one loop tick per entry. -/
theorem id4.Identifications.slot_loop.work (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) (start probe available : Usize) (wake : U64) :
    Bounded (id4.Identifications.slot_loop table tuple now start probe available wake)
      ((64 - probe.val) * (1 + id4.Entry.deadline.cost + id4.Tuple.matches.cost)) := by
  generalize fuelEq : 64 - probe.val = fuel
  induction fuel using Nat.strong_induction_on generalizing probe available wake with
  | h fuel ih =>
    subst fuelEq
    rw [id4.Identifications.slot_loop]
    bound_ite
    · rename_i remaining
      have slots : id4.SLOTS = 64#usize := by rw [IpEffect.id4_SLOTS_eq]
      obtain ⟨next, nextCall, nextVal⟩ := Loop.loopIndex_next probe 64#usize (by rwa [← slots])
      have bound : ∀ free time,
          Bounded (id4.Identifications.slot_loop table tuple now start next free time)
            ((64 - next.val) * (1 + id4.Entry.deadline.cost + id4.Tuple.matches.cost)) :=
        fun free time => ih _ (by rw [slots] at remaining; scalar_tac) next free time rfl
      clear ih
      bound_done_split
    · bound_done

theorem id4.Identifications.slot.work (table : id4.Identifications) (tuple : id4.Tuple)
    (now : U64) :
    Bounded (id4.Identifications.slot table tuple now)
      (1 + id4.Tuple.bucket.cost + 64 * (1 + id4.Entry.deadline.cost + id4.Tuple.matches.cost)) := by
  unfold id4.Identifications.slot
  bound_done

end fictionet_layer_ip.Counted

counted_work fictionet_layer_ip.Counted.id4.Identifications.wait
counted_work fictionet_layer_ip.Counted.id4.Identifications.take
counted_work fictionet_layer_ip.Counted.Host.header4
counted_work fictionet_layer_ip.Counted.Host.header_any_ip4
namespace fictionet_layer_ip.Counted

theorem Host.cache_hop4.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
  {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Addresses4
    Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
    Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (source destination : U32) (tos : U8) :
    Bounded (Host.cache_hop4 memoryMemoryInst self source destination tos)
      (26 + 4 * (self.v4_len.val + self.routes4_len.val) + 10 * self.v4_len.val) := by
  unfold Host.cache_hop4
  bound_done_split

theorem Host.header_for.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
  {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Addresses4
    Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
    Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (send : fictionet_interface_datagrams.IpSend U32 Unit) :
    Bounded (Host.header_for memoryMemoryInst self send)
      (100 + 205 + 20 * (self.v4_len.val + self.v6_len.val +
        self.routes4_len.val + self.routes6_len.val)) := by
  cases h : send.hop_limit <;>
    unfold Host.header_for <;> simp only [h] <;> bound_done_split

end fictionet_layer_ip.Counted
counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
counted_work fictionet_layer_ip.Counted.wrap6

namespace fictionet_layer_ip.Counted

theorem Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (request : fictionet_interface_datagrams.IpSend Std.U32 Unit)
  (out : Slice Std.U8) :
    Bounded (Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap memoryMemoryInst self now request out)
      (200 + 205 + 20 * (self.host.v4_len.val + self.host.v6_len.val +
        self.host.routes4_len.val + self.host.routes6_len.val)) := by
  have hv : ∀ h n result c, (Host.set_now memoryMemoryInst h n).run = ok (result, c) →
      result.v6_len = h.v6_len :=
    fun h n result c eq => (Host.set_now_sizes memoryMemoryInst h n eq).1
  have hr : ∀ h n result c, (Host.set_now memoryMemoryInst h n).run = ok (result, c) →
      result.routes6_len = h.routes6_len :=
    fun h n result c eq => (Host.set_now_sizes memoryMemoryInst h n eq).2
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  bound_done_split

end fictionet_layer_ip.Counted
