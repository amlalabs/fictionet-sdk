import FictionetLayerIpCounted.v4_ICMP
import FictionetLayerIpCounted.v4_send
import FictionetLayerIpCounted.v6_send
import Ipv4Write
import Ipv6Write
import IpWork.HostKept
import IpWork.Loops.QueueToFront

/-! # A message that is written into the ring

The codec writes no header for a message longer than an IP datagram, so the ring takes none. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem ipv4.write_short {out : Slice U8} {header : ipv4.Outgoing} {wrote : Bool × Slice U8} {cost : Nat}
    (run : (ipv4.write out header).run = ok (wrote, cost)) (whole : wrote.1 = true) : out.length ≤ 65535 := by
  have answer := Ipv4Write.ipv4_header_write out header
  rw [(ipv4.write.erase out header _).2 ⟨_, run⟩, WP.spec_ok, whole] at answer
  exact answer.2.1

theorem ipv6.write_short {out : Slice U8} {header : ipv6.Outgoing} {wrote : Bool × Slice U8} {cost : Nat}
    (run : (ipv6.write out header).run = ok (wrote, cost)) (whole : wrote.1 = true) : out.length ≤ 65575 := by
  have answer := Ipv6Write.ipv6_header_write ⟨fun _ => false, fun _ => false, fun _ => 0⟩ out header
  rw [(ipv6.write.erase out header _).2 ⟨_, run⟩, WP.spec_ok, whole] at answer
  have most := answer.2.1
  omega

end fictionet_proto_ip.Counted

open fictionet_proto_ip.Counted (ipv4.write_short ipv6.write_short)

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after last : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cost : Nat}

/-- The next place is the count itself only when every place is taken. -/
private theorem next_free {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : Usize}
    (run : (icmp.Icmp.next mem q).run = ok (at_, cost)) (place : ¬at_ = q.count) : q.len.val < q.count.val := by
  unfold icmp.Icmp.next at run
  run_walk run
  · exact absurd (Counted.run_pure_value_ok run).1 place
  all_goals scalar_tac

theorem icmp.Icmp.push_fragmented_keeps {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {len piece : Usize}
    {hop : fictionet_core.addresses.Address} {identification : U32} (short : len.val ≤ icmp.Icmp.messageMax)
    (run : (icmp.Icmp.push_fragmented mem q len hop piece identification).run = ok (next, cost)) : icmp.Icmp.Kept mem q next ∧ next.len.val ≤ q.len.val + 1 := by
  unfold icmp.Icmp.push_fragmented at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
  · exact ⟨.refl, Nat.le_succ _⟩
  · have add := Counted.uscalar_add_ok (by assumption : q.len + 1#usize = ok _)
    refine ⟨⟨rfl, fun waits => waits.write (by assumption) (set_of_update (by assumption)) short (by rfl) ?_⟩, add.le⟩
    have free := next_free (by assumption) (by assumption)
    dsimp only
    scalar_tac

theorem back_length {s : Slice U8} {r : core.ops.range.RangeFrom Usize} {p : Slice U8 × (Slice U8 → Slice U8)}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s r = ok p) (y : Slice U8) :
    (p.2 y).length = s.length := (Counted.len_index_mut_range_from run).2 y

theorem back_length' {s : Slice U8} {r : core.ops.range.Range Usize} {p : Slice U8 × (Slice U8 → Slice U8)}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s r = ok p) (y : Slice U8) :
    (p.2 y).length = s.length := (Counted.len_index_mut_range run).2.2 y

theorem icmp.Icmp.push_keeps {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {len : Usize}
    {hop : fictionet_core.addresses.Address} (short : len.val ≤ icmp.Icmp.messageMax)
    (run : (icmp.Icmp.push mem q len hop).run = ok (next, cost)) : icmp.Icmp.Kept mem q next ∧ next.len.val ≤ q.len.val + 1 := by
  unfold icmp.Icmp.push at run
  run_walk run
  exact push_fragmented_keeps short run

theorem v4.reply_to_kept {ends : U32 × U32} {hop : fictionet_core.addresses.Address} {message : fictionet_proto_ip.icmp.Message}
    {data : Slice U8} (run : (v4.reply_to mem host ends hop message data).run = ok (after, cost)) : HostKept mem 1 host after := by
  unfold v4.reply_to at run
  run_walk run
  all_goals
    obtain ⟨sized, kept⟩ := icmp.Icmp.slot_keeps (by assumption)
    rw [(Counted.run_pure_value_ok run).1]
    first
    | exact ⟨(kept _).1, by rw [(kept _).2]; exact Nat.le_succ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | have push := fun short => icmp.Icmp.push_fragmented_keeps (mem := mem) short (by assumption)
      obtain ⟨pushed, owed⟩ := push (by
        have wrote := ipv4.write_short (by assumption) (by assumption)
        rw [← sized _ (by assumption)]
        unfold icmp.Icmp.messageMax
        grind [back_length, back_length'])
      exact ⟨(kept _).1.trans pushed, owed.trans_eq (by rw [(kept _).2]), rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem v4.send_kept {ends : U32 × U32} {message : fictionet_proto_ip.icmp.Message} {data : Slice U8}
    (run : (v4.send mem host ends message data).run = ok (after, cost)) : HostKept mem 1 host after := by
  unfold v4.send at run
  run_walk run
  · rw [(Counted.run_pure_value_ok run).1]; exact .mono .refl (Nat.zero_le 1)
  · exact v4.reply_to_kept run

theorem v6.send_kept {ends : U128 × U128} {message : fictionet_proto_ip.icmp.Message} {data : Array (Slice U8) 3#usize}
    (run : (v6.send mem host ends message data).run = ok (after, cost)) : HostKept mem 1 host after := by
  unfold v6.send at run
  run_walk run
  · rw [(Counted.run_pure_value_ok run).1]; exact .mono .refl (Nat.zero_le 1)
  all_goals
    obtain ⟨sized, kept⟩ := icmp.Icmp.slot_keeps (by assumption)
    rw [(Counted.run_pure_value_ok run).1]
    first
    | exact ⟨(kept _).1, by rw [(kept _).2]; exact Nat.le_succ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | first
      | have push := fun short => icmp.Icmp.push_fragmented_keeps (mem := mem) short (by assumption)
      | have push := fun short => icmp.Icmp.push_keeps (mem := mem) short (by assumption)
      obtain ⟨pushed, owed⟩ := push (by
        have wrote := ipv6.write_short (by assumption) (by assumption)
        rw [← sized _ (by assumption)]
        unfold icmp.Icmp.messageMax
        grind [back_length, back_length'])
      exact ⟨(kept _).1.trans pushed, owed.trans_eq (by rw [(kept _).2]), rfl, rfl, rfl, rfl, rfl, rfl⟩

end fictionet_layer_ip.Counted
