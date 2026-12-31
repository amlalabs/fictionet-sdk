import IpWork.ReportRoomWork
import IpWork.V4TimeoutCapacity
import IpWork.ReadV4
import IpWork.CutToFitCapacity
import FictionetCoreCounted.addresses_Address_v4
import FictionetLayerIpCounted.v4_report
import FictionetLayerIpCounted.v4_taken
import FictionetLayerIpCounted.v4_refused

/-! # Work of composed calls under the actual input and table sizes -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

def v4.reportBound (n size v r g : Nat) : Nat :=
  100000 + 2000 * n + 1000 * size + 100 * v + 100 * r +
    v * (20 + 4 * v + 4 * r) +
    v * (40 + 4 * r + 2 * g + 2 * v) +
    (40 + 4 * r + 2 * g + 2 * v)

theorem v4.report_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
  {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Addresses4
    Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
    Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (now : U64) (cast : fictionet_interface_packets.LinkCast × Bool)
  (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8)
  (error : fictionet_proto_ip.icmp.Message) :
    Bounded (v4.report memoryMemoryInst host now cast h d error)
      (v4.reportBound d.length host.icmp.size.val host.v4_len.val
        host.routes4_len.val host.groups4_len.val + roomForAnswerBound host.icmp.len.val) := by
  have hArr : ∀ n (a : Array U8 n) r v,
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a r = ok v → v.length ≤ n.val :=
      fun _ a r v h => Counted.array_range_to_length a r v h
  have hArrMut : ∀ n (a : Array U8 n) r v back,
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a r = ok (v, back) → v.length ≤ n.val :=
      fun _ a r v back h => Counted.array_mut_range_to_length a r v back h
  have hCut := v4.cut_to_fit_capacity memoryMemoryInst
  have hRoom := Host.room_for_answer.work memoryMemoryInst host now
  have hSizes := Host.room_for_answer_sizes memoryMemoryInst host now
  unfold v4.report v4.reportBound fictionet_core.Counted.addresses.Address.v4
  obtain ⟨cast, _ | _⟩ := cast
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value, Counted.c_bind_assoc]
    generalize Host.room_for_answer memoryMemoryInst host now = check at hRoom hSizes ⊢
    generalize roomForAnswerBound host.icmp.len.val = roomWork at hRoom ⊢
    bound_walk_split
  all_goals
    bound_prep
    try simp_all only
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    simp only [Nat.mul_add] at *
    omega

theorem v4.refused_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
  {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Addresses4
    Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
    Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (now : U64) (cast : fictionet_interface_packets.LinkCast) (own : Bool)
  (p : Slice U8) (why : Refused) :
    Bounded (v4.refused memoryMemoryInst host now cast own p why)
      (5000 + 100 * p.length +
        v4.reportBound p.length host.icmp.size.val host.v4_len.val
          host.routes4_len.val host.groups4_len.val + roomForAnswerBound host.icmp.len.val) := by
  have hReport := v4.report_capacity_work memoryMemoryInst host
  unfold v4.refused
  bound_walk_split
  bound_prep
  all_goals
    simp only [v4.reportBound, Nat.mul_add]
    scalar_tac

end fictionet_layer_ip.Counted
