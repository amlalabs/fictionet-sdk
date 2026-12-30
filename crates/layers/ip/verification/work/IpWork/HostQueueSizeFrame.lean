import IpWork.QueueSizeFrame
import IpWork.HostTableFrame

/-! # Abstract table dimension frames for successful storage calls -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.reply_to_queue_size
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (ends : U32 × U32) (hop : fictionet_core.addresses.Address)
  (message : fictionet_proto_ip.icmp.Message)
  (data : Slice U8) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (h : (v4.reply_to memoryMemoryInst host ends hop message data).run = ok (out, cost)) :
    out.icmp.size = host.icmp.size := by
  unfold v4.reply_to at h
  run_walk h
  all_goals rw [(Counted.run_pure_ok h).1]
  all_goals
    have hs := icmp.Icmp.slot_back_size memoryMemoryInst host.icmp _ _ _ (by assumption)
    first
    | exact hs _
    | have hp := icmp.Icmp.push_fragmented_size memoryMemoryInst _ _ _ _ _ _ _ (by assumption)
      rw [hp, hs]

theorem v4.send_queue_size
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (ends : U32 × U32) (message : fictionet_proto_ip.icmp.Message)
  (data : Slice U8) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
      Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (h : (v4.send memoryMemoryInst host ends message data).run = ok (out, cost)) :
    out.icmp.size = host.icmp.size := by
  unfold v4.send at h
  run_walk h
  · rw [(Counted.run_pure_ok h).1]
  · exact v4.reply_to_queue_size _ _ _ _ _ _ _ _ h

theorem v6.send_queue_size
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (ends : U128 × U128) (message : fictionet_proto_ip.icmp.Message)
  (data : Array (Slice U8) 3#usize) (out : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (cost : Nat)
    (h : (v6.send memoryMemoryInst host ends message data).run = ok (out, cost)) :
    out.icmp.size = host.icmp.size := by
  unfold v6.send at h
  run_walk h
  all_goals rw [(Counted.run_pure_ok h).1]
  all_goals
    have hs := icmp.Icmp.slot_back_size memoryMemoryInst host.icmp _ _ _ (by assumption)
    first
    | exact hs _
    | exact (icmp.Icmp.push_size memoryMemoryInst _ _ _ _ _ (by assumption)).trans (hs _)
    | exact (icmp.Icmp.push_fragmented_size memoryMemoryInst _ _ _ _ _ _ _ (by assumption)).trans (hs _)

end fictionet_layer_ip.Counted
