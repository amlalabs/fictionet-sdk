import IpWork.FixedMessageWork
import IpWork.RouteCalls
import IpWork.QueueSlotLength
import FictionetLayerIpCounted.v4_ICMP
import FictionetLayerIpCounted.v6_ICMP6

/-! # Work of storage-backed fixed writes

The successful slot view has the configured size. Its subview and
back-function length facts bound all copying and folding costs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.send.work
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
  (ends : (Std.U32 × Std.U32)) (message : fictionet_proto_ip.icmp.Message)
  (data : Slice Std.U8) :
    Bounded (v4.send memoryMemoryInst host ends message data)
      (5000 + 500 * (host.icmp.size.val + data.length) +
        40 * (host.v4_len.val + host.routes4_len.val)) := by
  have hSize := icmp.Icmp.slot_length memoryMemoryInst host.icmp
  unfold v4.send
  bound_done_split

theorem v6.send.work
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
  (ends : (Std.U128 × Std.U128)) (message : fictionet_proto_ip.icmp.Message)
  (data : Array (Slice Std.U8) 3#usize) (room : Std.Usize) :
    Bounded (v6.send memoryMemoryInst host ends message data room)
      (5000 + 500 * (host.icmp.size.val + data.length) +
        40 * (host.v6_len.val + host.routes6_len.val)) := by
  have hSize := icmp.Icmp.slot_length memoryMemoryInst host.icmp
  unfold v6.send
  bound_done_split

end fictionet_layer_ip.Counted
