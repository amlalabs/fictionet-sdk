import FictionetLayerIpCounted.icmp_Icmp_pop
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_emit
import FictionetLayerIpCounted.icmp_Icmp_pop_into

/-! # Work of copying from the queue to a caller buffer -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem icmp.Icmp.pop_into.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : icmp.Icmp M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (out : Slice Std.U8) :
    Bounded (icmp.Icmp.pop_into memoryMemoryInst self out) (8 + out.length) := by
  unfold icmp.Icmp.pop_into
  bound_done

end fictionet_layer_ip.Counted

counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
