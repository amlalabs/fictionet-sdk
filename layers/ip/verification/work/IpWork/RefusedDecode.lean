import IpWork.DecodeProgress
import FictionetLayerIpCounted.v6_refused

/-! # Refusal work from the actual read bound

The report operation retains its independent cost. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v6.refused_work_from_report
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (cast : fictionet_interface_packets.LinkCast) (p : Slice Std.U8)
  (why : Refused) (W : Nat)
    (hReport : ∀ s t c invoking report, Bounded (v6.report memoryMemoryInst s t c invoking report) W) :
    Bounded (v6.refused memoryMemoryInst host now cast p why)
      (20 + fictionet_proto_ip.Counted.decodeInputBound p.length + W) := by
  have hDecode := fictionet_proto_ip.Counted.ipv6.decode_receiver_work p
  unfold v6.refused
  bound_done_split

end fictionet_layer_ip.Counted
