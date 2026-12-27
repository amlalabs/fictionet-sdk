import IpWork.ProtocolV4
import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v4_datagram
import FictionetLayerIpCounted.v4_taken
import FictionetLayerIpCounted.v4_held
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_aaff7ea56bd54ceb

/-! # Work of composed read-only calls -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.taken

namespace fictionet_layer_ip.Counted

theorem v4.held.work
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
  (cast : fictionet_interface_packets.LinkCast) (unit : Slice Std.U8) :
    Bounded (v4.held memoryMemoryInst host cast unit)
      (5000 + 100 * unit.length + host.v4_len.val * (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val) + (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val)) := by
  unfold v4.held
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
