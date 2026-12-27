import IpWork.QueueDropCalls
import IpWork.SilentRouter
import FictionetLayerIpCounted.cast6
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_f4d41eff4a1c01bb

/-! # Interface work from queue capacity and version-specific costs

The caller supplies uniform bounds for address and router updates in addition
to the packet handlers.
-/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive_capacity_work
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
  (below : fictionet_interface_packets.ToIp (Slice Std.U8)) (N A4 A6 : Nat) (addressWork routerWork : Nat)
    (hAddress : ∀ st t report, Bounded (Ip.address6 memoryMemoryInst st t report) addressWork)
    (hRouter : ∀ st t report, Bounded (Ip.router6 memoryMemoryInst st t report) routerWork)
    (hCap : ∀ q bytes, memoryMemoryInst.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N)
    (h4 : ∀ st t l p, Bounded (v4.arrive memoryMemoryInst st t l p) A4)
    (h6 : ∀ st t l p, Bounded (v6.arrive memoryMemoryInst st t l p) A6) :
    Bounded (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive memoryMemoryInst self now below)
      (100 + addressWork + routerWork + self.host.icmp.len.val * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + (3 + 3 * N)) + A4 + A6 +
        self.host.routes4_len.val + self.host.routes6_len.val) := by
  have hU := Ip.unreachable_capacity_work memoryMemoryInst self
  have hU' : ∀ hop, Bounded (Ip.unreachable memoryMemoryInst self hop)
      (20 + self.host.icmp.len.val * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + (3 + 3 * N))) :=
    fun hop => hU hop N hCap
  have passed := fun ip => Ip.pass_default.work (mem := memoryMemoryInst) (self := ip)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  bound_walk_split
  bound_prep
  all_goals first
    | scalar_tac
    | have := silent_routes (by assumption) (by assumption)
      scalar_tac

end fictionet_layer_ip.Counted

#print axioms fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive_capacity_work
