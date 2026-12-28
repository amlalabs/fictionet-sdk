import IpWork.QueueDropCalls
import IpWork.V4ArriveActual
import IpWork.V6ArriveActual
import IpWork.ClockCapacityFrame
import IpWork.SilentRouter
import FictionetLayerIpCounted.cast6
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_f4d41eff4a1c01bb

/-! # Interface work from abstract input and state dimensions

The Address and Parameters branches delegate address and router work to
separate calls. Their uniform bounds are charged alongside packet and queue work.
-/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

def toIpInputLength (below : fictionet_interface_packets.ToIp (Slice U8)) : Nat :=
  match below with
  | .Packet (.Ipv4 bytes _) => bytes.length
  | .Packet (.Ipv6 bytes _) => bytes.length
  | _ => 0

theorem Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive_actual_work
  {M : Type} {Clause0_Addresses4 : Type} {Clause0_Addresses6 : Type}
  {Clause0_Routes4 : Type} {Clause0_Routes6 : Type} {Clause0_Slots :
  Type} {Clause0_Reassembly : Type} {Clause0_Messages : Type}
  {Clause0_MessageBytes : Type} {Clause0_PathMtu4 : Type} {Clause0_PathMtu6
  : Type} {memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6} (laws : IpLayerWire.MemLaws memoryMemoryInst)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (below : fictionet_interface_packets.ToIp (Slice Std.U8)) (N : Nat) (addressWork routerWork : Nat)
    (hAddress : ∀ st t report, Bounded (Ip.address6 memoryMemoryInst st t report) addressWork)
    (hRouter : ∀ st t report, Bounded (Ip.router6 memoryMemoryInst st t report) routerWork)
    (hCap : ∀ q bytes, memoryMemoryInst.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val) :
    Bounded (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive memoryMemoryInst self now below)
      (100 + addressWork + routerWork + self.host.icmp.len.val * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + (3 + 3 * N)) +
        v4.arriveBound N (toIpInputLength below) self.reasm.count.val self.host.icmp.size.val self.host.icmp.len.val
          self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val
          self.host.routes6_len.val self.host.groups6_len.val self.host.icmp.count.val + v6.arriveBound N (toIpInputLength below) self.reasm.count.val self.host.icmp.size.val self.host.icmp.len.val
          self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val
          self.host.routes6_len.val self.host.groups6_len.val self.host.icmp.count.val + self.host.routes4_len.val + self.host.routes6_len.val) := by
  have setNowFits : ∀ t h c, (Host.set_now memoryMemoryInst self.host t).run = ok (h, c) →
      h.icmp.len.val ≤ h.icmp.count.val := by
    intro t h c ran
    rw [(Host.set_now_capacity_sizes memoryMemoryInst self.host t ran).1,
      Host.set_now_queue_count ran]
    exact fits
  have h4 := fun h t l p (ready : h.icmp.len.val ≤ h.icmp.count.val) =>
    v4.arrive_actual_work memoryMemoryInst { self with host := h } t l p N hRead hMut ready
  have h6 := fun h t l p (ready : h.icmp.len.val ≤ h.icmp.count.val) =>
    v6.arrive_actual_work laws { self with host := h } t l p N hRead hMut ready
  have hSlots := @Host.set_now_queue_count _ _ _ _ _ _ _ _ _ _ _ memoryMemoryInst
  have hU := Ip.unreachable_capacity_work memoryMemoryInst self
  have hU' : ∀ hop, Bounded (Ip.unreachable memoryMemoryInst self hop)
      (20 + self.host.icmp.len.val * (2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + (3 + 3 * N))) :=
    fun hop => hU hop N hCap
  have passed := fun ip => Ip.pass_default.work (mem := memoryMemoryInst) (self := ip)
  have hnLen : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.icmp.len = st.icmp.len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).1
  have hnSize : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.icmp.size = st.icmp.size :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.1
  have hnV4 : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.v4_len = st.v4_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.1
  have hnR4 : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.routes4_len = st.routes4_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.2.1
  have hnG4 : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.groups4_len = st.groups4_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.2.2.1
  have hnV6 : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.v6_len = st.v6_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.2.2.2.1
  have hnR6 : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.routes6_len = st.routes6_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.2.2.2.2.1
  have hnG6 : ∀ st t result c, (Host.set_now memoryMemoryInst st t).run = ok (result, c) →
    result.groups6_len = st.groups6_len :=
    fun st t result c eq => (Host.set_now_capacity_sizes memoryMemoryInst st t eq).2.2.2.2.2.2.2
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  unfold toIpInputLength
  bound_walk_split
  bound_prep
  all_goals first
    | exact fits
    | exact setNowFits _ _ _ (by assumption)
    | scalar_tac
    | have := silent_routes (by assumption) (by assumption)
      scalar_tac

end fictionet_layer_ip.Counted

#print axioms fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive_actual_work
