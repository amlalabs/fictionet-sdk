import IpWork.QueueDropCalls
import IpWork.V4ArriveActual
import IpWork.V6ArriveActual
import IpWork.SilentRouter
import FictionetLayerIpCounted.cast6
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_f6412376476e3037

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

theorem Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive_actual_work
  {M : Type} {A4 : Type} {A6 : Type}
  {R4 : Type} {R6 : Type} {Sl :
  Type} {Re : Type} {Ms : Type}
  {Mb : Type} {P4 : Type} {P6
  : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : IpLayerWire.MemLaws mem)
  (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64)
  (below : fictionet_interface_packets.ToIp (Slice Std.U8)) (N : Nat) (addressWork routerWork : Nat)
    (hAddress : ∀ st t report, Bounded (Ip.address6 mem st t report) addressWork)
    (hRouter : ∀ st t report, Bounded (Ip.router6 mem st t report) routerWork)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive mem self now below)
      (200 + addressWork + routerWork + self.host.icmp.len.val * icmp.Icmp.dropToRound +
        v4.arriveBound N (toIpInputLength below) self.reasm.count.val self.host.icmp.len.val
          self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val
          self.host.routes6_len.val self.host.groups6_len.val self.host.icmp.count.val + v6.arriveBound N (toIpInputLength below) self.reasm.count.val self.host.icmp.len.val
          self.host.v4_len.val self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val
          self.host.routes6_len.val self.host.groups6_len.val self.host.icmp.count.val + self.host.routes4_len.val + self.host.routes6_len.val) := by
  have h4 := fun h t l p kept => v4.arrive_actual_work mem { self with host := h } t l p N hRead hMut (HostKept.waits (n := 0) kept waits)
  have h6 := fun h t l p kept => v6.arrive_actual_work laws { self with host := h } t l p N hRead hMut (HostKept.waits (n := 0) kept waits)
  have hU := Ip.unreachable_work self waits
  have passed := fun ip => Ip.pass_default.work (mem := mem) (self := ip)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
  unfold toIpInputLength
  bound_walk_split
  bound_prep
  all_goals first
    | exact .refl
    | exact (Host.set_now_clocked (by assumption)).toHostKept
    | scalar_tac
    | have := silent_routes (by assumption) (by assumption)
      scalar_tac
    | have timed := Host.set_now_clocked (by assumption)
      simp only [timed.len, timed.queue.count, timed.v4, timed.routes4, timed.groups4, timed.v6, timed.routes6, timed.groups6]
      scalar_tac

end fictionet_layer_ip.Counted

#print axioms fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive_actual_work
