import IpWork.DecodeProgress
import IpWork.UnitCapacity
import IpWork.ReadV4

/-! # Work of the interface read from a bounded storage arena -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held_capacity_work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (N : Nat)
    (hSize : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref
      self.reasm.memory = ok bytes → bytes.length ≤ N) :
    Bounded (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held memoryMemoryInst self) (20 + (5000 + 100 * N + self.host.v4_len.val * (40 + 4 * self.host.routes4_len.val + 2 * self.host.groups4_len.val + 2 * self.host.v4_len.val) + (40 + 4 * self.host.routes4_len.val + 2 * self.host.groups4_len.val + 2 * self.host.v4_len.val)) + (fictionet_proto_ip.Counted.decodeInputBound N + 5000 + 500 * N)) := by
  have hUnit := reasm.Reassembly.unit_capacity memoryMemoryInst self.reasm self.reasm.holding N hSize
  have hHeld6 : ∀ cast unit c,
      (reasm.Reassembly.unit memoryMemoryInst self.reasm self.reasm.holding).run = ok (unit, c) →
      Bounded (v6.held cast unit) (fictionet_proto_ip.Counted.decodeInputBound N + 5000 + 500 * N) := by
    intro cast unit c h
    have hn := hUnit unit c h
    have hm := fictionet_proto_ip.Counted.decodeInputBound_mono hn
    exact (v6.held_receiver_work cast unit).mono (by omega)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
  bound_done_split

end fictionet_layer_ip.Counted
