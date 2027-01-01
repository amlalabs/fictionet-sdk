import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_a61f0ab9bec1dcb5
import UdpWork.Arrival
import DatagramsWork.Endpoints

/-! # The work of `arrive`

A datagram is taken (`take`), an ICMP error reported (`report`), a probe
answered at once. `belowLen` is the length of the packet a datagram arrives
in (0 for the others). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

/-- The length of the packet a datagram arrives in; 0 for an ICMP error or a probe. -/
def belowLen : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8)) → Nat
  | .Upward (.Transport _ d) => d.packet.length
  | _ => 0

counted_work Udp.report_taken {n : Usize} {A : Nat}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
  (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)

theorem
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (_now : Std.U64) (below : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice Std.U8)) (fictionet_interface_datagrams.Errored (Slice Std.U8))) {n : Usize} {A T E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤
        A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.len.val ≤ E)
    (hT : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.tail.val ≤ T) :
    Bounded
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive memoryMemoryInst self _now below) (6 * n.val + 3 * belowLen below + A + T * 4 + E * 8 + 300) := by
  cases below with
  | Upward u =>
    cases u with
    | Transport x d =>
      simp only [belowLen]
      unfold
          Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      bound_done
    | Error x e =>
      clear hRows hE hT
      simp only [belowLen]
      unfold
          Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      bound_done
  | ProbeDue x y =>
    clear hRows hE hT
    simp only [belowLen]
    unfold
        Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
    bound_done

end fictionet_layer_udp.Counted
