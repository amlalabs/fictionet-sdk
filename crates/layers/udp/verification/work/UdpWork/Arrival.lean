import FictionetLayerUdpCounted.Udp_queue_arrival
import FictionetInterfaceDatagramsCounted.DatagramSharedASliceU8_datagram_options
import FictionetLayerUdpCounted.checksum_ok
import FictionetLayerUdpCounted.Udp_sender_loop
import FictionetLayerUdpCounted.Queue_put
import UdpWork.Find
import UdpWork.Rows
import UdpWork.Holds
import UdpWork.SendCall
import DatagramsWork.Readers
import DatagramsWork.Lengths
import ProtoUdpWork.Datagram
import FictionetLayerUdpCounted.Udp_take
import FictionetLayerUdpCounted.Udp_take_acquiring
import FictionetLayerUdpCounted.Udp_report
import FictionetLayerUdpCounted.Udp_report_taken
import FictionetLayerUdpCounted.Queue_push_parts

/-! # The work of a datagram's arrival

`take` checks the datagram (its checksum, one pass over its octets), finds
its socket (one scan of the rows) and queues its options and payload (one
copy of each); `report` matches an ICMP error to the socket that sent the
quoted datagram (one scan of the rows, one look-up of the address). `L` is the
packet's length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace UdpWork

theorem options_in_len {d : fictionet_interface_datagrams.Datagram (Slice U8)} {r : Slice U8}
    (h : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram_options d = ok r) : r.length ≤ d.packet.length := by
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram_options at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  unfold Aeneas.Std.lift at h
  simp only [bind_ok] at h
  split at h
  · have := Counted.len_index_range_to h
    omega
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · have := Counted.len_index_range_to h
      omega
    · have := Counted.len_index_range h
      omega

theorem options_in_run_len (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∀ r c, (fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.datagram_options d).run = ok (r, c) →
      r.length ≤ d.packet.length := by
  intro r c h
  have hd := fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.datagram_options.down d
  unfold Counted.Down at hd
  exact options_in_len (hd r c h)

end UdpWork

counted_work fictionet_layer_udp.Counted.Queue.put
counted_work fictionet_layer_udp.Counted.checksum_ok

namespace fictionet_layer_udp.Counted

/-- `push_parts` moves the queue's waiting runs at most once and copies both parts. -/
theorem Queue.push_parts.work_le {M : Type _} {P : Type _}
    (coreconvertAsRefMSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M (Slice Meta))
    (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice Std.U8))
    (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice Std.U8)) (self : Queue M P)
    (m : Meta) (first second : Slice Std.U8) {T E : Nat}
    (hT : self.tail.val ≤ T) (hE : self.len.val ≤ E) :
    Bounded (Queue.push_parts coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self m first second)
      (T * 4 + E * 8 + first.length + second.length + 24) := by
  unfold Queue.push_parts
  bound_done

theorem Udp.queue_arrival.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) («at» : Std.Usize) (d :
    fictionet_interface_datagrams.Datagram (Slice Std.U8)) (octets : Slice Std.U8) (p :
    (fictionet_core.addresses.Address × fictionet_core.addresses.Address)) (source_port :
    Std.U16) (specific1 : Option fictionet_core.addresses.Address) {L T E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hd : d.packet.length ≤ L) (ho : octets.length ≤ L)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.len.val ≤ E)
    (hT : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.tail.val ≤ T) :
    Bounded (Udp.queue_arrival memoryMemoryInst self «at» d octets p source_port specific1)
      (T * 4 + E * 8 + 2 * L + 30) := by
  have hopt := UdpWork.options_in_run_len d
  have hrow : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows
      «at» = ok (some s, back) → s.rx.tail.val ≤ T ∧ s.rx.len.val ≤ E := by
    intro s back hm
    obtain ⟨o, back', hat⟩ := hRows.law.agree self.rows «at»
    rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    exact ⟨hT «at» s hat.row, hE «at» s hat.row⟩
  have htail : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows
      «at» = ok (some s, back) → s.rx.tail.val ≤ T := fun s back hm => (hrow s back hm).1
  have hlen : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows
      «at» = ok (some s, back) → s.rx.len.val ≤ E := fun s back hm => (hrow s back hm).2
  unfold Udp.queue_arrival
  bound_done

theorem Udp.take_acquiring.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (d : fictionet_interface_datagrams.Datagram
    (Slice Std.U8)) {n : Usize} {T E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.len.val ≤ E)
    (hT : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.tail.val ≤ T) :
    Bounded (Udp.take_acquiring memoryMemoryInst self d)
      (2 * n.val + 3 * d.packet.length + T * 4 + E * 8 + 250) := by
  have hdg := DatagramsWork.datagram_run_len d
  unfold Udp.take_acquiring
  bound_done

theorem Udp.take.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
    : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload
    Clause0_Rows Clause0_Addresses) (d : fictionet_interface_datagrams.Datagram (Slice
    Std.U8)) {n : Usize} {T E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.len.val ≤ E)
    (hT : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.rx.tail.val ≤ T) :
    Bounded (Udp.take memoryMemoryInst self d)
      (6 * n.val + 3 * d.packet.length + T * 4 + E * 8 + 260) := by
  have hdg := DatagramsWork.datagram_run_len d
  unfold Udp.take
  bound_done

end fictionet_layer_udp.Counted

counted_work fictionet_layer_udp.Counted.Udp.report {n : Usize} {A : Nat}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
  (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
