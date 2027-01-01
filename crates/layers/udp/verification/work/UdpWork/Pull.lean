import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_27188dc7143b8939
import UdpWork.Values
import UdpWork.Prepare
import UdpWork.Holds
import UdpWork.QueueCheck
import FictionetLayerUdpCounted.Udp_unsendable

/-! # The work of `pull` and `unsendable`

`pull` hands up a pending IP SEND error and looks for the next failed lookup
(each queued datagram read once), or finds the next sender (one or two scans)
and, when its datagram may not go, `unsendable` refuses it and checks its
socket's sources again (`A` the host's address lists, `E` the datagrams of a
send queue and `T` its octets). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

/-- The scan reads each queued datagram of each remaining socket at most once,
and takes out one. -/
theorem Udp.queue_failed_v6_loop_rounds_le {M : Type _} {Meta : Type _} {Payload : Type _} {Rows : Type _} {Addresses : Type _}
    (mem : memory.Memory M Meta Payload Rows Addresses) (t : Rows) (why : Option fictionet_interface_datagrams.SendRefusal)
    (row count index : Usize) {T E : Nat} (reads : SendQueues mem t T E) :
    Bounded (Udp.queue_failed_v6_loop mem t why row count index)
      ((count.val - index.val) * (4 * E + 7) + (T * 4 + E * 5 + 13)) := by
  generalize remaining : count.val - index.val = rounds
  induction rounds using Nat.strong_induction_on generalizing index with
  | h rounds ih =>
    subst rounds
    have entries := fun s run => (reads.read index s run).entries
    have within := reads.write index
    rw [Udp.queue_failed_v6_loop]
    bound_ite
    · obtain ⟨next, advance, nextIndex⟩ := Loop.loopIndex_next index count (by scalar_tac)
      have step := Counted.mul_step (4 * E + 7) nextIndex (by scalar_tac : index.val < count.val)
      have tail := ih (count.val - next.val) (by scalar_tac) next rfl
      clear ih
      bound_done_split
    · bound_done

/-- Refilling the report slot costs one row-count read, one scan of the queued
datagrams and at most one taken out. -/
theorem Udp.queue_failed_v6.work {M : Type _} {Meta : Type _} {Payload : Type _} {Rows : Type _} {Addresses : Type _}
    (mem : memory.Memory M Meta Payload Rows Addresses) (s : Udp M Meta Payload Rows Addresses)
    {count : Usize} {T E : Nat} (reads : SendQueues mem s.rows T E)
    (rows : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count) :
    Bounded (Udp.queue_failed_v6 mem s) (count.val * (4 * E + 7) + (T * 4 + E * 5 + 15)) := by
  have scan := Udp.queue_failed_v6_loop_rounds_le mem s.rows s.send_error s.send_error_at count 0#usize reads
  have whole : (count.val - (0#usize).val) * (4 * E + 7) = count.val * (4 * E + 7) := by simp
  unfold Udp.queue_failed_v6
  bound_done_split

theorem Udp.unsendable.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) («at» : Std.Usize) {A T E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (reads : SendQueues memoryMemoryInst self.rows T E) :
    Bounded (Udp.unsendable memoryMemoryInst self «at») (4 * T + 3 * A + 120 + E * (A + 17)) := by
  have refuse := Udp.refuse.work memoryMemoryInst self «at» reads
  have hR := fun s2 c h => Udp.refuse_rows memoryMemoryInst self «at» hRows (s2 := s2) (c := c) h
  have hA4r : ∀ s2 c, (Udp.refuse memoryMemoryInst self «at»).run = ok (s2, c) →
      ∀ s, memoryMemoryInst.AddressListInst.ipv4 s2.addresses = ok s → (Slice.len s).val ≤ A := by
    intro s2 c h s hs
    rw [(hR s2 c h).1] at hs
    exact hA4 s hs
  have hA6r : ∀ s2 c, (Udp.refuse memoryMemoryInst self «at»).run = ok (s2, c) →
      ∀ s, memoryMemoryInst.AddressListInst.ipv6 s2.addresses = ok s → (Slice.len s).val ≤ A := by
    intro s2 c h s hs
    rw [(hR s2 c h).1] at hs
    exact hA6 s hs
  have hErr : ∀ s2 c, (Udp.refuse memoryMemoryInst self «at»).run = ok (s2, c) →
      ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s2.rows «at» =
          ok (some s, back) → s.tx.len.val ≤ E := by
    intro s2 c h s back hm
    obtain ⟨o, back', hat⟩ := hRows.law.agree s2.rows «at»
    rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    obtain ⟨sk0, h0, hle⟩ := (hR s2 c h).2.2.2 «at» s hat.row
    exact Nat.le_trans hle (reads.read «at» sk0 h0).entries
  have entries := fun s back run => (reads.write «at» s back run).entries
  have split : E * (A + 17) = E * (A + 12) + E * 5 := by rw [← Nat.mul_add]
  unfold Udp.unsendable
  bound_done_split

theorem
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (now : Std.U64) {n : Usize} {A T E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (reads : SendQueues memoryMemoryInst self.rows T E)
    (retried : ∀ s2 c, (Udp.retry_at memoryMemoryInst self now).run = ok (s2, c) →
      memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s2.rows = ok n ∧
      (∀ s, memoryMemoryInst.AddressListInst.ipv4 s2.addresses = ok s → (Slice.len s).val ≤ A) ∧
      (∀ s, memoryMemoryInst.AddressListInst.ipv6 s2.addresses = ok s → (Slice.len s).val ≤ A) ∧
      SendQueues memoryMemoryInst s2.rows T E) :
    Bounded
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull memoryMemoryInst self now) (n.val * (4 * E + 15) + 4 * T + 3 * A + 220 + E * (A + 17)) := by
  have counts := fun s2 c h => (retried s2 c h).1
  have ipv4 := fun s2 c h => (retried s2 c h).2.1
  have ipv6 := fun s2 c h => (retried s2 c h).2.2.1
  have queues := fun s2 c h => (retried s2 c h).2.2.2
  have refill := Udp.queue_failed_v6.work memoryMemoryInst { self with send_error := none } reads hc
  have scan : n.val * (4 * E + 15) = n.val * (4 * E + 7) + n.val * 8 := by rw [← Nat.mul_add]
  have split : E * (A + 17) = E * (A + 12) + E * 5 := by rw [← Nat.mul_add]
  unfold
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
  bound_done_split

end fictionet_layer_udp.Counted
