import FictionetLayerUdpCounted.Udp_awaits_source
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_54d542bc0ea547ed
import UdpWork.Values
import UdpWork.Prepare
import UdpWork.Holds
import UdpWork.QueueCheck

/-! # The work of `pull` and `unsendable`

`pull` hands up a pending IP SEND error (after dropping the datagrams that
no longer fit: one scan of the rows) or finds the next sender (one or two
scans) and, when its datagram may not go, `unsendable` refuses it and checks
its socket's sources again (`A` the host's address lists, `E` the send
queues). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.unsendable.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta
    Clause0_Payload Clause0_Rows Clause0_Addresses) («at» : Std.Usize) (now : Std.U64) {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E) :
    Bounded (Udp.unsendable memoryMemoryInst self «at» now) (3 * A + 100 + E * (A + 12)) := by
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
  have hErow : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
      self.rows «at» = ok (some s, back) → s.tx.len.val ≤ E := by
    intro s back hm
    obtain ⟨o, back', hat⟩ := hRows.law.agree self.rows «at»
    rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    exact hE «at» s hat.row
  have hErr : ∀ s2 c, (Udp.refuse memoryMemoryInst self «at»).run = ok (s2, c) →
      ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s2.rows «at» =
          ok (some s, back) → s.tx.len.val ≤ E := by
    intro s2 c h s back hm
    obtain ⟨o, back', hat⟩ := hRows.law.agree s2.rows «at»
    rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    obtain ⟨sk0, h0, hle⟩ := (hR s2 c h).2.2.2 «at» s hat.row
    exact Nat.le_trans hle (hE «at» sk0 h0)
  unfold Udp.unsendable
  bound_done_split

theorem
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull.work {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (self : Udp M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (now : Std.U64) {n : Usize} {A E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hE : ∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok
        (some s) → s.tx.len.val ≤ E)
    (hcd : ∀ s1 c, (Udp.clear_deferred memoryMemoryInst self).run = ok (s1, c) →
      memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n)
    (hMD : ∀ o s2 c, (Udp.next_sender_maybe_deferred memoryMemoryInst self now).run = ok ((o, s2),
        c) →
      memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s2.rows = ok n ∧
      (∀ s, memoryMemoryInst.AddressListInst.ipv4 s2.addresses = ok s → (Slice.len s).val ≤ A) ∧
      (∀ s, memoryMemoryInst.AddressListInst.ipv6 s2.addresses = ok s → (Slice.len s).val ≤ A) ∧
      (∀ j s, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row s2.rows j = ok (some
          s) → s.tx.len.val ≤ E)) :
    Bounded
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull memoryMemoryInst self now) (12 * n.val + 3 * A + 200 + E * (A + 12)) := by
  have hMDc := fun o s2 c h => (hMD o s2 c h).1
  have hMDa4 := fun o s2 c h => (hMD o s2 c h).2.1
  have hMDa6 := fun o s2 c h => (hMD o s2 c h).2.2.1
  have hMDe := fun o s2 c h => (hMD o s2 c h).2.2.2
  unfold
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  bound_done_split

end fictionet_layer_udp.Counted
