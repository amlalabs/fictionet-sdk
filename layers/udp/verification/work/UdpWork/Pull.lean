import FictionetLayerUdpCounted.Udp_awaits_source
import
    FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_54d542bc0ea547ed
import UdpWork.Values
import UdpWork.Prepare
import UdpWork.Holds
import UdpWork.QueueCheck
import FictionetLayerUdpCounted.Udp_unsendable

/-! # The work of `pull` and `unsendable`

`pull` hands up a pending IP SEND error (after dropping the datagrams that
no longer fit: one scan of the rows) or finds the next sender (one or two
scans) and, when its datagram may not go, `unsendable` refuses it and checks
its socket's sources again (`A` the host's address lists, `E` the send
queues). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

/-- The scan reads each remaining socket once and stops at the first
failed socket with a queued datagram, after a single refusal. -/
theorem Udp.queue_failed_v6_loop_rounds_le {M : Type _} {Meta : Type _} {Payload : Type _} {Rows : Type _} {Addresses : Type _}
    (mem : memory.Memory M Meta Payload Rows Addresses) (s : Udp M Meta Payload Rows Addresses)
    (count index : Usize) :
    Bounded (Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
      s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key s.ephemeral_binds
      s.deferred_at s.bootstrap s.too_big s.config count index) ((count.val - index.val) * 2 + Udp.refuse.cost) := by
  generalize remaining : count.val - index.val = rounds
  induction rounds using Nat.strong_induction_on generalizing index with
  | h rounds ih =>
    subst rounds
    rw [Udp.queue_failed_v6_loop]
    bound_ite
    · obtain ⟨next, advance, nextIndex⟩ := Loop.loopIndex_next index count (by scalar_tac)
      have tail := ih (count.val - next.val) (by scalar_tac) next rfl
      clear ih
      bound_done_split
    · bound_done

/-- Refilling the report slot costs one row-count read, one scan and at
most one refusal. -/
theorem Udp.queue_failed_v6.work {M : Type _} {Meta : Type _} {Payload : Type _} {Rows : Type _} {Addresses : Type _}
    (mem : memory.Memory M Meta Payload Rows Addresses) (s : Udp M Meta Payload Rows Addresses)
    {count : Usize}
    (rows : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count) :
    Bounded (Udp.queue_failed_v6 mem s) (2 * count.val + Udp.refuse.cost + 2) := by
  have scan := Udp.queue_failed_v6_loop_rounds_le mem s count 0#usize
  unfold Udp.queue_failed_v6
  bound_done_split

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
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull memoryMemoryInst self now) (15 * n.val + 3 * A + 200 + E * (A + 12)) := by
  have hMDc := fun o s2 c h => (hMD o s2 c h).1
  have hMDa4 := fun o s2 c h => (hMD o s2 c h).2.1
  have hMDa6 := fun o s2 c h => (hMD o s2 c h).2.2.1
  have hMDe := fun o s2 c h => (hMD o s2 c h).2.2.2
  have hRefill := Udp.queue_failed_v6.work memoryMemoryInst { self with send_error := none } hc
  have hDroppedCount : ∀ s1 c,
      (Udp.drop_unfit memoryMemoryInst { self with send_error := none }).run = ok (s1, c) →
      memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n :=
    fun s1 c run => (Udp.drop_unfit_count memoryMemoryInst { self with send_error := none } hRows run).trans hc
  unfold
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  bound_done_split

end fictionet_layer_udp.Counted
