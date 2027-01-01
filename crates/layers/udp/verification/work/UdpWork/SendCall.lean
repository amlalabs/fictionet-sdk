import FictionetLayerUdpCounted.Udp_queue_anywhere_loop
import FictionetLayerUdpCounted.Socket_copied
import FictionetLayerUdpCounted.wrap_slot
import FictionetLayerUdpCounted.Udp_choose_source
import UdpWork.Holds
import UdpWork.Rows
import UdpWork.QueueMoves
import UdpLayer.Inv.Sim
import FictionetLayerUdpCounted.Udp_acquiring_sender
import CoreProofs.Lemmas.Loop.For
import FictionetLayerUdpCounted.Socket_receive
import FictionetLayerUdpCounted.Queue_push
import FictionetLayerUdpCounted.Queue_put
import DatagramsWork.Options4
import FictionetLayerUdpCounted.Udp_queue_at
import FictionetLayerUdpCounted.Udp_send
import FictionetLayerUdpCounted.Udp_acquiring_of

/-! # The work of `send` and `receive`

`send` queues the datagram on the first socket that takes it: at most one
try a row, each a push that copies the options (at most 40 octets) and the data.
`receive` copies the first queued datagram into the caller's buffer. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Queue.wrap_runs.work_le {M : Type _} {P : Type _}
    (coreconvertAsRefMSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M (Slice Meta))
    (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice Std.U8))
    (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice Std.U8)) (self : Queue M P) {T E : Nat}
    (hT : self.tail.val ≤ T) (hE : self.len.val ≤ E) :
    Bounded (Queue.wrap_runs coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self) (T * 4 + E * 8 + 8) := by
  have positive : ∀ gap : Usize, ¬ gap = 0#usize → 0 < gap.val := fun gap some_ => by scalar_tac
  have up := Queue.move_up.rounds_le coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
    coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self
  have kept := fun q' from_ end_ gap c => @Queue.move_up.len _ _ coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
    coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self q' from_ end_ gap c
  unfold Queue.wrap_runs Queue.rebase
  bound_done_split

counted_work Queue.put

/-- `push` moves the queue's runs at most once and copies the options and the data. -/
theorem Queue.push.work_le {M : Type _} {P : Type _}
    (coreconvertAsRefMSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M (Slice Meta))
    (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice Std.U8))
    (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice Std.U8)) (self : Queue M P)
    («local» remote : fictionet_core.addresses.Address) (port : Std.U16) (entry : Entry) (options data : Slice Std.U8)
    {T E : Nat} (hT : self.tail.val ≤ T) (hE : self.len.val ≤ E) :
    Bounded (Queue.push coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self «local» remote port entry options data)
      (T * 4 + E * 8 + 24 + options.length + data.length) := by
  unfold Queue.push Queue.reserve
  bound_done

theorem Udp.queue_anywhere_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) («local» :
    fictionet_core.addresses.Address) (remote : fictionet_core.addresses.Address) (port :
    Std.U16) (entry : Entry) (options data : Slice Std.U8) (count : Std.Usize) («at» : Std.Usize) {T E : Nat}
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hTx : ∀ j s, «at».val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        t j = ok (some s) → s.tx.tail.val ≤ T ∧ s.tx.len.val ≤ E) :
    Bounded (Udp.queue_anywhere_loop memoryMemoryInst t «local» remote port entry options data count «at»)
        ((count.val - «at».val) * (T * 4 + E * 8 + 28 + options.length + data.length)) := by
  revert hTx
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t «at» with
  | _ k ih =>
  intro hTx
  subst hk
  rw [Udp.queue_anywhere_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have hstep := Counted.mul_step (T * 4 + E * 8 + 28 + options.length + data.length) hnxtv (by scalar_tac : «at».val < count.val)
    have IH : ∀ t', (∀ j s, nxt.val ≤ j.val →
        memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = ok (some s) →
        s.tx.tail.val ≤ T ∧ s.tx.len.val ≤ E) →
        Bounded (Udp.queue_anywhere_loop memoryMemoryInst t' «local» remote port entry options data count nxt)
          ((count.val - nxt.val) * (T * 4 + E * 8 + 28 + options.length + data.length)) :=
      fun t' h' => ih _ (by scalar_tac) t' nxt rfl h'
    have hrow : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t
        «at» = ok (some s, back) → s.tx.tail.val ≤ T ∧ s.tx.len.val ≤ E := by
      intro s back hm
      obtain ⟨o, back', hat⟩ := hRows.law.agree t «at»
      rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact hTx «at» s (Nat.le_refl _) hat.row
    have hsome : ∀ s back s1, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t
        «at» = ok (some s, back) →
        ∀ j s', nxt.val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
            (back (some s1)) j = ok (some s') →
          s'.tx.tail.val ≤ T ∧ s'.tx.len.val ≤ E := by
      intro s back s1 hm j s' hj hr
      have hw := (hRows.law.write t «at» s back hm s1).rows j
      have hne : j ≠ «at» := by
        intro e
        subst e
        omega
      simp only [hne, ↓reduceIte] at hw
      rw [hw] at hr
      exact hTx j s' (by omega) hr
    have hnone : ∀ back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t «at»
        = ok (none, back) →
        ∀ j s', nxt.val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
            (back none) j = ok (some s') → s'.tx.tail.val ≤ T ∧ s'.tx.len.val ≤ E := by
      intro back hm j s' hj hr
      rw [hRows.none_back t «at» back hm] at hr
      exact hTx j s' (by omega) hr
    have htail : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t
        «at» = ok (some s, back) → s.tx.tail.val ≤ T := fun s back hm => (hrow s back hm).1
    have hlen : ∀ s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut t
        «at» = ok (some s, back) → s.tx.len.val ≤ E := fun s back hm => (hrow s back hm).2
    clear ih hrow
    bound_done_split
  · bound_done_split

theorem Socket.receive.work {M : Type _} {P : Type _} (coreconvertAsRefMSliceMetaInst :
    core.convert.AsRef M (Slice Meta)) (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M
    (Slice Meta)) (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice
    Std.U8)) (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice
    Std.U8)) (self : Socket M P) (handle : Std.Usize) (out : Slice Std.U8) :
    Bounded (Socket.receive coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst self handle out) (2 * out.length
        + 30) := by
  unfold Socket.receive
  bound_walk
  bound_prep
  all_goals (try simp only [Slice.len_val] at *)
  all_goals scalar_tac

end fictionet_layer_udp.Counted

counted_work fictionet_layer_udp.Counted.Udp.acquiring_sender {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
counted_work fictionet_layer_udp.Counted.Udp.acquiring_of {n : Usize}
  (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
namespace fictionet_layer_udp.Counted

variable {M : Type _} {Clause0_Meta Clause0_Payload Clause0_Rows : Type} {Clause0_Addresses : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses)
  (self : Udp M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) {n : Usize} {A T E : Nat}

theorem Udp.queue_anywhere.work («local» remote : fictionet_core.addresses.Address) (port : Std.U16)
    (entry : Entry) (options data : Slice Std.U8)
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hTx : ∀ j s, (0#usize : Usize).val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      self.rows j = ok (some s) → s.tx.tail.val ≤ T ∧ s.tx.len.val ≤ E) :
    Bounded (Udp.queue_anywhere memoryMemoryInst self «local» remote port entry options data)
      (n.val * (T * 4 + E * 8 + 28 + options.length + data.length) + 2) := by
  have h0 : (0#usize : Usize).val = 0 := by simp
  unfold Udp.queue_anywhere
  bound_walk
  all_goals (try simp only [h0, Nat.sub_zero] at *)
  all_goals scalar_tac

theorem Udp.queue_at.work («at» : Usize) («local» : fictionet_core.addresses.Address)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice Std.U8)) (entry : Entry) (options : Slice Std.U8)
    (hrow : ∀ i s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows
      i = ok (some s, back) → s.tx.tail.val ≤ T ∧ s.tx.len.val ≤ E) :
    Bounded (Udp.queue_at memoryMemoryInst self «at» «local» req entry options)
      (T * 4 + E * 8 + 26 + options.length + req.data.length) := by
  have htail := fun s back read => (hrow «at» s back read).1
  have hlen := fun s back read => (hrow «at» s back read).2
  unfold Udp.queue_at
  bound_done_split

theorem Udp.send.work (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice Std.U8))
    (hRows : UdpLayerSim.RowsOk memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hc : memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hA4 : ∀ s, memoryMemoryInst.AddressListInst.ipv4 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryMemoryInst.AddressListInst.ipv6 self.addresses = ok s → (Slice.len s).val ≤ A)
    (hTx : ∀ j s, (0#usize : Usize).val ≤ j.val → memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      self.rows j = ok (some s) → s.tx.tail.val ≤ T ∧ s.tx.len.val ≤ E) :
    Bounded (Udp.send memoryMemoryInst self req)
      (7 * n.val + 3 * A + n.val * (T * 4 + E * 8 + 68 + req.data.length) + T * 4 + E * 8 +
        req.data.length + 300) := by
  have h0 : (0#usize : Usize).val = 0 := by simp
  have hrow : ∀ i s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows
      i = ok (some s, back) → s.tx.tail.val ≤ T ∧ s.tx.len.val ≤ E := by
    intro i s back hm
    obtain ⟨o, back', hat⟩ := hRows.law.agree self.rows i
    rw [hat.row_mut, ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    exact hTx i s (by simp) hat.row
  have htail : ∀ i s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows
      i = ok (some s, back) → s.tx.tail.val ≤ T := fun i s back hm => (hrow i s back hm).1
  have hlen : ∀ i s back, memoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows
      i = ok (some s, back) → s.tx.len.val ≤ E := fun i s back hm => (hrow i s back hm).2
  have hopt := fictionet_interface_datagrams.Counted.Options4.bytes_run_len
  have more : ∀ k ≤ 40, n.val * (T * 4 + E * 8 + 28 + k + req.data.length) ≤
      n.val * (T * 4 + E * 8 + 68 + req.data.length) :=
    fun k few => Nat.mul_le_mul_left _ (by omega)
  unfold Udp.send
  bound_walk_split
  bound_prep
  all_goals (try simp only [h0, Nat.sub_zero] at *)
  all_goals scalar_tac

end fictionet_layer_udp.Counted
