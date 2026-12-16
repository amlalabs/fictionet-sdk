import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseNative
import UdpLayer.Lemmas.QueueEntries

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Actual close preserves all accepted transmit octets, metadata and wait
tokens at their original slots. The settled branch only changes deferred
status; there is no terminal send or refusal in this call. -/
theorem UdpNativeClose.keeps_transmit_queue
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {capacity : Usize} {answer : core.result.Result Unit sockets.InvalidHandle}
    (closed : UdpNativeClose udp before after h capacity answer)
    (i : Usize) (old : Socket U P) (read : (udpRowsOf udp).row before.udp.rows i = ok (some old)) :
    ∃ landed, (udpRowsOf udp).row after.udp.rows i = ok (some landed) ∧
      landed.tx = old.tx ∧ landed.wait_v6 = old.wait_v6 := by
  cases closed with
  | refused _ same => exact ⟨old, same.symm ▸ read, rfl, rfl⟩
  | @closed mid slot entries entry oldRow _ _ _ _ marked reclaim _ =>
      by_cases same : i = slot
      · subst i
        obtain rfl := Library.ok_inj (marked.priorRow.symm.trans read)
        cases reclaim with
        | kept _ unchanged =>
            refine ⟨UdpQueue.closed old, ?_, rfl, rfl⟩
            rw [unchanged, marked.rows, ite_eq_left rfl]
            rfl
        | freed _ _ _ _ _ rows =>
            refine ⟨{ UdpQueue.closed old with deferred := false }, ?_, rfl, rfl⟩
            rw [rows, ite_eq_left rfl]
            rfl
      · have midRow : (udpRowsOf udp).row mid.udp.rows i = ok (some old) := by
          rw [marked.rows, ite_eq_right same]
          exact read
        cases reclaim with
        | kept _ unchanged => exact ⟨old, unchanged.symm ▸ midRow, rfl, rfl⟩
        | freed _ _ _ _ _ rows =>
            refine ⟨old, ?_, rfl, rfl⟩
            rw [rows, ite_eq_right same]
            exact midRow

/-- The queue projection of a tracked wildcard is literally unchanged across
close, at the original row and FIFO index. The native buffer view is retained
because the entire TX queue is preserved. -/
theorem UdpNativeClose.keeps_queue_view
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {capacity : Usize} {answer : core.result.Result Unit sockets.InvalidHandle}
    (closed : UdpNativeClose udp before after h capacity answer)
    {i : Usize} {old : Socket U P} (read : (udpRowsOf udp).row before.udp.rows i = ok (some old))
    {entries : List Meta} {mbuf : Slice Meta} {payload : Slice U8}
    (view : UdpQueue.View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst old.tx entries mbuf payload) :
    ∃ landed, (udpRowsOf udp).row after.udp.rows i = ok (some landed) ∧ landed.wait_v6 = old.wait_v6 ∧
      UdpQueue.View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst landed.tx entries mbuf payload := by
  obtain ⟨landed, returned, tx, wait⟩ := closed.keeps_transmit_queue i old read
  exact ⟨landed, returned, wait, tx.symm ▸ view⟩

#print axioms UdpNativeClose.keeps_transmit_queue
#print axioms UdpNativeClose.keeps_queue_view

end StackGlue.Poll
