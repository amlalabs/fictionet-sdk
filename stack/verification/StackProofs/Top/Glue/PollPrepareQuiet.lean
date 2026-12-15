import StackProofs.Top.Glue.TcpPrepare
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.StepClock
import UdpLayer.Lemmas.Rfc.SendQueue

/-! Empty transport prepares that the native poll can skip. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {T B G C O M U P Rows Addr : Type}

/-- With no rows, owed packet or deferral, TCP's prepare leaves an
already empty reservation unchanged. -/
theorem tcp_prepare_empty
    (mem : fictionet_layer_tcp.memory.Memory T B G C O)
    {host : Tcp T B G C O} {now : U64}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok 0#usize)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (prepared : host.prepared = .Nothing) :
    (tcpLayer mem).prepare host now = ok (none, host) := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host now = _
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
  have empty : ¬ 0#usize > 0#usize := lt_irrefl _
  have same : { host with prepared := .Nothing } = host := by rw [← prepared]
  simp only [owed, deferred, empty, decide_false, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, count, Std.bind_ok, uncurry_apply_pair]
  rw [← owed, ← deferred, same]

/-- With a pending send error, UDP has no frame to offer. The selection
was already cleared by the call that saved the error. -/
theorem udp_prepare_pending_error
    (mem : fictionet_layer_udp.memory.Memory M U P Rows Addr)
    {host : Udp M U P Rows Addr} {now : U64} {error : _}
    (pending : host.send_error = some error)
    (chosen : host.chosen = core.num.Usize.MAX) :
    (udpLayer mem).prepare host now = ok (none, host) := by
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host now = _
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  have same : { host with chosen := core.num.Usize.MAX } = host := by rw [← chosen]
  simp only [pending]
  rw [← pending, same]

/-- The same queue scan that lets native poll skip UDP also excludes any
candidate in an undeferred, empty UDP prepare. -/
theorem udp_prepare_empty
    (mem : fictionet_layer_udp.memory.Memory M U P Rows Addr)
    {host : Udp M U P Rows Addr} {now : U64} {count : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count host.rows = ok count)
    (readable : ∀ i, ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row host.rows i = ok row)
    (empty : ∀ i row, i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row host.rows i = ok (some row) → row.tx.len = 0#usize)
    (report : host.send_error = none) (deferred : host.deferred_at = core.num.U64.MAX)
    (chosen : host.chosen = core.num.Usize.MAX) :
    (udpLayer mem).prepare host now = ok (none, host) := by
  let start := if host.turn < count then host.turn else 0#usize
  have startIndex : (0#usize : Usize).val < count.val → start.val = (start.val + (0#usize : Usize).val) % count.val := by
    intro nonempty
    have fits : start.val < count.val := by
      unfold start
      split
      · assumption
      · exact nonempty
    change start.val = (start.val + 0) % count.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt fits]
  obtain ⟨answer, scanned, facts⟩ := UdpLayerRfc.next_sender_loop_spec mem host.rows count start.val readable
    count.val start 0#usize (by rfl) (by exact Nat.zero_le _) startIndex
  have noneFound : answer = none := by
    cases answer with
    | none => rfl
    | some index =>
      obtain ⟨row, read, queued⟩ := facts.queued
      exact (queued (empty index row facts.below read)).elim
  have noSender : Udp.next_sender mem host = ok none := by
    unfold Udp.next_sender
    rw [countRead, Std.bind_ok]
    by_cases fits : host.turn < count <;> simpa only [fits, ↓reduceIte, Std.bind_ok, start, noneFound] using scanned
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host now = _
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  have same : { host with chosen := core.num.Usize.MAX } = host := by rw [← chosen]
  simp only [report, deferred, ↓reduceIte, noSender, Std.bind_ok, uncurry_apply_pair]
  rw [← report, ← deferred, same]

#print axioms tcp_prepare_empty
#print axioms udp_prepare_pending_error
#print axioms udp_prepare_empty

end StackGlue.Poll
