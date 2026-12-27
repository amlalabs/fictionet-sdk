import StackProofs.Top.Glue.TcpPrepare
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import UdpLayer.Lemmas.Rfc.SendQueue
import CoreProofs.Lemmas.RowsAgree

/-! Empty transport prepares that the native poll can skip. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_layer_udp

set_option autoImplicit false

open Machines.Storage (RowsAgree)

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

/-- A quiet TCP row before its wake offers nothing, but its borrowed row
is still written back through the storage closure. -/
private theorem tcp_offer_before_row_wake
    (mem : fictionet_layer_tcp.memory.Memory T B G C O)
    {host : Tcp T B G C O} {row : conn.Conn B G} {index : Usize} {now : U64}
    {back : Option (conn.Conn B G) → C}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows index = ok (some row, back))
    (quiet : row.owes = false)
    (early : now < row.incarnation.timers.wake)
    (hostEarly : host.clock < row.incarnation.timers.wake) :
    Tcp.offer mem host index now = ok (none, { host with rows := back (some row) }) := by
  rw [TcpEffect.Tcp.offer_eq, read, Std.bind_ok]
  simp only [uncurry_apply_pair]
  by_cases active : TcpLayerTier1.offerWakeActive row = true
  · by_cases hostLater : now < host.clock
    · simp only [active, hostLater, ↓reduceIte, Std.bind_ok, not_le_of_gt hostEarly,
        quiet, Bool.false_eq_true]
    · simp only [active, hostLater, ↓reduceIte, Std.bind_ok, not_le_of_gt early,
        quiet, Bool.false_eq_true]
  · simp only [active, ↓reduceIte, quiet, Bool.false_eq_true]

/-- A one-row TCP host with no owed or deferred sends offers no frame
before its row wake. The receipt retains the actual storage writeback. -/
theorem tcp_prepare_before_single_row_wake
    (mem : fictionet_layer_tcp.memory.Memory T B G C O)
    {host : Tcp T B G C O} {row : conn.Conn B G} {now : U64}
    {back : Option (conn.Conn B G) → C}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok 1#usize)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows 0#usize =
      ok (some row, back))
    (quiet : row.owes = false)
    (early : TcpLayerStepClock.clockAt now < row.incarnation.timers.wake)
    (hostEarly : host.clock < row.incarnation.timers.wake)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8) :
    (tcpLayer mem).prepare host now = ok (none, { host with rows := back (some row), prepared := .Nothing }) := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host now = _
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, Std.bind_ok]
  have empty : ¬ 0#usize > 0#usize := lt_irrefl _
  have one : (1#usize : Usize) > 0#usize := by decide
  have start : (if host.turn < 1#usize then ok host.turn else ok 0#usize) = ok 0#usize := by
    by_cases first : host.turn < 1#usize
    · have atZero : host.turn = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
      rw [ite_eq_left first, atZero]
    · exact ite_eq_right first
  have step := tcp_offer_before_row_wake mem read quiet early hostEarly
  have zeroOne : (0#usize : Usize).val < (1#usize : Usize).val := by decide
  obtain ⟨oneStep, added, value⟩ := Library.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have advance : (0#usize : Usize) + 1#usize = ok 1#usize :=
    added.trans (congrArg ok (UScalar.eq_of_val_eq (by scalar_tac)))
  simp only [owed, deferred, empty, decide_false, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, count, one, start, Std.bind_ok]
  rw [TcpEffect.Tcp.choose_len_loop1_eq _ _ _ _ _ _ zeroOne zeroOne, step, Std.bind_ok,
    uncurry_apply_pair, advance, Std.bind_ok]
  simp only [↓reduceIte, Std.bind_ok, uncurry_apply_pair, ← owed, ← deferred]

/-- The future-wake prepare preserves the count and every visible TCP
row even when a generic storage implementation writes internal metadata. -/
theorem tcp_prepare_before_single_row_wake_reads
    (mem : fictionet_layer_tcp.memory.Memory T B G C O)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : Tcp T B G C O} {row : conn.Conn B G} {now : U64}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok 1#usize)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows 0#usize = ok (some row))
    (quiet : row.owes = false)
    (early : TcpLayerStepClock.clockAt now < row.incarnation.timers.wake)
    (hostEarly : host.clock < row.incarnation.timers.wake)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8) :
    ∃ rows,
      (tcpLayer mem).prepare host now = ok (none, { host with rows, prepared := .Nothing }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok 1#usize ∧
      ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i := by
  obtain ⟨found, back, foundRow, borrowed⟩ := rowsLaw.1 host.rows 0#usize
  have same := Library.ok_inj (foundRow.symm.trans read)
  subst found
  obtain ⟨sameCount, sameRows⟩ := rowsLaw.2.1 host.rows 0#usize row back borrowed row
  refine ⟨back (some row), tcp_prepare_before_single_row_wake mem count borrowed quiet early hostEarly owed deferred,
    sameCount.trans count, ?_⟩
  intro i
  rw [sameRows]
  by_cases selected : i = 0#usize
  · rw [selected, read, ite_eq_left rfl]
  · exact ite_eq_right selected

/-- The joined quiet prepare can start from a TCP table that already
differs from the native one. Keep the writeback produced by that table. -/
theorem tcp_prepare_before_single_row_wake_related
    (mem : fictionet_layer_tcp.memory.Memory T B G C O)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {host : Tcp T B G C O} {row : conn.Conn B G} {now : U64} {joinedRows : C}
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows joinedRows)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok 1#usize)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows 0#usize = ok (some row))
    (quiet : row.owes = false)
    (early : TcpLayerStepClock.clockAt now < row.incarnation.timers.wake)
    (hostEarly : host.clock < row.incarnation.timers.wake)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (noReservation : host.prepared = .Nothing) :
    ∃ writtenRows,
      (tcpLayer mem).prepare { host with rows := joinedRows } now =
        ok (none, { host with rows := writtenRows }) ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows writtenRows := by
  obtain ⟨writtenRows, prepared, writtenCount, writtenRowsEq⟩ :=
    tcp_prepare_before_single_row_wake_reads mem rowsLaw
      (host := { host with rows := joinedRows }) (same.count.symm.trans count)
      ((same.row _).symm.trans read) quiet early hostEarly owed deferred
  refine ⟨writtenRows, ?_, ⟨count.trans writtenCount.symm, fun i => ?_⟩⟩
  · have sameHost : ({ host with rows := writtenRows, prepared := .Nothing } : Tcp T B G C O) =
        { host with rows := writtenRows } := by rw [← noReservation]
    exact prepared.trans (congrArg (fun next => ok (none, next)) sameHost)
  · exact (same.row i).trans (writtenRowsEq i).symm

#print axioms tcp_prepare_before_single_row_wake_related
#print axioms tcp_prepare_before_single_row_wake_reads
#print axioms tcp_prepare_before_single_row_wake
#print axioms tcp_prepare_empty
#print axioms udp_prepare_pending_error
#print axioms udp_prepare_empty

end StackGlue.Poll
