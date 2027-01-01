import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollTcpLeavingSwept
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls
import StackProofs.Top.Glue.PollTcpStateAtRow
import StackProofs.Top.Glue.PollTcpTableRanCloseEntries
import StackProofs.Lemmas.TcpSettledRows
import TcpLayer.Top.Calls.ListenAborted
import TcpLayer.Top.Calls.OpenKeeps
import TcpLayer.Top.Wake.SettleClears

/-! # What is left of a listening socket that is removed

Nothing: its row owes no reset and no report, so its entry is free at once, and no reset waits in TCP that did not
wait before. The host counts no new name. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (SlotSome)
open fictionet_layer_tcp (Tcp)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {ss last : p.Sockets} {one two : p.TcpTable} {h : sockets.TcpHandle}
  {slot : Usize} {es : Slice sockets.TcpEntry}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem listening_row {row : fictionet_layer_tcp.conn.Conn p.B p.G} (held : SlotSome Mem one.host slot row)
    (listens : sockets.tcp.TcpSockets.state_at p.tcp one slot = ok .Listen) : row.incarnation.state = .Listen := by
  rw [tcp_state_at held.choose_spec.2.2] at listens
  cases state : row.incarnation.state <;> simp_all [tcpSocketState]

/-- The row is aborted, its reports are pulled, and it is settled at once. -/
private theorem remove_listening (live : TcpTableLive p m one) {row : fictionet_layer_tcp.conn.Conn p.B p.G}
    (held : SlotSome Mem one.host slot row) (listens : row.incarnation.state = .Listen) (owned : row.orphaned = false)
    (run : sockets.tcp.TcpSockets.remove p.tcp one slot = ok two) :
    sockets.tcp.TcpSockets.leaving p.tcp two slot ≠ ok true ∧ two.host.owed_len = one.host.owed_len ∧
      two.host.generation = one.host.generation := by
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  obtain ⟨aborted, host, _, abort, left, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp left
  obtain ⟨_, mid, did, _, pulled, settle, ends⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp freed
  have after := live.ran (two := { one with host }) (opens := fun _ => False) (.of_abort_at laws.rows abort)
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, there, over⟩, owed, number⟩ :=
    TcpTop.abort_at_listen rel held listens owned
      (any_mtu_ran (TcpTop.abort_at_any_mtu (mem := Mem) one.now slot) abort m.base.mtu)
  have taken := StackEffect.tcpSockets_pull_reports_taken pulled
  have kept : TcpTop.OpenKeeps Mem host mid.host := (StackEffect.reports_taken_keep
    (fun kept run => kept.trans (.of_pull laws ⟨_, kept.rows.count.trans there.choose_spec.1⟩ run)) taken (.refl host)).1
  obtain ⟨_, there, _, rfl⟩ := kept.rows.forth slot _ there
  obtain ⟨_, -, pulls⟩ := tcp_pull_reports_calls (laws := laws) (mtu := m.base.mtu) (opens := fun _ => False) pulled
  obtain ⟨_, _, rel⟩ := (after.of_host rfl).ran pulls.ran
  obtain ⟨_, _, -, -, quiet, -⟩ := tcp_pull_reports_rows laws.rows (Machines.Storage.RowsAgree.refl _ _) pulled
  have told := TcpTop.reports_none rel quiet there
  obtain ⟨⟨_, there, over, told⟩, owed', number'⟩ := settle.keep (I := fun host : Tcp p.TM p.B p.G p.C p.O =>
      (∃ row, SlotSome Mem host slot row ∧ TcpTop.RowOver row ∧ row.reports.pending = false) ∧
        host.owed_len = mid.host.owed_len ∧ host.generation = mid.host.generation) memory (fun held _ run => by
      obtain ⟨⟨row, there, over, told⟩, same⟩ := held
      refine ⟨TcpTop.settle_over laws run there over told, ?_⟩
      obtain ⟨_, _, rfl⟩ := (TcpTop.settle_clears laws ⟨_, there.choose_spec.1⟩
        (fun _ again _ => .inl (TcpLayerTopJoin.SlotSome.unique there again ▸ over.2)) run).host
      exact same) ⟨⟨_, there, over, told⟩, rfl, rfl⟩
  obtain rfl : did = true := Bool.eq_true_of_not_eq_false fun no => (no ▸ settle).left laws there told over
  obtain ⟨_, _, _, lent, rfl⟩ := ends.resolve_left fun no => nomatch no.1
  exact ⟨fun leaves => (leaving_freed p.storage.tcpEntries lent rfl leaves).1 rfl, owed'.trans (kept.owed_len.trans owed),
    number'.trans (kept.generation.trans number)⟩

/-- `remove` of a listening socket frees its entry, and no other entry changes its state, tag or generation. -/
theorem socketSet_remove_tcp_listening (live : TcpTableLive p m ss.tcp) (table : TcpRowsNumbered p.tcp ss.tcp)
    (counted : TcpEntriesCounted p.tcp ss.tcp) (minted : h.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp ss.tcp h = ok (.Ok slot))
    (listens : sockets.tcp.TcpSockets.state_at p.tcp ss.tcp slot = ok .Listen)
    (run : sockets.SocketSet.remove_tcp p.tcp p.udp ss h = ok (.Ok (), last))
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es) :
    last.tcp.host.owed_len = ss.tcp.host.owed_len ∧ last.tcp.host.generation = ss.tcp.host.generation ∧ ∃ es',
      p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref last.tcp.entries = ok es' ∧ es'.length = es.length ∧
      ∀ (i : Usize) (e e' : sockets.TcpEntry), es[i]? = some e → es'[i]? = some e' → e'.generation = e.generation ∧
        if i = slot then e'.state = .Free else e'.state = e.state ∧ e'.tag = e.tag := by
  obtain ⟨calls, named, -⟩ := public_tcp_remove_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu) p.storage.tcpLayer.rows
    p.storage.tcpMemory run
  obtain ⟨-, -, -, -, _, _, _, _, _, settled, again, -, -, -, readLast, length, gone, others⟩ :=
    public_tcp_remove_ok_entries p.storage.tcpEntries run named read
  cases Library.ok_inj (row.symm.trans again)
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨-, no, -⟩ | ⟨_, _, again, removed, -, rfl⟩
  · cases no
  cases Library.ok_inj (row.symm.trans again)
  obtain ⟨_, e, again, -, here, -⟩ := tcpSockets_row_of_ok_iff.mp row
  cases Library.ok_inj (again.symm.trans read)
  obtain ⟨old, held⟩ := table.seated.row es read slot e here
  obtain ⟨stays, owed, number⟩ := remove_listening live held (listening_row held listens)
    (table.named es read slot e old here (counted.named minted row read here) held).owned removed
  refine ⟨owed, number, _, readLast, length, fun i e₀ e' was now => ?_⟩
  by_cases own : i = slot
  · subst own
    obtain ⟨_, now', -, -, -, generation, state⟩ := gone e₀ was
    cases now.symm.trans now'
    refine ⟨generation, (ite_eq_left rfl).mpr ?_⟩
    cases settled with
    | true => exact state
    | false => exact (stays (leaving_entry.mpr ⟨_, _, readLast, now, state⟩)).elim
  · cases now.symm.trans (others i e₀ own was)
    have keeps := tcpEntryAfterCalls_keeps i e₀ calls
    exact ⟨keeps.2.2.1, (ite_eq_right own).mpr ⟨keeps.1, keeps.2.1⟩⟩

end StackGlue.Poll
