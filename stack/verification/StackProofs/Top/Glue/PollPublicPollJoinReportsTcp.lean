import StackProofs.Effect.Sockets.RoomsEnded
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Top.Glue.PollPublicPollJoinReports
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSettled
import StackProofs.Top.Glue.SliceEntryWritten

/-! # The entries after TCP's reports are pulled, and after the sweep

Each report is written in the entry of its row as it is pulled. The sweep then only frees entries that are leaving. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LayerEvSettle)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.TcpTable} {events : List LayerEvSettle}

/-- The entry at `row` is changed by `f`, and that is what `events` say. -/
theorem TcpReportsKept.written {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → p.TE} {row : Usize}
    {f : sockets.TcpEntry → sockets.TcpEntry}
    (lent : p.tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back))
    (wrote : after.entries = back (entries.set_opt row (entries[row]?.map f)))
    (told : ∀ slot e, ∃ state room, (if row = slot then f e else e) = { tcpEntryTold slot events e with state, room }) :
    TcpReportsKept before after events := by
  intro old read
  obtain ⟨_, _, read', lent', keep⟩ := p.storage.tcpEntries before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lent')
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  refine ⟨_, by rw [wrote]; exact keep _ (by simp [Slice.length, Slice.set_opt_val_eq]), fun slot e here => ?_⟩
  obtain ⟨state, room, told⟩ := told slot e
  exact ⟨state, room, by rw [slice_set_opt_map, here, Option.map_some, told]⟩

/-- One pull that handed `notice` up. -/
theorem TcpReportsKept.pulled {now : U64} {notice : TcpNotice}
    (read : (tcpLayerTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).pull before.host now = ok (.Up notice, after.host))
    (one : sockets.tcp.TcpSockets.pull_one p.tcp before now = ok (true, after)) :
    TcpReportsKept before after (tcpHostEvents (pullCalls [.Up notice])) := by
  obtain ⟨_, _, pull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans pull)
  cases notice with
  | Report told' =>
    obtain ⟨_, _, lent, wrote⟩ := StackEffect.tcpSockets_keep_report_iff.mp told.2
    exact .written lent (congrArg (·.entries) wrote) fun _ _ => ⟨_, _, rfl⟩
  | _ => exact (TcpReportsKept.of_entries (congrArg (·.entries) told.2)).silent fun _ _ => rfl

/-- All the pulls of a poll. -/
theorem TcpPullReportReads.reported {now : U64} {reads : List (TcpNotice × p.TcpTable)}
    (run : TcpPullReportReads p.tcp now before reads after) :
    TcpReportsKept before after (tcpHostEvents (pullCalls (reads.map (fun r => .Up r.1) ++ [.Nothing]))) := by
  induction run with
  | last _ => exact (TcpReportsKept.of_entries rfl).silent fun _ _ => rfl
  | step read one _ ih => exact (TcpReportsKept.pulled read one).trans ih

theorem tcpSwept_reports {rows i : Usize} (walk : StackEffect.Swept p.tcp rows i before after) :
    TcpReportsKept before after [] := by
  induction walk with
  | over _ => exact .of_entries rfl
  | stays _ _ _ _ ih | owes _ _ _ _ _ ih => exact ih
  | frees _ _ _ _ lent _ ih =>
    exact TcpReportsKept.trans (one := []) (.written lent rfl fun _ _ => by split <;> exact ⟨_, _, rfl⟩) ih

/-- Rooms that a poll ends say nothing of a report. -/
theorem TcpReportsKept.roomsEnded {entries : p.TE} {epoch : U64} {mark : Bool}
    (ended : StackEffect.RoomsEnded p.tcp before entries epoch mark) :
    TcpReportsKept before { before with entries } [] := by
  have left := ended.left
  split at left
  · intro old read
    obtain ⟨_, new, read', readNew, length, same⟩ := left.read p.storage.tcpEntries
    obtain rfl := Library.ok_inj (read'.symm.trans read)
    refine ⟨new, readNew, fun slot e here => ?_⟩
    have there := List.getElem?_eq_getElem (l := new.val) (Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here).1 length.symm)
    obtain ⟨_, was, now⟩ := same _ _ there
    obtain rfl := Option.some.inj (here.symm.trans was)
    exact ⟨_, _, there.trans (congrArg some now)⟩
  · exact .of_entries left

/-- A settlement hands nothing up. -/
theorem settleCalls_silent (settled : List Usize) (slot : Usize) (e : sockets.TcpEntry) :
    tcpEntryTold slot (tcpHostEvents (settleCalls settled)) e = e := by
  induction settled with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- The sweep at the end of a poll: host calls alone, at the clock of the TCP table, and nothing outside the
TCP table. It answers true when a mark was set or a call gave a report, and the entries hold the reports. -/
theorem finish_egress_poll_ran (mtu : U32) {opens : Usize → Prop} {timed : Bool} {ss out : p.Sockets}
    {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, out)) :
    out = { ss with tcp := out.tcp, arrived_changed := false } ∧
      ∃ calls, TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer mtu opens timed ss.tcp.now ss.tcp.host calls out.tcp.host ∧
        (∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e) ∧
        (SocketsMarked ss ∨ (∃ call ∈ calls, TellsReport (.up (.answer call.2))) → swept = true) ∧
        TcpReportsKept ss.tcp out.tcp (tcpHostEvents calls) := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, [], .nil _, List.forall_mem_nil _, by simp [SocketsMarked, touched], .of_entries rfl⟩
  | true =>
    rw [touched, ite_eq_left rfl] at run
    obtain ⟨⟨_, _, _⟩, marks, run⟩ := Library.bind_ok_inv run
    have rooms := TcpReportsKept.roomsEnded (StackEffect.rooms_ended marks)
    simp only [Std.uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨rfl, [], .nil _, List.forall_mem_nil _, by simp +contextual [SocketsMarked, or_imp], rooms⟩
    | true =>
      rw [pending, ite_eq_left rfl] at run
      obtain ⟨⟨told, ts⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine ⟨rfl, ?_⟩
      obtain ⟨left, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settle
      obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      obtain ⟨reads, read, some_, _, pulls⟩ := tcp_pull_report_reads p.tcp pull
      obtain ⟨_, _, settles, agree, _⟩ := tcp_swept_rows p.storage.tcpLayer.rows (Machines.Storage.RowsAgree.refl _ _) walk
      obtain ⟨host, entries⟩ : ts.host = left.host ∧ ts.entries = left.entries := by
        rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
      refine ⟨_, host ▸ (pulls.hostRan.trans (settles.hostRan ss.tcp.now)).trans (.rows agree (.nil _)), ?_, ?_, ?_⟩
      · rw [List.append_nil, tcpHostEvents, List.flatMap_append]
        exact List.forall_mem_append.mpr ⟨pullCalls_no_user _, settleCalls_no_user _⟩
      · rintro ((mark | ⟨_, mark⟩) | ⟨call, here, report⟩)
        · simp [mark]
        · simp [mark]
        rcases List.mem_append.mp ((List.append_nil _) ▸ here) with here | here
        · have := pullCalls_tell ⟨call, here, report⟩
          simp [some_, this]
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp here
          cases report
      · rw [tcpHostEvents, List.flatMap_append, List.flatMap_append]
        exact rooms.trans ((read.reported.trans ((tcpSwept_reports walk).silent (settleCalls_silent _))).trans (.of_entries entries))

#print axioms finish_egress_poll_ran

end StackGlue.Poll
