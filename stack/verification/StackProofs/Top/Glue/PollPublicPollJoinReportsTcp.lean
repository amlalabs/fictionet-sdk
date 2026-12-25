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

theorem TcpReportsKept.of_entries (same : after.entries = before.entries) : TcpReportsKept before after [] :=
  fun old read => ⟨old, by rw [same]; exact read, fun _ e here => ⟨e.state, here⟩⟩

/-- Events without a report say nothing of an entry. -/
theorem TcpReportsKept.silent (kept : TcpReportsKept before after [])
    (none_ : ∀ slot e, tcpEntryTold slot events e = e) : TcpReportsKept before after events := fun old read =>
  let ⟨new, readNew, each⟩ := kept old read
  ⟨new, readNew, fun slot e here => by rw [none_]; exact each slot e here⟩

/-- The entry at `row` is changed by `f`, and that is what `events` say. -/
theorem TcpReportsKept.written {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → p.TE} {row : Usize}
    {f : sockets.TcpEntry → sockets.TcpEntry}
    (lent : p.tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back))
    (wrote : after.entries = back (entries.set_opt row (entries[row]?.map f)))
    (told : ∀ slot e, ∃ state, (if row = slot then f e else e) = { tcpEntryTold slot events e with state }) :
    TcpReportsKept before after events := by
  intro old read
  obtain ⟨_, _, read', lent', keep⟩ := p.storage.tcpEntries before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lent')
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  refine ⟨_, by rw [wrote]; exact keep _ (by simp [Slice.length, Slice.set_opt_val_eq]), fun slot e here => ?_⟩
  obtain ⟨state, told⟩ := told slot e
  exact ⟨state, by rw [slice_set_opt_map, here, Option.map_some, told]⟩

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
    exact .written lent (congrArg (·.entries) wrote) fun _ _ => ⟨_, rfl⟩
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
    exact TcpReportsKept.trans (one := []) (.written lent rfl fun _ _ => by split <;> exact ⟨_, rfl⟩) ih

/-- A settlement hands nothing up. -/
theorem settleCalls_silent (settled : List Usize) (slot : Usize) (e : sockets.TcpEntry) :
    tcpEntryTold slot (tcpHostEvents (settleCalls settled)) e = e := by
  induction settled with
  | nil => rfl
  | cons _ _ ih => exact ih

end StackGlue.Poll
