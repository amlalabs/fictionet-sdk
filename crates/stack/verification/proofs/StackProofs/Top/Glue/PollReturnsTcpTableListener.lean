import StackProofs.Top.Glue.PollPublicReachedSettingsTags
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls

/-! # A call on a listener keeps the TCP table

Each of its steps keeps the rows of the entries numbered and the table ready (`PublicCall.listener_steps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {ss after : p.Sockets}

/-- To write which socket comes next names no entry and lets none go. -/
theorem tcp_set_next_kept {table after : p.TcpTable} {h : sockets.TcpHandle} {next : Option sockets.TcpHandle}
    (run : sockets.tcp_calls.TcpSockets.set_next p.tcp table h next = ok after) : TcpTableKept p.tcp table after := by
  refine ⟨congrArg (·.count) (set_next_only run), ?_⟩
  rcases tcpSockets_set_next_written run with same | ⟨_, _, _, lent, wrote, -⟩
  · exact (TcpTableKept.same (congrArg (·.count) (set_next_only run)) same).entries
  · refine tcp_entry_written_meta p.storage.tcpEntries lent wrote fun e here _ eq => ?_
    obtain ⟨_, there, rfl⟩ := Option.map_eq_some_iff.mp eq
    cases here.symm.trans there
    exact ⟨rfl, rfl, rfl⟩

/-- What each step of a call on a listener finds of the TCP table, and keeps. -/
structure TcpTableStands (p : PublicProfile) (m : PublicModel p) (table : p.TcpTable) : Prop where
  live : TcpTableLive p m table
  numbered : TcpRowsNumbered p.tcp table
  ready : TcpTableReady p.tcp table

private theorem TcpTableStands.step (kept : TcpTableStands p m ss.tcp) (step : ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) ss after) :
    TcpTableStands p m after.tcp := by
  have entries := p.storage.tcpEntries
  have rows := p.storage.tcpLayer.rows
  have memory := p.storage.tcpMemory
  obtain ⟨live, numbered, ready⟩ := kept
  cases step with
  | next names run =>
    have alone := set_next_only run
    have same := tcp_set_next_kept run
    exact ⟨by rw [alone]; exact live,
      live.numbered_kept numbered (.of_host (congrArg (·.host) alone) (congrArg (·.now) alone)) same
        ((tcpOpenedKept_frame entries ss.tcp fun _ => False).set_next names run (.refl _)),
      ready.entries.keep same.count same.tags, fun none_ quiet => (congrArg (·.host) alone) ▸
        ready.resting (same.count.symm.trans none_) ((congrArg (·.pending) alone).symm.trans quiet)⟩
  | add run =>
    exact ⟨live.add_tcp run, live.numbered_add_tcp numbered run, live.ready_add_tcp numbered.seated.sized ready run⟩
  | setOptions names run =>
    exact ⟨live.ran (opens := fun _ => False) (public_tcp_set_options_ran run), live.numbered_set_options numbered run,
      ready.call names (tcp_set_options_kept entries run)⟩
  | listen names run =>
    exact ⟨live.ran (public_tcp_listen_calls (opens := fun _ => True) rows (fun _ _ => trivial) run).choose_spec.2.ran,
      live.numbered_listen ready.entries numbered names run, ready.call names (tcp_listen_kept entries run)⟩
  | release names run =>
    exact ⟨live.ran (public_tcp_release_ran rows memory run), live.numbered_release_tcp ready.entries numbered names run,
      ready.release_tcp entries rows names run⟩
  | remove names run =>
    exact ⟨live.ran (public_tcp_remove_ran rows memory run), live.numbered_remove_tcp numbered run,
      ready.remove_tcp entries rows names run⟩

/-- A fact that each step keeps, of a table that stands, is there after the call. -/
theorem TcpTableStands.listener {I : p.Sockets → Prop} (kept : TcpTableStands p m ss.tcp)
    (step : ∀ {ss after : p.Sockets}, TcpTableStands p m ss.tcp → ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) ss after →
      I ss → I after)
    (steps : ListenerSteps p.tcp p.udp (·.tag ≠ 0#u64) ss after) (start : I ss) :
    TcpTableStands p m after.tcp ∧ I after := by
  induction steps with
  | refl => exact ⟨kept, start⟩
  | tail _ one ih => exact ⟨ih.1.step one, step ih.1 one ih.2⟩

theorem TcpTableLive.listener_kept (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    (ready : TcpTableReady p.tcp ss.tcp) (steps : ListenerSteps p.tcp p.udp (·.tag ≠ 0#u64) ss after) :
    TcpRowsNumbered p.tcp after.tcp ∧ TcpTableReady p.tcp after.tcp :=
  have kept := (TcpTableStands.listener (I := fun _ => True) ⟨live, numbered, ready⟩ (fun _ _ => id) steps trivial).1
  ⟨kept.numbered, kept.ready⟩

end StackGlue.Poll
