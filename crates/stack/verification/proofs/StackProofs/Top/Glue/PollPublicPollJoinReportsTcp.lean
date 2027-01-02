import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Effect.Sockets.RoomsEnded
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Lemmas.TcpSettleAsked
import StackProofs.Top.Glue.PollPublicPollJoinReports
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSettled
import StackProofs.Top.Glue.SliceEntryWritten

/-! # The entries after TCP's reports are pulled, and after the sweep

Each report is written in the entry of its row as it is pulled. The sweep then only frees entries that are leaving. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LayerEvSettle SettleSized settleWith tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.TcpTable} {events : List LayerEvSettle}

/-- The entry at `row` is changed by `f`, and that is what `events` say. -/
theorem TcpReportsKept.written {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → p.TE} {row : Usize}
    {f : sockets.TcpEntry → sockets.TcpEntry}
    (lent : p.tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back))
    (wrote : after.entries = back (entries.set_opt row (entries[row]?.map f)))
    (told : ∀ slot e, entries.val[slot.val]? = some e → ∃ state room,
      (if row = slot then f e else e) = { tcpEntryTold slot events e with state, room } ∧ (state = e.state ∨ e.state = .Leaving ∧ state = .Free))
    (calm : ∀ slot memory, ¬ BringsMemory events slot memory) : TcpReportsKept before after events := by
  intro old read
  obtain ⟨_, _, read', lent', keep⟩ := p.storage.tcpEntries before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lent')
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  have length : (entries.set_opt row (entries[row]?.map f)).length = entries.length := by simp [Slice.length, Slice.set_opt_val_eq]
  refine ⟨_, by rw [wrote]; exact keep _ length, fun slot e here => ?_,
    fun slot memory brings => (calm slot memory brings).elim, length⟩
  obtain ⟨state, room, told, same⟩ := told slot e here
  exact ⟨state, room, by rw [slice_set_opt_map, here, Option.map_some, told], same⟩

/-- One pull that handed `notice` up. -/
theorem TcpReportsKept.pulled {now : U64} {notice : TcpNotice}
    (read : (TcpLayerTopInv.tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).pull before.host now = ok (.Up notice, after.host))
    (one : sockets.tcp.TcpSockets.pull_one p.tcp before now = ok (true, after)) :
    TcpReportsKept before after (TcpTop.callEvents (pullCalls [.Up notice])) := by
  obtain ⟨_, _, pull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans pull)
  cases notice with
  | Report told' =>
    obtain ⟨_, _, lent, wrote⟩ := StackEffect.tcpSockets_keep_report_iff.mp told.2
    exact .written lent (congrArg (·.entries) wrote) (fun slot e _ => ⟨e.state, e.room, by
      obtain ⟨_, _, is⟩ := tcpEntryTold_keeps slot (TcpTop.callEvents (pullCalls [.Up (.Report told')])) e
      rw [is]; exact is, .inl rfl⟩) (by simp [BringsMemory, TcpTop.callEvents, pullCalls])
  | _ => exact (TcpReportsKept.of_entries (congrArg (·.entries) told.2)).silent (fun _ _ => rfl) (by
      simp [BringsMemory, TcpTop.callEvents, pullCalls])

/-- All the pulls of a poll. -/
theorem TcpPullReportReads.reported {now : U64} {reads : List (TcpNotice × p.TcpTable)}
    (run : TcpPullReportReads p.tcp now before reads after) :
    TcpReportsKept before after (TcpTop.callEvents (pullCalls (reads.map (fun r => .Up r.1) ++ [.Nothing]))) := by
  induction run with
  | last _ => exact (TcpReportsKept.of_entries rfl).silent (fun _ _ => rfl) (by simp [BringsMemory, TcpTop.callEvents, pullCalls])
  | step read one _ ih => exact (TcpReportsKept.pulled read one).trans ih

private theorem entry_of_leaving {slot : Usize} {es : Slice sockets.TcpEntry}
    (leaving : sockets.tcp.TcpSockets.leaving p.tcp before slot = ok true)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok es) :
    ∃ e, es.val[slot.val]? = some e ∧ e.state = .Leaving := by
  obtain ⟨_, read', gone⟩ := StackEffect.tcpSockets_leaving_iff.mp leaving
  cases Library.ok_inj (read.symm.trans read')
  rw [slice_getElem?_eq_val] at gone
  cases here : es.val[slot.val]? with
  | none => simp [here] at gone
  | some e =>
    refine ⟨e, rfl, ?_⟩
    cases state : e.state <;> first | rfl | simp [StackEffect.isLeaving, here, state] at gone

/-- A settlement of a row that a socket left. Where rows take their memory at an open, it may bring memory that has no
place. -/
private theorem TcpReportsKept.settled {slot : Usize} {sizes} {did : Bool} (kept : TcpReportsKept before after [])
    (leaving : sockets.tcp.TcpSockets.leaving p.tcp before slot = ok true)
    (brought : ∀ memory, sizes = some memory → memory = StackEffect.noPlaces ∧ p.tcp.AT_OPEN = ok true) :
    TcpReportsKept before after (TcpTop.callEvents (settleCalls [((slot, sizes), did)])) := by
  intro old read
  obtain ⟨new, readNew, each, -, length⟩ := kept old read
  refine ⟨new, readNew, each, fun at_ memory brings => ?_, length⟩
  obtain ⟨rfl, is⟩ : at_ = slot ∧ some memory = sizes := by
    simpa [BringsMemory, TcpTop.callEvents, settleCalls] using brings
  obtain ⟨rfl, whether⟩ := brought memory is.symm
  exact ⟨whether, StackEffect.noPlaces_bare, entry_of_leaving leaving read⟩

/-- The entry of a row that a socket left is made free. -/
private theorem TcpReportsKept.freed {slot : Usize} {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → p.TE}
    (leaving : sockets.tcp.TcpSockets.leaving p.tcp before slot = ok true)
    (lent : p.tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (es, back))
    (wrote : after.entries = back (es.set_opt slot (es[slot]?.map fun e => { e with state := .Free }))) :
    TcpReportsKept before after [] := by
  refine .written lent wrote (fun at_ e here => ?_) nofun
  obtain ⟨_, _, read, lent', _⟩ := p.storage.tcpEntries before.entries
  cases Library.ok_inj (lent.symm.trans lent')
  by_cases own : slot = at_
  · subst own
    obtain ⟨_, there, left⟩ := entry_of_leaving leaving read
    cases here.symm.trans there
    exact ⟨.Free, e.room, ite_eq_left rfl, .inr ⟨left, rfl⟩⟩
  · exact ⟨e.state, e.room, ite_eq_right own, .inl rfl⟩

/-- From `before` to `after` the host made settlements alone, and the entries hold what they tell. -/
def OnlySettled (mtu : U32) (now : U64) (before after : p.TcpTable) : Prop :=
  ∃ settled, TcpTop.CallsRan p.tcp.fictionet_layer_tcpmemoryMemoryInst mtu (fun _ => True) now before.host
    (settleCalls settled) after.host ∧ TcpReportsKept before after (TcpTop.callEvents (settleCalls settled))

private theorem OnlySettled.step {mtu : U32} {now : U64} {slot : Usize} {did : Bool} {mid : p.TcpTable} {memoryOf sizes}
    (rest : OnlySettled mtu now mid after) (leaving : sockets.tcp.TcpSockets.leaving p.tcp before slot = ok true)
    (sized : SettleSized p.tcp.fictionet_layer_tcpmemoryMemoryInst memoryOf sizes)
    (run : settleWith p.tcp.fictionet_layer_tcpmemoryMemoryInst memoryOf before.host slot sizes = ok (did, mid.host))
    (brought : ∀ memory, sizes = some memory → memory = StackEffect.noPlaces ∧ p.tcp.AT_OPEN = ok true)
    (kept : TcpReportsKept before mid []) : OnlySettled mtu now before after := by
  obtain ⟨settled, ran, reports⟩ := rest
  exact ⟨((_, _), _) :: settled, .call sized trivial (by
    dsimp only [tcpHostApiWithSettleOn]; rw [run, Std.bind_ok, uncurry_apply_pair]) ran,
    (kept.settled leaving brought).trans reports⟩

private theorem OnlySettled.settled {mtu : U32} {now : U64} {slot : Usize} {did : Bool} {mid : p.TcpTable}
    (rest : OnlySettled mtu now mid after) (leaving : sockets.tcp.TcpSockets.leaving p.tcp before slot = ok true)
    (settle : StackEffect.TcpSettled p.tcp before.host slot did mid.host) (kept : TcpReportsKept before mid []) :
    OnlySettled mtu now before after := by
  obtain ⟨back, settle⟩ := settle
  have rest host := rest.step (did := did) (before := { before with host }) (memoryOf := fun _ => none) (sizes := none) (by exact leaving)
    trivial
  obtain ⟨rfl, -⟩ | ⟨whether, _, _, sized, run⟩ := back.asked p.storage.tcpMemory
  · exact rest _ settle nofun kept
  · exact (rest _ settle nofun (by exact kept)).step leaving sized run
      (fun _ is => ⟨(Option.some.inj is).symm, whether⟩) (.of_entries rfl)

/-- The sweep over the rows of leaving entries is settlements, which take no time: they are host calls at any. -/
theorem swept_ran {mtu : U32} {now : U64} {rows i : Usize} (walk : StackEffect.Swept p.tcp rows i before after) :
    OnlySettled mtu now before after := by
  induction walk with
  | over => exact ⟨[], .nil _, .of_entries rfl⟩
  | stays _ _ _ _ ih => exact ih
  | @owes _ _ host s _ _ _ leaving settle _ ih =>
    exact ih.settled (mid := { s with host }) leaving settle (.of_entries rfl)
  | frees _ _ leaving settle lent _ ih => exact ih.settled leaving settle (.freed leaving lent rfl)

/-- Rooms that a poll ends say nothing of a report. -/
theorem TcpReportsKept.roomsEnded {entries : p.TE} {epoch : U64} {mark : Bool}
    (ended : StackEffect.RoomsEnded p.tcp before entries epoch mark) :
    TcpReportsKept before { before with entries } [] := by
  have left := ended.left
  split at left
  · intro old read
    obtain ⟨_, new, read', readNew, length, same⟩ := left.read p.storage.tcpEntries
    obtain rfl := Library.ok_inj (read'.symm.trans read)
    refine ⟨new, readNew, fun slot e here => ?_, nofun, length⟩
    have there := List.getElem?_eq_getElem (l := new.val) (Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here).1 length.symm)
    obtain ⟨_, was, now⟩ := same _ _ there
    obtain rfl := Option.some.inj (here.symm.trans was)
    exact ⟨_, _, there.trans (congrArg some now), .inl rfl⟩
  · exact .of_entries left

/-- The sweep at the end of a poll: host calls alone, at the clock of the TCP table, and the closed UDP sockets with
nothing left to send leave their rows. It answers true when a mark was set or a call gave a report, and the entries hold
the reports. -/
theorem finish_egress_poll_ran (mtu : U32) {ss out : p.Sockets} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, out)) :
    out = { ss with tcp := out.tcp, udp := out.udp, arrived_changed := false } ∧ StackEffect.UdpSwept p.udp ss.udp out.udp ∧
      ∃ calls, TcpTop.CallsRan p.tcp.fictionet_layer_tcpmemoryMemoryInst mtu (fun _ => True)
        ss.tcp.now ss.tcp.host calls out.tcp.host ∧
        (∀ e ∈ TcpTop.callEvents calls, ¬ TcpUserEvent e) ∧
        (SocketsMarked ss ∨ (∃ call ∈ calls, TellsReport (.up (.answer call.2))) → swept = true) ∧
        TcpReportsKept ss.tcp out.tcp (TcpTop.callEvents calls) := by
  replace run := StackEffect.socketSet_finish_egress_poll_ran run
  obtain ⟨_, _, run, -, left, rfl⟩ := run
  unfold sockets.upper.SocketSet.finish_tcp_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, left, [], .nil _, List.forall_mem_nil _, by simp [SocketsMarked, touched], .of_entries rfl⟩
  | true =>
    rw [touched, ite_eq_left rfl] at run
    obtain ⟨⟨_, _, _⟩, marks, run⟩ := Library.bind_ok_inv run
    have rooms := TcpReportsKept.roomsEnded (StackEffect.rooms_ended marks)
    simp only [Std.uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨rfl, left, [], .nil _, List.forall_mem_nil _, by simp +contextual [SocketsMarked, or_imp], rooms⟩
    | true =>
      rw [pending, ite_eq_left rfl] at run
      obtain ⟨⟨told, ts⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine ⟨rfl, left, ?_⟩
      obtain ⟨left, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settle
      obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      obtain ⟨reads, read, some_, pulls⟩ := tcp_pull_report_reads p.tcp pull
      obtain ⟨_, settles, swept⟩ := swept_ran (mtu := mtu) (now := ss.tcp.now) walk
      obtain ⟨host, entries⟩ : ts.host = left.host ∧ ts.entries = left.entries := by
        rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
      refine ⟨_, host ▸ pulls.hostRan.trans settles, ?_, ?_, ?_⟩
      · rw [TcpTop.callEvents, List.flatMap_append]
        exact List.forall_mem_append.mpr ⟨pullCalls_no_user _, settleCalls_no_user _⟩
      · rintro ((mark | ⟨_, mark⟩) | ⟨call, here, report⟩)
        · simp [mark]
        · simp [mark]
        rcases List.mem_append.mp here with here | here
        · have := pullCalls_tell ⟨call, here, report⟩
          simp [some_, this]
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp here
          cases report
      · rw [TcpTop.callEvents, List.flatMap_append]
        have reports := swept.trans (.of_entries entries)
        rw [List.append_nil] at reports
        exact rooms.trans (read.reported.trans reports)

#print axioms finish_egress_poll_ran

end StackGlue.Poll
