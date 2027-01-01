import StackProofs.Effect.AddTcp
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Accept.TcpClockKept
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpCalls
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPolls
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollReturnsTcpTableListener
import StackProofs.Top.Glue.PollTcpLeavingKept
import StackProofs.Top.Glue.PollTcpNoneEnds
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls

/-! # Every public call keeps what stands of the rows that sockets left

`PublicReached.leaving_kept`: a call that is not a poll takes no mark back. It leaves the rows of other sockets as they
were, and no handle names a row that its socket left (`leaving_apart`), so it lets no socket go
(`leaving_stays`). `remove_tcp` and `release_tcp` make a row leave, and set both marks. A new socket set has no such row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open StackGlue.Poll StackEffect.Kept
open StackEffect.StorageSliceVec (TcpMemoryLaws)
open TcpLayerTopInv (SlotSome TcpStorageLaws)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

section

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle} {slot : Usize}
  {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- No handle names a row that its socket left. -/
theorem leaving_apart (counted : TcpEntriesCounted tcp one) (minted : handle.tag ≠ 0#u64)
    (leaves : sockets.tcp.TcpSockets.leaving tcp one slot = ok true) (at_ : Usize)
    (row : sockets.tcp.TcpSockets.row_of tcp one handle = ok (.Ok at_)) : slot ≠ at_ := by
  rintro rfl
  obtain ⟨_, _, read, here, left⟩ := leaving_entry.mp leaves
  cases (counted.named minted row read here).symm.trans left

/-- With both marks set nothing is asked. -/
theorem _root_.StackGlue.Poll.TcpLeavingKept.of_marks (on : one.touched = true ∧ one.pending = true) :
    TcpLeavingKept tcp one :=
  ⟨fun off => (nomatch on.1.symm.trans off), fun off => (nomatch on.2.symm.trans off)⟩

/-- A row that a step leaves to SEND as it was stands as it stood. -/
theorem row_stands {i : Usize} {old row : fictionet_layer_tcp.conn.Conn B G} {dialed : Bool}
    (frame : TcpSlotFrame tcp i one two dialed) (held : SlotSome Mem one.host i old) (slot : SlotSome Mem two.host i row) :
    ∃ old, SlotSome Mem one.host i old ∧ TcpTop.StandsAs old row ∧
      (dialed = false → row.reset = .None → old.reset = .None) := by
  obtain ⟨_, now, reads⟩ := frame.row old held.choose_spec.2.2
  obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans slot.choose_spec.2.2))
  exact ⟨old, held, ⟨reads.orphaned, reads.state⟩, fun plain => (reads.reset plain).symm.trans⟩

/-- A call on the socket of `handle`. An active OPEN that is taken (`dialed`) may take the reset of a row that leaves, and
marks the table. -/
theorem _root_.StackGlue.Poll.TcpLeavingStays.call (seated : TcpSeated tcp one)
    (counted : TcpEntriesCounted tcp one) (minted : handle.tag ≠ 0#u64)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (same : TcpCallKept tcp handle one two) (marks : MarksKept one two) {dialed : Bool}
    (frame : ∀ slot, (∀ at_, sockets.tcp.TcpSockets.row_of tcp one handle = ok (.Ok at_) → slot ≠ at_) →
      TcpSlotFrame tcp slot one two dialed)
    (marked : dialed = true → two.touched = true := by nofun) : TcpLeavingStays tcp one two where
  leaves _ := leaving_of_meta tcpEntries same.kept.entries
  pending := marks.2.2
  touched := marks.2.1
  rows i row leaves slot := by
    obtain ⟨es, e, read, here, -⟩ := leaving_entry.mp leaves
    obtain ⟨old, held⟩ := seated.row es read i e here
    obtain ⟨old, held, stands, owed⟩ := row_stands (frame i (leaving_apart counted minted leaves)) held slot
    exact ⟨old, held, stands, fun off =>
      owed (Bool.eq_false_of_not_eq_true fun on => nomatch off.symm.trans (marked on))⟩

theorem connect_touched {im : IpMemory} {i i' : ifaceOn! lm im} {remote endpoint}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem one handle i remote endpoint = ok (.Ok (), two, i')) :
    two.touched = true := by
  generalize said : core.result.Result.Ok () = answer at run
  cases StackEffect.tcpSockets_connect_ran run with
  | stale | busy | ends => cases said
  | @asked _ _ _ _ _ _ _ _ opened _ _ _ _ _ _ _ _ _ _ _ ended =>
    cases opened with
    | Err _ => cases said.trans ended.1
    | Ok _ =>
      obtain ⟨_, _, _, -, -, given⟩ := StackEffect.tcpSockets_finish_open_ran ended.2
      exact Bool.eq_true_of_not_eq_false fun off =>
        nomatch ((give_changed_leaves (.refl _)).of_run given).marks.2.1 off

theorem remove_marks (run : sockets.tcp.TcpSockets.remove tcp one slot = ok two) :
    two.touched = true ∧ two.pending = true := by
  obtain ⟨_, _, _, _, left, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp left
  have marks := ((free_if_settled_leaves (.refl _)).of_run freed).marks
  exact ⟨Bool.eq_true_of_not_eq_false fun off => (nomatch marks.2.1 off),
    Bool.eq_true_of_not_eq_false fun off => (nomatch marks.2.2 off)⟩

theorem release_marks (run : sockets.tcp.TcpSockets.release tcp one slot = ok two) :
    two.touched = true ∧ two.pending = true := by
  rcases StackEffect.tcpSockets_release_iff.mp run with ⟨_, removed⟩ | ⟨_, _, _, _, _, ⟨_, _, _, left, _, rfl⟩ | ⟨_, removed⟩⟩
  · exact remove_marks removed
  · obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp left
    exact ⟨rfl, rfl⟩
  · exact remove_marks removed

theorem _root_.StackGlue.Poll.TcpLeavingKept.remove_tcp (kept : TcpLeavingKept tcp before.tcp) {answer}
    (run : sockets.SocketSet.remove_tcp tcp udp before handle = ok (answer, after)) : TcpLeavingKept tcp after.tcp := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, _, removed, _, rfl⟩
  · exact kept
  · exact .of_marks (remove_marks removed)

theorem _root_.StackGlue.Poll.TcpLeavingKept.release_tcp (kept : TcpLeavingKept tcp before.tcp) {answer}
    (run : sockets.SocketSet.release_tcp tcp udp before handle = ok (answer, after)) :
    TcpLeavingKept tcp after.tcp := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, _, released, _, rfl⟩
  · exact kept
  · exact .of_marks (release_marks released)

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- `add_tcp` makes no entry leave, and leaves a row in use as it was. -/
theorem _root_.StackGlue.Poll.TcpLeavingStays.add_tcp (laws : TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp)
    (seated : TcpSeated tcp before.tcp) {answer} {buffers}
    (run : sockets.SocketSet.add_tcp tcp udp before buffers = ok (answer, after)) :
    TcpLeavingStays tcp before.tcp after.tcp := by
  obtain ⟨_, _, _, _, grown, given, is, entries⟩ := public_tcp_add_entries laws memory tcpEntries seated.sized run
  have fields := grown.fields
  refine ⟨fun i leaves => ?_, fun off => ?_, fun off => ?_, fun i row leaves slot => ?_⟩
  · obtain ⟨_, _, read, here, left⟩ := leaving_entry.mp <| leaving_of_entries tcpEntries (fun es read =>
      (entries es read).imp fun _ ⟨now, length, each⟩ => ⟨now, length, fun i e e' here here' left => by
        rcases each i e e' here here' with rfl | ⟨-, _, _, -, rfl⟩
        · exact left
        · cases left⟩) leaves
    rw [slice_getElem?_eq_val] at here
    rcases grown.entry tcpEntries (given.entries ▸ read) here with ⟨_, read, here⟩ | rfl
    · exact leaving_entry.mpr ⟨_, _, read, (slice_getElem?_eq_val ..).trans here, left⟩
    · rw [sockets.TcpEntry.EMPTY] at left; cases left
  · rw [is] at off; rw [fields] at given; cases given <;> exact off
  · rw [is] at off; rw [fields] at given; cases given <;> exact off
  · obtain ⟨es, e, read, here, left⟩ := leaving_entry.mp leaves
    obtain ⟨old, held⟩ := seated.row es read i e here
    have used : TcpEntryInUse tcp before.tcp i := fun _ again => by
      cases Library.ok_inj (read.symm.trans again)
      exact ⟨e, here, by rw [left]; exact nofun⟩
    exact (row_stands (socketSet_add_tcp_frame laws memory tcpEntries seated.sized used run) held slot).imp
      fun _ ⟨held, stands, owed⟩ => ⟨held, stands, fun _ => owed rfl⟩

end

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

/-- Which socket of a listener comes next does not count for it. -/
theorem _root_.StackGlue.Poll.TcpLeavingStays.set_next {table next : p.TcpTable} {h k}
    (run : sockets.tcp_calls.TcpSockets.set_next p.tcp table h k = ok next) : TcpLeavingStays p.tcp table next := by
  have same := set_next_only run
  exact ⟨fun _ => leaving_of_meta p.storage.tcpEntries (tcp_set_next_kept run).entries, fun off => by rwa [same] at off,
    fun off => by rwa [same] at off, fun _ row _ slot => ⟨row, by rwa [same] at slot, ⟨rfl, rfl⟩, fun _ => id⟩⟩

/-- Each step of a call on a listener keeps it. -/
private theorem listener_step {ss last : p.Sockets} (table : TcpTableStands p m ss.tcp)
    (step : ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) ss last) (kept : TcpLeavingKept p.tcp ss.tcp) :
    TcpLeavingKept p.tcp last.tcp := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have seated := table.numbered.seated
  cases step with
  | next _ run => exact kept.step (.set_next run)
  | add run => exact kept.step (.add_tcp entries laws p.storage.tcpMemory seated run)
  | setOptions names run =>
    exact kept.step (.call seated table.ready.entries names entries (tcp_set_options_kept entries run)
      ((set_options_leaves (.refl _)).of_run run).marks fun slot _ => tcpSockets_set_options_frame laws entries slot run)
  | listen names run =>
    exact kept.step (.call seated table.ready.entries names entries (tcp_listen_kept entries run)
      ((listen_leaves (.refl _)).of_run run).marks fun _ other =>
        tcpSockets_listen_other laws p.storage.tcpMemory entries other run)
  | release _ run => exact kept.release_tcp run
  | remove _ run => exact kept.remove_tcp run

/-- A call that is no poll and not on a listener lets no socket go, or it is `remove_tcp` or `release_tcp`. -/
theorem _root_.StackGlue.Poll.PublicReached.leaving_stays (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after) (quiet : call.isPoll = false)
    (one : call.onListener = false) :
    TcpLeavingStays p.tcp before.sockets.tcp after.sockets.tcp ∨
      ∃ handle answer, sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (answer, after.sockets) ∨
        sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, after.sockets) := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have marks (up : setsTcpClock (shownBy call) = false) := (StackAcceptJoin.tcpTable_kept call up).marks
  have on (up : setsTcpClock (shownBy call) = false) {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
      (same : TcpCallKept p.tcp handle before.sockets.tcp after.sockets.tcp)
      (frame : ∀ slot, (∀ at_, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_) →
        slot ≠ at_) → TcpSlotFrame p.tcp slot before.sockets.tcp after.sockets.tcp) :
      TcpLeavingStays p.tcp before.sockets.tcp after.sockets.tcp :=
    .call table.seated table.ready.entries minted entries same (marks up) frame
  have still {table : p.TcpTable} (same : table = before.sockets.tcp) : TcpLeavingStays p.tcp before.sockets.tcp table :=
    same ▸ .refl _
  have synced {s : p.Iface} (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s before.sockets =
      ok after.sockets) : TcpLeavingStays p.tcp before.sockets.tcp after.sockets.tcp :=
    (sync_sockets_tcp_polled (reads := 0#u64) ran).leaving_stays entries laws (sync_sockets_none_ends laws ran)
  cases call with
  | poll | pollIngressSingle | pollEgress => cases quiet
  | openListener | accept | closeListener | abortListener | setListenerOptions => cases one
  | removeTcp _ _ _ _ ran => exact .inr ⟨_, _, .inl ran⟩
  | releaseTcp _ _ _ _ ran => exact .inr ⟨_, _, .inr ran⟩
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, gives, ⟨-, -, rfl⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact .inl (still rfl)
    · obtain ⟨_, there⟩ := reached.given gives
      exact .inl { (there.tell_ip_addrs_phase 0#u64 tells).leaving_stays entries laws
        (tell_ip_addrs_none_ends laws tells) with }
  | applyRoutes _ _ waits ran => exact .inl (synced (StackEffect.apply_routes_ran waits ran).2)
  | setAnyIp _ _ _ ran => exact .inl (synced (StackEffect.set_any_ip_ran ran).2.2)
  | learnNeighbour4 _ _ _ _ ran =>
    have told := interface_learn_neighbour4_told ran
    exact .inl ((socket_unblocked_tcp_polled (reads := 0#u64) laws.rows told).leaving_stays entries laws
      (unblocked_none_ends laws told))
  | addTcp _ _ _ ran => exact .inl (.add_tcp entries laws p.storage.tcpMemory table.seated ran)
  | listen _ minted _ _ _ ran =>
    rw [StackEffect.tcp_view_listen] at ran
    exact .inl <| on rfl minted (tcp_listen_kept entries ran) fun _ other =>
      tcpSockets_listen_other laws p.storage.tcpMemory entries other ran
  | connect _ minted _ _ answer _ _ ran =>
    rw [StackEffect.tcp_view_connect] at ran
    refine .inl <| .call table.seated table.ready.entries minted entries (tcp_connect_kept entries ran) (marks rfl)
      (fun _ other => tcpSockets_connect_other laws p.storage.tcpMemory entries other ran) fun on => ?_
    cases answer with
    | Ok _ => exact connect_touched ran
    | Err _ => cases on
  | setTcpOptions _ minted _ _ _ ran =>
    rw [StackEffect.tcp_view_set_options] at ran
    exact .inl <| on rfl minted (tcp_set_options_kept entries ran) fun slot _ =>
      tcpSockets_set_options_frame laws entries slot ran
  | closeTcp _ minted _ _ ran =>
    rw [StackEffect.tcp_view_close] at ran
    exact .inl <| on rfl minted (tcp_close_kept entries ran) fun _ other => tcpSockets_close_other laws entries other ran
  | abortTcp _ minted _ _ ran =>
    rw [StackEffect.tcp_view_abort] at ran
    exact .inl <| on rfl minted (tcp_abort_kept entries ran) fun _ other => tcpSockets_abort_other laws entries other ran
  | takeTcpIcmpError _ minted _ _ ran =>
    rw [StackEffect.tcp_view_take_icmp_error] at ran
    exact .inl <| on rfl minted (tcp_take_icmp_error_kept ran) fun _ _ => (TcpIcmpErrorRead.of_run entries ran).frame
  | takeAbandoned _ minted _ _ ran =>
    rw [StackEffect.tcp_view_take_abandoned] at ran
    exact .inl <| on rfl minted (tcp_take_abandoned_kept ran) fun _ _ => (TcpAbandonedRead.of_run entries ran).frame
  | tcpSendSlice _ minted _ _ _ ran =>
    rw [StackEffect.tcp_view_send_slice] at ran
    exact .inl <| on rfl minted (tcp_send_slice_kept entries ran) fun _ other =>
      tcpSockets_send_slice_other laws entries other ran
  | tcpSendRoom _ minted answer _ written ran _ =>
    rw [StackEffect.tcp_view_send_room] at ran
    have gave := TcpSendRoomCall.of_run entries (written := written) ran
    rw [show tcpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at gave
    exact .inl <| on rfl minted (tcp_send_room_answer_kept ran _) fun _ other => gave.other laws other
  | tcpSendWritten _ minted _ _ _ ran =>
    rw [StackEffect.tcp_view_send_written] at ran
    exact .inl <| on rfl minted (tcp_send_written_kept entries ran) fun _ other =>
      (TcpSendWrittenCall.of_run entries ran).other laws other
  | tcpRecvSlice _ minted _ _ _ _ ran =>
    rw [StackEffect.tcp_view_recv_slice] at ran
    exact .inl <| on rfl minted (tcp_recv_slice_kept entries ran) fun slot _ =>
      tcpSockets_recv_slice_frame laws entries slot ran
  | tcpConsume _ minted _ _ _ ran =>
    rw [StackEffect.tcp_view_consume] at ran
    exact .inl <| on rfl minted (tcp_consume_kept entries ran) fun slot _ => tcpSockets_consume_frame laws entries slot ran
  | tcpPeekSlice _ minted _ _ _ _ ran =>
    rw [StackEffect.tcp_view_peek_slice] at ran
    exact .inl <| on rfl minted (tcp_peek_slice_kept entries ran) fun slot _ => tcpSockets_peek_slice_frame entries slot ran
  | addUdp _ _ _ ran => exact .inl (still (StackEffect.add_udp_tcp ran))
  | bindUdp _ _ _ _ _ ran => exact .inl (still (public_bind_tcp ran))
  | removeUdp _ _ _ _ ran => exact .inl (still (remove_udp_tcp ran))
  | permitBootstrap _ _ _ _ ran => exact .inl (still (permit_ipv4_bootstrap_tcp ran))
  | endBootstrap _ _ _ _ ran => exact .inl (still (end_ipv4_bootstrap_tcp ran))
  | _ => exact .inl (still rfl)

/-- Every public call keeps it. -/
theorem _root_.StackGlue.Poll.PublicReached.leaving_kept (reached : PublicReached p before m)
    (later : PublicReached p after next) (table : PublicTcpTableKept p before.sockets.tcp)
    (kept : TcpLeavingKept p.tcp before.sockets.tcp) (call : PublicCall p before after) :
    TcpLeavingKept p.tcp after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  cases polls : call.isPoll with
  | true =>
    obtain ⟨_, _, polled⟩ := reached.tcp_polled call (by cases call <;> first | rfl | cases polls)
    exact polled.leaving_kept entries laws p.storage.tcpMemory (reached.tcpTableKept table call).seated
      (fun off _ _ slot => TcpTop.reports_none later.tcp.1 off slot) { kept with }
  | false =>
    cases on : call.onListener with
    | true =>
      exact (TcpTableStands.listener ⟨reached.tcpLive, table.toTcpRowsNumbered, table.ready⟩ listener_step
        (call.listener_steps on (tcpNamedTagged_names entries laws p.storage.tcpMemory) table.tagged fun _ => id).1 kept).2
    | false =>
      rcases reached.leaving_stays table call polls on with stays | ⟨_, _, ran | ran⟩
      · exact kept.step stays
      · exact kept.remove_tcp ran
      · exact kept.release_tcp ran

/-- A new socket set has no row that a socket left. -/
theorem _root_.StackGlue.Poll.PublicNetStart.none_leaving (start : PublicNetStart p before) (i : Usize) :
    sockets.tcp.TcpSockets.leaving p.tcp before.sockets.tcp i ≠ ok true := by
  intro leaves
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tcpMatch, _, _, _, _, _, _, _, _, _, eq⟩ :=
    StackEffect.socketSet_new_ok_iff.mp start.socketsNew
  obtain ⟨_, _, read, _, _, empty⟩ := StackEffect.tcpSockets_entries_match_true p.storage.tcpEntries tcpMatch
  obtain ⟨_, e, read', here, left⟩ := leaving_entry.mp leaves
  rw [eq] at read'
  cases Library.ok_inj (read.symm.trans read')
  rw [empty i.val e here, sockets.TcpEntry.EMPTY] at left
  cases left

theorem _root_.StackGlue.Poll.PublicNetStart.leaving_kept (start : PublicNetStart p before) :
    TcpLeavingKept p.tcp before.sockets.tcp := .of_none start.none_leaving

#print axioms PublicReached.leaving_kept
#print axioms PublicNetStart.leaving_kept

end StackAccept
