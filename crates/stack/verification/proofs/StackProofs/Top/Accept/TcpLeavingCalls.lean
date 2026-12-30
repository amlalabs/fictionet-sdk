import StackProofs.Effect.AddTcp
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpAdd
import StackProofs.Effect.Sockets.TcpEntriesMatch
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Accept.TcpClockKept
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpCalls
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsPolls
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpLeavingKept
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls

/-! # Every public call keeps what stands of the rows that sockets left

`PublicReached.leaving_kept`: a call that is not a poll takes no mark back. It leaves the rows of other sockets as they
were, and no handle names a row that its socket left (`leaving_apart`). `remove_tcp` and `release_tcp` make a row leave,
and set both marks. A new socket set has no such row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open StackGlue.Poll StackEffect.Kept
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

/-- A call on the socket of `handle`. An active OPEN that is taken (`dialed`) may take the reset of a row that leaves, and
marks the table. -/
theorem _root_.StackGlue.Poll.TcpLeavingKept.call (kept : TcpLeavingKept tcp one) (seated : TcpSeated tcp one)
    (counted : TcpEntriesCounted tcp one) (minted : handle.tag ≠ 0#u64)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (same : TcpCallKept tcp handle one two) (marks : MarksKept one two) {dialed : Bool}
    (frame : ∀ slot, (∀ at_, sockets.tcp.TcpSockets.row_of tcp one handle = ok (.Ok at_) → slot ≠ at_) →
      TcpSlotFrame tcp slot one two dialed)
    (marked : dialed = true → two.touched = true := by nofun) : TcpLeavingKept tcp two :=
  kept.step (fun _ => leaving_of_meta tcpEntries same.kept.entries) marks.2.2 marks.2.1
    fun off i row leaves slot over => by
    have quiet : dialed = false := Bool.eq_false_of_not_eq_true fun on => nomatch off.symm.trans (marked on)
    obtain ⟨es, e, read, here, -⟩ := leaving_entry.mp leaves
    obtain ⟨old, held⟩ := seated es read i e here
    obtain ⟨_, now, reads⟩ := (frame i (leaving_apart counted minted leaves)).row old held.choose_spec.2.2
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans slot.choose_spec.2.2))
    exact ⟨old, held, reads.state.symm.trans over.1, (reads.reset quiet).symm.trans over.2⟩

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
  rcases StackEffect.tcpSockets_release_iff.mp run with ⟨_, removed⟩ | ⟨_, _, _, _, _, ⟨_, left⟩ | ⟨_, removed⟩⟩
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

/-- `add_tcp` makes no entry leave. -/
theorem names_leaving {t last : TE} (names : StackEffect.NamesGiven tcp t last) :
    TcpEntriesRel tcp (fun e e' => e'.state = .Leaving → e.state = .Leaving) { one with entries := t }
      { one with entries := last } := by
  have trans := @TcpEntriesRel.trans _ _ _ _ _ _ tcp (fun e e' => e'.state = .Leaving → e.state = .Leaving)
    fun _ _ _ first second => first ∘ second
  induction names with
  | over => exact fun es read => ⟨es, read, rfl, fun _ _ _ here here' => Option.some.inj (here.symm.trans here') ▸ id⟩
  | passed lent _ ih =>
    exact trans (tcp_entry_written tcpEntries (fun _ => id) lent rfl
      fun _ here _ here' => Option.some.inj (here.symm.trans here') ▸ id) ih
  | named lent _ _ names _ _ ih =>
    exact trans (tcp_entry_written tcpEntries (fun _ => id) lent rfl
      fun _ _ _ here' left => by cases here'; cases names.symm.trans left) ih

theorem _root_.StackGlue.Poll.TcpLeavingKept.add_tcp (kept : TcpLeavingKept tcp before.tcp) {answer}
    (run : sockets.SocketSet.add_tcp tcp udp before = ok (answer, after)) : TcpLeavingKept tcp after.tcp := by
  obtain ⟨_, _, rfl, names⟩ := StackEffect.socketSet_add_tcp_names run
  exact kept.step (fun _ => leaving_of_entries tcpEntries (names_leaving tcpEntries (one := before.tcp) names)) id id
    fun _ _ row _ slot over => ⟨row, slot, over⟩

end

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

/-- A fresh row for a listener. -/
theorem _root_.StackGlue.Poll.TcpTableLive.leaving_listen_fresh {ss last : p.Sockets} (live : TcpTableLive p m ss.tcp)
    (ready : TcpTableReady p.tcp ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp) (kept : TcpLeavingKept p.tcp ss.tcp)
    {endpoint options result} (arm : ListenFreshRun p.tcp p.udp ss endpoint options result last) :
    TcpLeavingKept p.tcp last.tcp := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  cases arm with
  | noName => exact kept
  | full _ add => exact kept.add_tcp entries add
  | listening _ add set listen =>
    have tag := StackEffect.add_tcp_tagged entries add
    have added := ready.add_tcp entries add
    have seats := live.numbered_add_tcp numbered add
    have same := tcp_set_options_kept entries set
    exact ((kept.add_tcp entries add).call seats.seated added.entries tag entries same
        ((set_options_leaves (.refl _)).of_run set).marks fun slot _ =>
          tcpSockets_set_options_frame laws entries slot set).call
      ((live.ran (public_tcp_add_calls add).ran).numbered_set_options seats set).seated (added.call tag same).entries
      tag entries (tcp_listen_kept entries listen) ((listen_leaves (.refl _)).of_run listen).marks
      fun _ other => tcpSockets_listen_other laws entries other listen

/-- Every public call keeps it. -/
theorem _root_.StackGlue.Poll.PublicReached.leaving_kept (reached : PublicReached p before m)
    (later : PublicReached p after next) (table : PublicTcpTableKept p before.sockets.tcp)
    (kept : TcpLeavingKept p.tcp before.sockets.tcp) (call : PublicCall p before after) :
    TcpLeavingKept p.tcp after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have moved {reads : U64} {start : p.TcpTable} (moved : TcpTablePolled p.tcp p.udp reads start after.sockets)
      (kept : TcpLeavingKept p.tcp start) : TcpLeavingKept p.tcp after.sockets.tcp :=
    moved.leaving_kept entries laws (reached.tcpTableKept table call).seated
      (fun off _ _ slot => TcpTop.reports_none later.tcp.1 off slot) kept
  cases up : setsTcpClock (shownBy call) with
  | true =>
    obtain ⟨_, _, polled⟩ := reached.tcp_polled call up
    exact moved polled { kept with }
  | false =>
    have marks := (StackAcceptJoin.tcpTable_kept call up).marks
    have on {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
        (same : TcpCallKept p.tcp handle before.sockets.tcp after.sockets.tcp)
        (frame : ∀ slot, (∀ at_, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_) →
          slot ≠ at_) → TcpSlotFrame p.tcp slot before.sockets.tcp after.sockets.tcp) :=
      kept.call table.seated table.ready.entries minted entries same marks frame
    cases call with
    | poll | pollIngressSingle | pollEgress => cases up
    | applyRoutes _ _ waits ran => exact moved (sync_sockets_polled 0#u64 (StackEffect.apply_routes_ran waits ran).2) kept
    | setAnyIp _ _ _ ran => exact moved (sync_sockets_polled 0#u64 (StackEffect.set_any_ip_ran ran).2.2) kept
    | setIpAddrs _ answer _ _ ran =>
      obtain rfl : answer = false := up
      obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨no, -⟩⟩ := StackEffect.set_ip_addrs_ran ran
      · exact kept
      · cases no
    | learnNeighbour4 _ _ _ _ ran => exact moved (unblocked_polled 0#u64 (interface_learn_neighbour4_told ran)) kept
    | addTcp _ _ ran => exact kept.add_tcp entries ran
    | removeTcp _ _ _ _ ran => exact kept.remove_tcp ran
    | releaseTcp _ _ _ _ ran => exact kept.release_tcp ran
    | accept _ minted _ _ _ ran =>
      cases accept_run ran with
      | unarmed _ arm | handover _ _ _ _ _ arm =>
        exact reached.tcpLive.leaving_listen_fresh table.ready table.toTcpRowsNumbered kept arm
      | port | hopLimit | stale | pending => exact kept
      | relisten row _ _ _ listen | relistenRefused row _ _ _ listen _ =>
        exact on (minted _ row) (tcp_listen_kept entries listen) fun _ other =>
          tcpSockets_listen_other laws entries other listen
    | listen _ minted _ _ _ ran =>
      rw [StackEffect.tcp_view_listen] at ran
      exact on minted (tcp_listen_kept entries ran) fun _ other => tcpSockets_listen_other laws entries other ran
    | connect _ minted _ _ answer _ _ ran =>
      rw [StackEffect.tcp_view_connect] at ran
      refine kept.call table.seated table.ready.entries minted entries (tcp_connect_kept entries ran) marks
        (fun _ other => tcpSockets_connect_other laws entries other ran) fun on => ?_
      cases answer with
      | Ok _ => exact connect_touched ran
      | Err _ => cases on
    | setTcpOptions _ minted _ _ _ ran =>
      rw [StackEffect.tcp_view_set_options] at ran
      exact on minted (tcp_set_options_kept entries ran) fun slot _ =>
        tcpSockets_set_options_frame laws entries slot ran
    | closeTcp _ minted _ _ ran =>
      rw [StackEffect.tcp_view_close] at ran
      exact on minted (tcp_close_kept entries ran) fun _ other => tcpSockets_close_other laws entries other ran
    | abortTcp _ minted _ _ ran =>
      rw [StackEffect.tcp_view_abort] at ran
      exact on minted (tcp_abort_kept entries ran) fun _ other => tcpSockets_abort_other laws entries other ran
    | takeTcpIcmpError _ minted _ _ ran =>
      rw [StackEffect.tcp_view_take_icmp_error] at ran
      exact on minted (tcp_take_icmp_error_kept ran) fun _ _ => (TcpIcmpErrorRead.of_run entries ran).frame
    | takeAbandoned _ minted _ _ ran =>
      rw [StackEffect.tcp_view_take_abandoned] at ran
      exact on minted (tcp_take_abandoned_kept ran) fun _ _ => (TcpAbandonedRead.of_run entries ran).frame
    | tcpSendSlice _ minted _ _ _ ran =>
      rw [StackEffect.tcp_view_send_slice] at ran
      exact on minted (tcp_send_slice_kept entries ran) fun _ other =>
        tcpSockets_send_slice_other laws entries other ran
    | tcpSendRoom _ minted answer _ written ran _ =>
      rw [StackEffect.tcp_view_send_room] at ran
      have gave := TcpSendRoomCall.of_run entries (written := written) ran
      rw [show tcpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at gave
      exact on minted (tcp_send_room_answer_kept ran _) fun _ other => gave.other laws other
    | tcpSendWritten _ minted _ _ _ ran =>
      rw [StackEffect.tcp_view_send_written] at ran
      exact on minted (tcp_send_written_kept entries ran) fun _ other =>
        (TcpSendWrittenCall.of_run entries ran).other laws other
    | tcpRecvSlice _ minted _ _ _ _ ran =>
      rw [StackEffect.tcp_view_recv_slice] at ran
      exact on minted (tcp_recv_slice_kept entries ran) fun slot _ => tcpSockets_recv_slice_frame laws entries slot ran
    | tcpConsume _ minted _ _ _ ran =>
      rw [StackEffect.tcp_view_consume] at ran
      exact on minted (tcp_consume_kept entries ran) fun slot _ => tcpSockets_consume_frame laws entries slot ran
    | tcpPeekSlice _ minted _ _ _ _ ran =>
      rw [StackEffect.tcp_view_peek_slice] at ran
      exact on minted (tcp_peek_slice_kept entries ran) fun slot _ => tcpSockets_peek_slice_frame entries slot ran
    | addUdp _ _ ran => rw [StackEffect.add_udp_tcp ran]; exact kept
    | bindUdp _ _ _ _ _ ran => obtain ⟨_, _, _, _, _, rfl⟩ := public_bind_of_run ran; exact kept
    | removeUdp _ _ _ _ ran => rw [remove_udp_tcp ran]; exact kept
    | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]; exact kept
    | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]; exact kept
    | _ => exact kept

/-- A new socket set has no row that a socket left. -/
theorem _root_.StackGlue.Poll.PublicNetStart.leaving_kept (start : PublicNetStart p before) :
    TcpLeavingKept p.tcp before.sockets.tcp :=
  .of_none fun i leaves => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, tcpMatch, _, _, _, _, _, _, _, _, eq⟩ :=
      StackEffect.socketSet_new_ok_iff.mp start.socketsNew
    obtain ⟨_, _, read, _, _, empty⟩ := StackEffect.tcpSockets_entries_match_true p.storage.tcpEntries tcpMatch
    obtain ⟨_, e, read', here, left⟩ := leaving_entry.mp leaves
    rw [eq] at read'
    cases Library.ok_inj (read.symm.trans read')
    rw [empty i.val e here, sockets.TcpEntry.EMPTY] at left
    cases left

#print axioms PublicReached.leaving_kept
#print axioms PublicNetStart.leaving_kept

end StackAccept
