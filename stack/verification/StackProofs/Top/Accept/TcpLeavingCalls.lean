import StackProofs.Effect.AddTcp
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
open Machines.Storage
open StackGlue.Poll StackEffect.Kept
open TcpLayerTopInv (SlotSome TcpStorageLaws)

set_option autoImplicit false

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

/-- A call on the socket of `handle`. -/
theorem _root_.StackGlue.Poll.TcpLeavingKept.call (kept : TcpLeavingKept tcp one) (seated : TcpSeated tcp one)
    (counted : TcpEntriesCounted tcp one) (minted : handle.tag ≠ 0#u64)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (same : TcpCallKept tcp handle one two) (marks : MarksKept one two)
    (frame : ∀ slot, (∀ at_, sockets.tcp.TcpSockets.row_of tcp one handle = ok (.Ok at_) → slot ≠ at_) →
      TcpSlotFrame tcp slot one two) : TcpLeavingKept tcp two :=
  kept.step (fun _ => leaving_of_meta tcpEntries same.kept.entries) marks.2.2 marks.2.1
    fun _ i row leaves slot over => by
    obtain ⟨es, e, read, here, -⟩ := leaving_entry.mp leaves
    obtain ⟨old, held⟩ := seated es read i e here
    obtain ⟨_, now, reads⟩ := (frame i (leaving_apart counted minted leaves)).row old held.choose_spec.2.2
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans slot.choose_spec.2.2))
    exact ⟨old, held, reads.state.symm.trans over.1, reads.reset.symm.trans over.2⟩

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

/-- A `listen` that is taken marks the table touched. -/
theorem listen_touches {endpoint}
    (run : sockets.tcp_calls.TcpSockets.listen tcp one handle endpoint = ok (.Ok (), two)) :
    two.touched = true := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, last⟩ | ⟨_, _, _, _, _, last⟩⟩ := StackEffect.tcpSockets_listen_taken run
  all_goals
    obtain ⟨_, _, _, _, _, gave⟩ := StackEffect.tcpSockets_finish_open_ran last
    exact Bool.eq_true_of_not_eq_false fun off => nomatch ((give_changed_leaves (.refl _)).of_run gave).marks.2.1 off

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

/-- The row `accept` added is there to be removed. -/
private theorem _root_.StackGlue.Poll.TcpLeavingKept.remove_added
    {added last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer} (add : sockets.SocketSet.add_tcp tcp udp before = ok (.Ok handle, added))
    (same : TcpEntriesMetaEq tcp added.tcp last.tcp)
    (remove : sockets.SocketSet.remove_tcp tcp udp last handle = ok (answer, after)) :
    TcpLeavingKept tcp after.tcp := by
  obtain ⟨_, _, _, _, taken⟩ := StackEffect.add_tcp_taken tcpEntries add
  have found := tcpSockets_row_of_ok_iff.mpr ⟨_, _, taken.left, rfl, taken.now, rfl⟩
  rcases StackEffect.socketSet_remove_tcp_iff.mp remove with ⟨gone, _, _⟩ | ⟨_, _, _, removed, _, rfl⟩
  · cases Library.ok_inj (gone.symm.trans (tcpSockets_row_of_of_entriesMetaEq same found))
  · exact .of_marks (remove_marks removed)

/-- A fresh row for a listener. -/
theorem _root_.StackGlue.Poll.TcpLeavingKept.listen_fresh (kept : TcpLeavingKept tcp before.tcp)
    {endpoint options result} (arm : ListenFreshRun tcp udp before endpoint options result after) :
    TcpLeavingKept tcp after.tcp := by
  cases arm with
  | full add => exact kept.add_tcp tcpEntries add
  | @listening _ _ ts _ add set listen =>
    have added := kept.add_tcp tcpEntries add
    have marks := ((set_options_leaves (.refl _)).of_run set).marks.trans ((listen_leaves (.refl _)).of_run listen).marks
    have same := (tcp_set_options_kept tcpEntries set).kept.trans (tcp_listen_kept tcpEntries listen).kept
    exact added.step (fun _ => leaving_of_meta tcpEntries same.entries) marks.2.2 marks.2.1
      fun off => nomatch (listen_touches listen).symm.trans off
  | listenRefused add set listen _ remove =>
    have same := (tcp_set_options_kept tcpEntries set).kept.trans (tcp_listen_kept tcpEntries listen).kept
    exact .remove_added tcpEntries add same.entries remove
  | optionsRefused add set _ remove =>
    exact .remove_added tcpEntries add (tcp_set_options_kept tcpEntries set).kept.entries remove

theorem _root_.StackGlue.Poll.TcpLeavingKept.accept (kept : TcpLeavingKept tcp before.tcp)
    (ready : TcpTableReady tcp before.tcp) (seated : TcpSeated tcp before.tcp) (laws : TcpStorageLaws Mem)
    {listener : sockets.listener.Listening} (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) {answer left}
    (run : sockets.listener.SocketSet.accept tcp udp before listener = ok (answer, after, left)) :
    TcpLeavingKept tcp after.tcp := by
  cases accept_run run with
  | unarmed _ arm | unarmedRefused _ arm | handover _ _ _ _ arm => exact kept.listen_fresh tcpEntries arm
  | stale | pending => exact kept
  | relisten row _ _ _ listen | relistenRefused row _ _ _ listen _ =>
    exact kept.call seated ready.entries (minted _ row) tcpEntries (tcp_listen_kept tcpEntries listen)
      ((listen_leaves (.refl _)).of_run listen).marks fun _ other => tcpSockets_listen_other laws tcpEntries other listen

end

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

/-- Every public call keeps it. -/
theorem _root_.StackGlue.Poll.PublicReached.leaving_kept (reached : PublicReached p before m)
    (later : PublicReached p after next) (table : PublicTcpTableKept p before.sockets.tcp)
    (kept : TcpLeavingKept p.tcp before.sockets.tcp) (call : PublicCall p before after) :
    TcpLeavingKept p.tcp after.sockets.tcp := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have moved {reads : U64} (moved : TcpTablePolled p.tcp p.udp reads before.sockets.tcp after.sockets) :
      TcpLeavingKept p.tcp after.sockets.tcp :=
    moved.leaving_kept entries laws (reached.tcpTableKept table call).seated
      (fun off _ _ slot => TcpTop.reports_none later.tcp.1 off slot) kept
  cases isPoll : polls (shownBy call) with
  | true => exact moved (reached.tcp_polled call isPoll).choose_spec
  | false =>
    have marks := (StackAcceptJoin.tcpTable_kept call isPoll).marks
    have on {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
        (same : TcpCallKept p.tcp handle before.sockets.tcp after.sockets.tcp)
        (frame : ∀ slot, (∀ at_, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok at_) →
          slot ≠ at_) → TcpSlotFrame p.tcp slot before.sockets.tcp after.sockets.tcp) :=
      kept.call table.seated table.ready.entries minted entries same marks frame
    cases call with
    | poll | pollIngressSingle | pollEgress | pollMaintenance => cases isPoll
    | syncSockets _ ran => exact moved (sync_sockets_polled ran)
    | learnNeighbour4 _ _ _ _ ran => exact moved (unblocked_polled (stack_learn_neighbour4_told ran).2)
    | addTcp _ _ ran => exact kept.add_tcp entries ran
    | removeTcp _ _ _ _ ran => exact kept.remove_tcp ran
    | releaseTcp _ _ _ _ ran => exact kept.release_tcp ran
    | accept _ minted _ _ _ ran => exact kept.accept entries table.ready table.seated laws minted ran
    | listen _ minted _ _ _ ran =>
      exact on minted (tcp_listen_kept entries ran) fun _ other => tcpSockets_listen_other laws entries other ran
    | connect _ minted _ _ _ _ _ ran =>
      exact on minted (tcp_connect_kept entries ran) fun _ other => tcpSockets_connect_other laws entries other ran
    | setTcpOptions _ minted _ _ _ ran =>
      exact on minted (tcp_set_options_kept entries ran) fun slot _ =>
        tcpSockets_set_options_frame laws entries slot ran
    | closeTcp _ minted _ _ ran =>
      exact on minted (tcp_close_kept entries ran) fun _ other => tcpSockets_close_other laws entries other ran
    | abortTcp _ minted _ _ ran =>
      exact on minted (tcp_abort_kept entries ran) fun _ other => tcpSockets_abort_other laws entries other ran
    | takeTcpIcmpError _ minted _ _ ran =>
      exact on minted (tcp_take_icmp_error_kept ran) fun _ _ => (TcpIcmpErrorRead.of_run entries ran).frame
    | takeAbandoned _ minted _ _ ran =>
      exact on minted (tcp_take_abandoned_kept ran) fun _ _ => (TcpAbandonedRead.of_run entries ran).frame
    | tcpSendSlice _ minted _ _ _ ran =>
      exact on minted (tcp_send_slice_kept entries ran) fun _ other =>
        tcpSockets_send_slice_other laws entries other ran
    | tcpSendRoom _ minted answer _ written ran _ =>
      have gave := TcpSendRoomCall.of_run entries (written := written) ran
      rw [show tcpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at gave
      exact on minted (tcp_send_room_answer_kept ran _) fun _ other => gave.other laws other
    | tcpSendWritten _ minted _ _ _ ran =>
      exact on minted (tcp_send_written_kept entries ran) fun _ other =>
        (TcpSendWrittenCall.of_run entries ran).other laws other
    | tcpRecvSlice _ minted _ _ _ _ ran =>
      exact on minted (tcp_recv_slice_kept ran) fun slot _ => tcpSockets_recv_slice_frame laws slot ran
    | tcpConsume _ minted _ _ _ ran =>
      exact on minted (tcp_consume_kept ran) fun slot _ => tcpSockets_consume_frame laws slot ran
    | addUdp _ _ ran => rw [StackEffect.add_udp_tcp ran]; exact kept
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
