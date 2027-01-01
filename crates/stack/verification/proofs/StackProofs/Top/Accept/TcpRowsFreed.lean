import StackProofs.Effect.AddTcp
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.PolledTcp
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollReturnsTcpTableListener
import StackProofs.Top.Glue.PollTcpGrewRan
import StackProofs.Top.Glue.PollTcpMemoryCame
import StackProofs.Top.Glue.PollTcpRowsBare
import StackProofs.Top.Glue.PollTcpRowsNumberedCalls

/-! # Which entries a public call makes free, and which it takes

Where a row takes its memory at an open, a call that makes an entry free leaves its row without memory
(`PublicReached.tcp_held_or_bare`), and the entry of a new socket is in use after its call (`PublicCall.new_tcp_used`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect (TcpTableSized)
open StackGlue.Poll
open TcpLayerTopInv (SlotSome)
open TcpProtoSpec.HostCalls (RowPlaces rowPlaces tcpNameId)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {one two : p.TcpTable} {ss last : p.Sockets}
  {i slot : Usize}

local notation "InUse" => TcpEntryInUse p.tcp
local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

section
variable (gives : p.tcp.AT_OPEN = ok true)
include gives

private theorem remove_freed (live : TcpTableLive p m one) (used : InUse one i)
    (run : sockets.tcp.TcpSockets.remove p.tcp one slot = ok two) : TcpHeldOrBare p.tcp two i := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  obtain ⟨aborted, host, _, abort, left, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  obtain ⟨_, _, rel⟩ := live.ran (two := { one with host, called := aborted.getD false || one.called })
    (opens := fun _ => False) (.of_abort_at laws.rows abort)
  obtain ⟨_, counted⟩ := related_counted rel
  obtain ⟨_, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp left
  exact (free_if_settled_settles (start := 0) laws entries freed).held_or_bare entries laws p.storage.tcpMemory gives
    ⟨_, counted⟩ (TcpEntryInUse.written entries (one := one) used lent rfl fun _ _ => nofun)

private theorem release_freed (live : TcpTableLive p m one) (used : InUse one i)
    (run : sockets.tcp.TcpSockets.release p.tcp one slot = ok two) : TcpHeldOrBare p.tcp two i := by
  rcases StackEffect.tcpSockets_release_iff.mp run with
    ⟨_, removed⟩ | ⟨who, answer, host, -, call, ⟨-, _, _, left, -, rfl⟩ | ⟨-, removed⟩⟩
  · exact remove_freed gives live used removed
  · obtain ⟨_, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp left
    exact .inl (TcpEntryInUse.written p.storage.tcpEntries (one := one) used lent rfl fun _ _ => nofun)
  · have ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) one
        [(.inl (.Release who, tcpNoOctets), .inl (answer, []))] { one with host } :=
      .of_host_call (call := .Release who) ⟨nofun, nofun⟩ nofun (fun _ _ => trivial) call
    exact remove_freed gives (live.ran ran.ran) (one := { one with host }) used removed

private theorem remove_tcp_freed (live : TcpTableLive p m ss.tcp) (used : InUse ss.tcp i) {h answer}
    (run : sockets.SocketSet.remove_tcp p.tcp p.udp ss h = ok (answer, last)) : TcpHeldOrBare p.tcp last.tcp i := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, is⟩ | ⟨_, _, _, removed, _, is⟩ <;> rw [is]
  · exact .inl used
  · exact remove_freed gives live used removed

private theorem release_tcp_freed (live : TcpTableLive p m ss.tcp) (used : InUse ss.tcp i) {h answer}
    (run : sockets.SocketSet.release_tcp p.tcp p.udp ss h = ok (answer, last)) : TcpHeldOrBare p.tcp last.tcp i := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, is⟩ | ⟨_, _, _, released, _, is⟩ <;> rw [is]
  · exact .inl used
  · exact release_freed gives live used released

end

private theorem add_used (sized : TcpTableSized p.tcp ss.tcp) {buffers answer}
    (run : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (answer, last)) (used : InUse ss.tcp i) : InUse last.tcp i := by
  have entriesLaw := p.storage.tcpEntries
  obtain ⟨_, _, _, _, grown, given, -, entries⟩ :=
    public_tcp_add_entries p.storage.tcpLayer p.storage.tcpMemory entriesLaw sized run
  refine TcpEntryInUse.kept entriesLaw (fun _ read => ?_) fun es read =>
    (entries es read).imp fun _ ⟨now, length, each⟩ => ⟨now, length, fun i e e' here here' inUse => by
      rcases each i e e' here here' with rfl | ⟨free, -⟩
      · exact inUse
      · exact (inUse free).elim⟩
  obtain ⟨_, _, was, _⟩ := entriesLaw ss.tcp.entries
  obtain ⟨e, here, inUse⟩ := used _ was
  obtain ⟨_, now, is⟩ := grown.storage.entries _ was
  cases Library.ok_inj ((given.entries ▸ read).symm.trans now)
  refine ⟨e, ?_, inUse⟩
  rw [slice_getElem?_eq_val] at here ⊢
  rw [is, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]

private theorem add_new_used {h : sockets.TcpHandle} {buffers}
    (run : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Ok h, last)) :
    InUse last.tcp (UScalar.cast .Usize h.row) := by
  obtain ⟨-, _, _, read, now⟩ := StackEffect.add_tcp_named p.storage.tcpEntries run
  intro _ again
  cases Library.ok_inj (read.symm.trans again)
  exact ⟨_, now, nofun⟩

/-- A row without memory on the log has none after calls that bring it none. -/
private theorem bare_stays {log events opens calls} (rel : TcpTop.TcpRel Mem p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu (tcpAtMtu one.host m.base.mtu) log events)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two) (row : ∃ row, SlotSome Mem two.host i row)
    (none_ : ∀ memory, MemoryCame calls i memory → ¬ memory.HasMemory)
    (bare : ¬ ((m.base.tcpCfg.after log).places (tcpNameId ⟨i, 0#u64⟩)).HasMemory) :
    ¬ (rowPlaces Mem two.host.rows i.val).HasMemory := by
  obtain ⟨_, _, _, _, held⟩ := row
  obtain ⟨steps, there, -, onRecord, -⟩ := ran.1.stepped rel
  rw [show rowPlaces _ two.host.rows i.val = _ from TcpTop.row_places_unnumbered there held]
  rcases TcpLayerTopJoin.placesAfter_name_cases m.base.tcpCfg.places log steps ⟨i, 0#u64⟩ with
    same | ⟨_, member, fitted⟩
  · exact fun has => bare ((congrArg RowPlaces.HasMemory same).mp has)
  · obtain ⟨_, is, came⟩ := onRecord.fitted _ member _ _ fitted
    cases UScalar.eq_of_val_eq is
    exact none_ _ came

/-- A step of a call on a listener keeps the entry in use, or its row has no memory. -/
private theorem listener_step (gives : p.tcp.AT_OPEN = ok true) (table : TcpTableStands p m ss.tcp)
    (step : ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) ss last)
    (was : (∃ row, SlotSome Mem ss.tcp.host i row) ∧ TcpHeldOrBare p.tcp ss.tcp i) :
    (∃ row, SlotSome Mem last.tcp.host i row) ∧ TcpHeldOrBare p.tcp last.tcp i := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have live := table.live
  have sized := table.numbered.seated.sized
  obtain ⟨⟨row, slot⟩, was⟩ := was
  obtain ⟨log, events, rel⟩ := id live
  obtain ⟨_, _, _, held⟩ := id slot
  have places : rowPlaces Mem ss.tcp.host.rows i.val = _ := TcpTop.row_places_unnumbered rel held
  have called {opens calls} {next : p.TcpTable} (ran : TcpTableRanCalls p.tcp laws m.base.mtu opens ss.tcp calls next)
      (none_ : ∀ memory, MemoryCame calls i memory → ¬ memory.HasMemory) (stays : InUse ss.tcp i → TcpHeldOrBare p.tcp next i) :
      (∃ row, SlotSome Mem next.host i row) ∧ TcpHeldOrBare p.tcp next i :=
    have seat := (live.seats ran.ran).row i row slot
    ⟨seat, was.elim stays fun bare => .inr (bare_stays rel ran seat none_ (places ▸ bare))⟩
  cases step with
  | next _ run =>
    rw [set_next_only run]
    exact ⟨⟨row, slot⟩, was.imp_left (·.of_meta entries (tcp_set_next_kept run).entries)⟩
  | @add _ _ answer run =>
    obtain ⟨_, _, _, calls, grown, named, -, -, ran⟩ :=
      public_tcp_add_calls (laws := laws) (mtu := m.base.mtu) p.storage.tcpMemory entries run
    obtain ⟨_, counted⟩ := related_counted rel
    obtain ⟨_, -, longer, -⟩ := grown.storage.rows
    have seat := ((live.grown grown).seats ran.ran).row i row
      (grown.host ▸ (TcpLayerTopJoin.grown_slots laws ⟨_, counted⟩ longer).1 i row slot)
    have new {memory} (came : MemoryCame calls i memory) : InUse last.tcp i := by
      have fresh {fresh} (is : ∀ h, answer = .Ok h ↔ fresh = some h) :=
        (add_tcp_fresh_memory entries laws p.storage.tcpMemory sized run named is).forFresh i memory came
      cases answer with
      | Err _ => obtain ⟨-, _, _, _, no, -⟩ := fresh (fresh := none) (by simp); cases no
      | Ok h =>
        obtain ⟨-, _, _, _, is, rfl, -⟩ := fresh (fresh := some h) (by simp)
        cases is
        exact add_new_used run
    refine ⟨seat, was.elim (fun used => .inl (add_used sized run used)) fun bare => ?_⟩
    by_cases came : ∃ memory, MemoryCame calls i memory
    · exact .inl (came.elim fun _ => new)
    · exact .inr (bare_stays (grown.related rel) ran seat (fun memory here => (came ⟨memory, here⟩).elim) (places ▸ bare))
  | setOptions _ run =>
    obtain ⟨_, named, ran⟩ := public_tcp_set_options_calls (opens := fun _ => False) run
    exact called ran (fun memory came => (tcp_set_options_bring_none entries run named _ came i memory rfl).elim)
      fun used => .inl (used.of_meta entries (tcp_set_options_kept entries run).kept.entries)
  | listen _ run =>
    obtain ⟨_, named, ran⟩ := public_tcp_listen_calls (opens := fun _ => True) laws.rows (fun _ _ => trivial) run
    exact called ran (fun memory came => (tcp_listen_bring_none entries run named _ came i memory rfl).elim)
      fun used => .inl (used.of_meta entries (tcp_listen_kept entries run).kept.entries)
  | release _ run =>
    obtain ⟨_, named, ran⟩ := public_tcp_release_calls laws.rows p.storage.tcpMemory run
    exact called ran (fun _ came => ((tcpReleaseTcpCalls_plain entries).came named came).2) (release_tcp_freed gives live · run)
  | remove _ run =>
    obtain ⟨_, named, ran⟩ := public_tcp_remove_calls laws.rows p.storage.tcpMemory run
    exact called ran (fun _ came => ((tcpRemoveTcpCalls_plain entries).came named came).2) (remove_tcp_freed gives live · run)

/-- The entry of a new socket is in use. -/
theorem _root_.StackGlue.Poll.PublicCall.new_tcp_used (call : PublicCall p before after) {h : sockets.TcpHandle}
    (new : (shownBy call).newTcp = some h) : InUse after.sockets.tcp (UScalar.cast .Usize h.row) := by
  cases call <;> try cases new
  case addTcp answer _ ran =>
    cases answer <;> cases new
    exact add_new_used ran

/-- An entry that was in use is in use after a call, or its row has no memory. -/
theorem _root_.StackGlue.Poll.PublicReached.tcp_held_or_bare (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (call : PublicCall p before after)
    (gives : p.tcp.AT_OPEN = ok true) (used : InUse before.sockets.tcp i) :
    TcpHeldOrBare p.tcp after.sockets.tcp i := by
  have entries := p.storage.tcpEntries
  have laws := p.storage.tcpLayer
  have sized := table.seated.sized
  have counted := sized.imp fun _ ⟨_, counted, _⟩ => counted
  have moved {reads : U64} {start : p.TcpTable} (moved : TcpTablePolled p.tcp p.udp reads start after.sockets) :=
    (moved.settles laws entries).held_or_bare entries laws p.storage.tcpMemory gives (i := i)
  have on {handle : sockets.TcpHandle} (same : TcpCallKept p.tcp handle before.sockets.tcp after.sockets.tcp) :
      TcpHeldOrBare p.tcp after.sockets.tcp i := .inl (used.of_meta entries same.kept.entries)
  have listener (many : call.onListener = true) : TcpHeldOrBare p.tcp after.sockets.tcp i := by
    obtain ⟨_, _, was, _⟩ := entries before.sockets.tcp.entries
    obtain ⟨e, here, -⟩ := used _ was
    exact (TcpTableStands.listener ⟨reached.tcpLive, table.toTcpRowsNumbered, table.ready⟩ (listener_step gives)
      (call.listener_steps many (tcpNamedTagged_names entries laws p.storage.tcpMemory) table.tagged fun _ => id).1
      ⟨table.seated.row _ was i e here, .inl used⟩).2.2
  cases up : setsTcpClock (shownBy call) with
  | true =>
    obtain ⟨_, _, polled⟩ := reached.tcp_polled call up
    exact moved polled counted used
  | false =>
    cases call with
    | poll | pollIngressSingle | pollEgress => cases up
    | applyRoutes _ _ waits ran => exact moved (sync_sockets_polled 0#u64 (StackEffect.apply_routes_ran waits ran).2) counted used
    | setAnyIp _ _ _ ran => exact moved (sync_sockets_polled 0#u64 (StackEffect.set_any_ip_ran ran).2.2) counted used
    | setIpAddrs _ answer _ _ ran =>
      obtain rfl : answer = false := up
      obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨no, -⟩⟩ := StackEffect.set_ip_addrs_ran ran
      · exact .inl used
      · cases no
    | learnNeighbour4 _ _ _ _ ran => exact moved (unblocked_polled 0#u64 (interface_learn_neighbour4_told ran)) counted used
    | addTcp _ _ _ ran => exact .inl (add_used sized ran used)
    | removeTcp _ _ _ _ ran => exact remove_tcp_freed gives reached.tcpLive used ran
    | releaseTcp _ _ _ _ ran => exact release_tcp_freed gives reached.tcpLive used ran
    | openListener | accept | closeListener | abortListener | setListenerOptions => exact listener rfl
    | listen _ _ _ _ _ ran => exact on (tcp_listen_kept entries (StackEffect.tcp_view_listen p.tcp ▸ ran))
    | connect _ _ _ _ _ _ _ ran => exact on (tcp_connect_kept entries (StackEffect.tcp_view_connect p.tcp ▸ ran))
    | setTcpOptions _ _ _ _ _ ran =>
      exact on (tcp_set_options_kept entries (StackEffect.tcp_view_set_options p.tcp ▸ ran))
    | closeTcp _ _ _ _ ran => exact on (tcp_close_kept entries (StackEffect.tcp_view_close p.tcp ▸ ran))
    | abortTcp _ _ _ _ ran => exact on (tcp_abort_kept entries (StackEffect.tcp_view_abort p.tcp ▸ ran))
    | takeTcpIcmpError _ _ _ _ ran =>
      exact on (tcp_take_icmp_error_kept (StackEffect.tcp_view_take_icmp_error p.tcp ▸ ran))
    | takeAbandoned _ _ _ _ ran => exact on (tcp_take_abandoned_kept (StackEffect.tcp_view_take_abandoned p.tcp ▸ ran))
    | tcpSendSlice _ _ _ _ _ ran => exact on (tcp_send_slice_kept entries (StackEffect.tcp_view_send_slice p.tcp ▸ ran))
    | tcpSendRoom _ _ _ _ _ ran _ => exact on (tcp_send_room_answer_kept (StackEffect.tcp_view_send_room p.tcp ▸ ran) _)
    | tcpSendWritten _ _ _ _ _ ran =>
      exact on (tcp_send_written_kept entries (StackEffect.tcp_view_send_written p.tcp ▸ ran))
    | tcpRecvSlice _ _ _ _ _ _ ran =>
      exact on (tcp_recv_slice_kept entries (StackEffect.tcp_view_recv_slice p.tcp ▸ ran))
    | tcpConsume _ _ _ _ _ ran => exact on (tcp_consume_kept entries (StackEffect.tcp_view_consume p.tcp ▸ ran))
    | tcpPeekSlice _ _ _ _ _ _ ran =>
      exact on (tcp_peek_slice_kept entries (StackEffect.tcp_view_peek_slice p.tcp ▸ ran))
    | addUdp _ _ _ ran => rw [StackEffect.add_udp_tcp ran]; exact .inl used
    | bindUdp _ _ _ _ _ ran => obtain ⟨_, _, _, _, _, rfl⟩ := public_bind_of_run ran; exact .inl used
    | removeUdp _ _ _ _ ran => rw [remove_udp_tcp ran]; exact .inl used
    | permitBootstrap _ _ _ _ ran => rw [permit_ipv4_bootstrap_tcp ran]; exact .inl used
    | endBootstrap _ _ _ _ ran => rw [end_ipv4_bootstrap_tcp ran]; exact .inl used
    | _ => exact .inl used

end StackAccept
