import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.TcpEntriesTo
import NetProofs.Lemmas.SliceIndex
import NetProofs.Top.Calls.Connect
import StackProofs.Top.Glue.PollTcpFreshListens
import StackProofs.Top.Glue.PollTcpRowGiven
import StackProofs.Top.Glue.PollTcpSetsNamed
import StackProofs.Top.Glue.PollTcpTableGrown
import StackProofs.Top.Glue.PollTcpTableRanCloseEntries
import StackProofs.Top.Glue.PollTcpUnopenedResets

/-! # What a refused `connect` leaves

"The row is free again then": the first two parts of the clause `connect` of `RefusalsMeet`, with the clause's own text, for
the call that runs. The new socket's entry keeps no connection until an OPEN is taken, so
its row is unopened when it is given back, and is settled at once. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect NetCalls
open StackAccept (TcpMisfit)
open TcpLayerTopJoin (opensCall)

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

/-- Every entry has the state, tag, generation and connection it had, and no reset was queued. -/
private structure Tried (one two : p.TcpTable) : Prop where
  entries : TcpEntriesMetaEq p.tcp one two
  opened : TcpOpenedKept p.tcp (fun _ => False) one two
  owed : two.host.owed_len = one.host.owed_len

private theorem Tried.trans {one two three : p.TcpTable} (first : Tried one two) (then_ : Tried two three) :
    Tried one three where
  entries := first.entries.trans then_.entries
  opened es read := by
    obtain ⟨_, mid, later⟩ := then_.opened es read
    obtain ⟨_, start, before⟩ := first.opened _ mid
    refine ⟨_, start, fun i e none_ here inUse => ?_⟩
    obtain ⟨_, here, inUse, same⟩ := later i e none_ here inUse
    obtain ⟨_, here, inUse, same'⟩ := before i _ none_ here inUse
    exact ⟨_, here, inUse, same.trans same'⟩
  owed := then_.owed.trans first.owed

private theorem options_tried {ss added : p.Sockets} {h : sockets.TcpHandle} {options answer} {after : p.TcpTable} {buffers}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Ok h, added))
    (set : sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp added.tcp h options = ok (answer, after)) :
    Tried added.tcp after := by
  rw [tcp_view_set_options] at set
  have entries := p.storage.tcpEntries
  exact ⟨(tcpSockets_set_options_metaEq entries set).2.2, tcpOpenedKept_set_options entries set,
    congrArg (·.owed_len) (tcp_set_options_fresh_host add set)⟩

/-- Calls that opened nothing. -/
private theorem refused_tried {m : PublicModel p} {one two : p.TcpTable} (live : TcpTableLive p m one) {opens es es' calls}
    {aborts : Usize → Prop} (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (left : TcpTableAfter p.tcp one es calls two es')
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one calls two)
    (unopened : ∀ c ∈ calls, ∃ slot, TcpUnopened (opensCall · = true) slot (aborts slot) c) : Tried one two := by
  have at_ {i : Usize} {e'} (now : es'[i]? = some e') : ∃ e, es[i]? = some e ∧ e' = tcpEntryAfterCalls i e calls := by
    obtain ⟨e, here⟩ := beside left.length.symm now
    exact ⟨e, here, Option.some.inj (now.symm.trans (left.entry i e here))⟩
  refine ⟨fun _ again => ?_, fun _ again => ?_, ?_⟩
  · cases Library.ok_inj (again.symm.trans read)
    refine ⟨es', left.read, left.length, fun i e e' here now => ?_⟩
    obtain ⟨_, was, rfl⟩ := at_ now
    cases here.symm.trans was
    have keeps := tcpEntryAfterCalls_keeps i e calls
    exact ⟨keeps.1, keeps.2.1, keeps.2.2.1⟩
  · cases Library.ok_inj (again.symm.trans left.read)
    refine ⟨es, read, fun i e' _ now inUse => ?_⟩
    obtain ⟨e, here, rfl⟩ := at_ now
    have keeps := tcpEntryAfterCalls_keeps i e calls
    exact ⟨e, here, keeps.1.symm.trans inUse, keeps.2.2.2.1⟩
  · obtain ⟨_, _, rel⟩ := live
    exact ran.1.owed_len (unopened := fun _ => False) rel nofun fun c mem => have ⟨_, is⟩ := unopened c mem; .first is

/-- A row was added, calls that opened nothing followed, and the row was given back. -/
private theorem freed {start mid last : p.State} {h : sockets.TcpHandle} {added : p.Sockets} {removed} {buffers}
    (first : Live start) (add : sockets.SocketSet.add_tcp p.tcp p.udp start.sockets buffers = ok (.Ok h, added))
    (tried : Tried added.tcp mid.sockets.tcp) (live : Live mid) (after : Live last)
    (remove : sockets.SocketSet.remove_tcp p.tcp p.udp mid.sockets h = ok (removed, last.sockets))
    (before : n.sockets = start.sockets) (now : left.sockets = last.sockets) : TcpFreed n left := by
  have laws := p.storage.tcpLayer
  have entries := p.storage.tcpEntries
  obtain ⟨_, started, kept⟩ := first
  obtain ⟨m, reached, table⟩ := live
  obtain ⟨_, ended, final⟩ := after
  have sized := kept.tcp.seated.sized
  obtain ⟨larger, fitted, looked, is, _, _, old, generation, taken⟩ :=
    add_tcp_taken laws p.storage.tcpMemory entries sized add
  obtain ⟨more, grown, given, open_⟩ := looked.took laws p.storage.tcpMemory sized
  obtain ⟨was, _, read, -⟩ := entries start.sockets.tcp.entries
  obtain ⟨_, again, both⟩ := grown.storage.entries was read
  cases Library.ok_inj (taken.read.symm.trans again)
  obtain ⟨es, readMid, length, same⟩ := tried.entries _ taken.left
  have used := taken.now
  obtain ⟨e, here⟩ := beside length used
  obtain ⟨state, -, number⟩ := same _ _ e used here
  have unopened : e.opened = none := by
    obtain ⟨_, again, before⟩ := tried.opened es readMid
    obtain ⟨_, was, -, opened⟩ := before _ e nofun here state
    cases Library.ok_inj (again.symm.trans taken.left)
    cases was.symm.trans used
    exact opened.trans tcpEntry_empty_fields.1
  have row := tcpSockets_row_of_of_entriesMetaEq tried.entries
    (tcpSockets_row_of_ok_iff.mpr ⟨_, _, taken.left, rfl, used, rfl⟩)
  obtain rfl : removed = .Ok () := by
    rcases socketSet_remove_tcp_iff.mp remove with ⟨no, -⟩ | ⟨_, _, -, -, is, -⟩
    · cases Library.ok_inj (row.symm.trans no)
    · exact is
  obtain ⟨_, named, ran⟩ := public_tcp_remove_calls (laws := laws) (mtu := m.base.mtu) laws.rows p.storage.tcpMemory remove
  obtain ⟨-, -, -, -, _, _, number_, said, _, _, again, rfl, answered, cleared, readLast, -, gone, others⟩ :=
    public_tcp_remove_ok_entries entries remove named readMid
  cases Library.ok_inj (row.symm.trans again)
  have abort := TcpUnopened.abort (asks := (opensCall · = true)) (slot := UScalar.cast .Usize h.row) trivial number_ answered
  have live := reached.tcpLive
  obtain rfl := live.settled_unopened table.tcp.named table.tcp.seated (pre := _ :: _) ran
    (List.forall_mem_cons.mpr ⟨abort.unnamed, fun c mem => (cleared c mem).unnamed⟩) readMid here state unopened
  have owed := live.owed_len_unopened table.tcp.named ran (List.forall_mem_cons.mpr ⟨.first abort, List.forall_mem_append.mpr
    ⟨fun c mem => by cases cleared c mem with | pull => exact .first (slot := 0#usize) (aborts := True) (.pull _) | back => exact .settle rfl,
      List.forall_mem_singleton.mpr (.settle rfl)⟩⟩) readMid here state unopened
  obtain ⟨new, there, -, -, -, turned, free⟩ := gone e here
  obtain ⟨last_, slot⟩ := final.tcp.seated.row _ readLast _ new there
  have bare := ended.tcpLive.unopened _ last_ slot (final.tcp.free.entry readLast there free slot)
  obtain ⟨within, start_⟩ := grown_entry both ((slice_getElem?_eq_val _ _).symm.trans taken.was)
  have queued : added.tcp.host.owed_len = start.sockets.tcp.host.owed_len := by
    rw [is, given.only_rows (started.tcpLive.grown grown) (kept.tcp.toTcpRowsNumbered.grown laws entries grown), grown.fields]
  refine ⟨⟨was, _, (UScalar.cast .Usize h.row : Usize).val, old, new, by rwa [TcpEntries, before],
    by rwa [TcpEntries, now], within, start_,
    (slice_getElem?_eq_val _ _).symm.trans there, taken.free, free, ?_,
    ⟨_, last_, rfl, by rw [now]; exact slot.choose_spec.2.2, bare.generation, bare.closed, bare.reset, bare.reports⟩,
    fun i e₀ other here => ?_⟩,
    by rw [before, now]; exact owed.trans (tried.owed.trans queued)⟩
  · rw [turned, number]; exact taken.grown
  obtain ⟨j, rfl⟩ := index_of here
  have other : j ≠ UScalar.cast .Usize h.row := fun same => other (congrArg _ same)
  have inLarger : _[j]? = some e₀ := (slice_getElem?_eq_val _ _).trans
    ((congrArg (·[j.val]?) both).trans (List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1 ▸ here))
  have inAdded := (taken.others j other).trans inLarger
  obtain ⟨e₁, inMid⟩ := beside length inAdded
  have kept₁ := same j e₀ e₁ inAdded inMid
  obtain ⟨state, tag, generation, -⟩ := tcpEntryAfterCalls_keeps j e₁ _
  exact ⟨_, (slice_getElem?_eq_val _ _).symm.trans (others j e₁ other inMid), state.trans kept₁.1, tag.trans kept₁.2.1,
    generation.trans kept₁.2.2⟩

theorem connect_freed {T S : Type} {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {to_ : T} {from_ : S} {named : LocalEnd} {e : ConnectError} {buffers : TcpBuffers} {options : TcpOptions} (reached : Reached n)
    (converted : toLocal.into from_ = ok named)
    (ran : nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left)) :
    (TcpMisfit buffers ∨ NoHops options ∨ named.port = .Number 0#u16 → left = n) ∧
      (¬ (TcpMisfit buffers ∨ NoHops options ∨ named.port = .Number 0#u16) → e ≠ .Full → TcpFreed n left) := by
  obtain ⟨dev, live⟩ := reached.live
  obtain ⟨_, _, -, again, calls, made⟩ := connect (dev := dev) ran
  cases Library.ok_inj (again.symm.trans converted)
  rw [← or_assoc, ← forStack_none]
  have whole : stateOf left dev = stateOf n dev → left = n := stateOf_inj
  have now : left.sockets = (stateOf left dev).sockets := rfl
  generalize stateOf left dev = last at calls made now whole
  generalize took : (.Err e : SocketAnswer TcpStream ConnectError) = answer at made
  cases made with
  | invalid why => exact ⟨fun _ => whole rfl, fun fine => (fine (.inl why)).elim⟩
  | noPort asks => exact ⟨fun _ => whole rfl, fun fine => (fine (.inr asks)).elim⟩
  | full _ _ _ asks valid =>
    cases took
    exact ⟨fun bad => (bad.elim valid fun none_ => nomatch none_.symm.trans asks).elim, fun _ other => absurd rfl other⟩
  | taken => cases took
  | refused h minted next add kept changed _ asks _ tried _ asked _ _ remove valid =>
    refine ⟨fun bad => (bad.elim valid fun none_ => nomatch none_.symm.trans asks).elim, fun _ _ => ?_⟩
    have second := (live.step (.addTcp buffers (.Ok h) next add)).step (.setTcpOptions h minted options _ kept changed)
    have third := second.step (.connect h minted _ _ _ tried _ asked)
    refine freed live add ((options_tried add changed).trans ?_) third (third.step (.removeTcp h minted _ _ remove)) remove rfl now
    rw [tcp_view_connect] at asked
    obtain ⟨m, reached, -⟩ := second
    obtain ⟨_, named, ran⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := fun _ => True) p.storage.tcpLayer.rows reached.lower.deviceMtu (fun _ _ => trivial) asked
    obtain ⟨_, _, read, left, unopened⟩ := public_tcp_connect_err_calls p.storage.tcpEntries asked named
    exact refused_tried reached.tcpLive read left ran fun c mem => have ⟨_, _, is⟩ := unopened c mem; ⟨_, is⟩

end NetAccept
