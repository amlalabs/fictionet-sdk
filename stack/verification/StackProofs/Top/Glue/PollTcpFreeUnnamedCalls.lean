import StackProofs.Effect.AddTcp
import StackProofs.Effect.Sockets.TcpAdd
import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Top.Glue.PollReturnsTcpTableAccept
import StackProofs.Top.Glue.PollTcpFreeUnnamedPolls
import StackProofs.Top.Glue.PollTcpHostRanNumbers
import StackProofs.Top.Glue.PollTcpTableRanAccept

/-! # The row of a free entry keeps generation 0 through the calls on a socket

A call numbers a row only by `listen` and `connect`, and only the row of its own handle, whose entry is
named (`TcpEntriesCounted.in_use`). `add_tcp` makes no entry free. `remove_tcp` and `release_tcp` leave
theirs, which is free once TCP settled the row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopJoin (RowsNumbered)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts : sockets.tcp.TcpSockets TM TE B G C O}

/-- The entry of a handle the table knows is in use. -/
theorem TcpEntriesCounted.in_use (counted : TcpEntriesCounted tcp ts) {handle : sockets.TcpHandle}
    (tag : handle.tag ≠ 0#u64) {slot : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot)) :
    TcpEntryInUse tcp ts slot := by
  intro es read e here isFree
  obtain ⟨es', read', _, unnamed⟩ := counted.read
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  obtain ⟨es', e', read', _, here', same⟩ := tcpSockets_row_of_ok_iff.1 row
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  obtain rfl := Option.some.inj (here'.symm.trans here)
  exact tag (same.symm.trans (unnamed slot _ here (by rw [isFree]; exact nofun)))

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

theorem TcpFreeUnnamed.names_given {t last : TE} (names : StackEffect.NamesGiven tcp t last)
    (free : TcpFreeUnnamed tcp { ts with entries := t }) : TcpFreeUnnamed tcp { ts with entries := last } := by
  induction names with
  | over => exact free
  | @passed t _ _ _ i lent _ ih =>
    refine ih (free.write tcpEntries (RowsNumbered.refl _).kept lent rfl fun e here isFree row slot => ?_)
    obtain ⟨es, _, read, lent', _⟩ := tcpEntries t
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent'.symm.trans lent)
    exact free _ read i e row here isFree slot
  | named lent _ _ names _ ih =>
    refine ih (free.write tcpEntries (RowsNumbered.refl _).kept lent rfl fun e here isFree => ?_)
    cases here
    rw [names] at isFree
    cases isFree

theorem TcpFreeUnnamed.leave (free : TcpFreeUnnamed tcp ts) {slot : Usize} {after}
    (run : sockets.tcp.TcpSockets.leave tcp ts slot = ok after) : TcpFreeUnnamed tcp after := by
  obtain ⟨es, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp run
  refine free.write tcpEntries (RowsNumbered.refl _).kept lent rfl fun e left isFree => ?_
  cases here : es[slot]? with
  | none => rw [here] at left; cases left
  | some _ => rw [here] at left; cases left; cases isFree

variable (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

theorem TcpFreeUnnamed.free_if_settled (free : TcpFreeUnnamed tcp ts) {slot : Usize} {after}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp ts slot = ok after) : TcpFreeUnnamed tcp after := by
  obtain ⟨_, _, _, _, pull, settle, last⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp run
  have free := free.pull_reports laws tcpEntries pull
  rcases last with ⟨rfl, rfl⟩ | ⟨rfl, _, _, lent, rfl⟩
  · exact free.unsettled laws tcpEntries settle
  · exact free.settled laws tcpEntries settle lent rfl rfl

end

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable}

/-- A call that opens no row and keeps the state of every entry. -/
theorem TcpTableLive.free_kept (live : TcpTableLive p m one) (free : TcpFreeUnnamed p.tcp one)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => False) false one two)
    (kept : TcpTableKept p.tcp one two) : TcpFreeUnnamed p.tcp two :=
  free.keep p.storage.tcpEntries (live.numbers ran) kept.entries fun _ no => no.elim

/-- A call that opens the row of its handle alone and keeps the state of every entry. -/
theorem TcpTableLive.free_opened (live : TcpTableLive p m one) (counted : TcpEntriesCounted p.tcp one)
    (free : TcpFreeUnnamed p.tcp one) {handle : sockets.TcpHandle} (tag : handle.tag ≠ 0#u64)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu
      (fun i => sockets.tcp.TcpSockets.row_of p.tcp one handle = ok (.Ok i)) false one two)
    (kept : TcpTableKept p.tcp one two) : TcpFreeUnnamed p.tcp two :=
  free.keep p.storage.tcpEntries (live.numbers ran) kept.entries fun _ row => counted.in_use tag row

theorem TcpTableLive.free_listen (live : TcpTableLive p m one) (counted : TcpEntriesCounted p.tcp one)
    (free : TcpFreeUnnamed p.tcp one) {handle : sockets.TcpHandle} (tag : handle.tag ≠ 0#u64) {endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp one handle endpoint = ok (answer, two)) :
    TcpFreeUnnamed p.tcp two :=
  live.free_opened counted free tag (public_tcp_listen_ran p.storage.tcpLayer.rows (fun _ row => row) run)
    (tcp_listen_kept p.storage.tcpEntries run).kept

theorem TcpTableLive.free_set_options (live : TcpTableLive p m one) (free : TcpFreeUnnamed p.tcp one)
    {handle : sockets.TcpHandle} {options answer}
    (run : sockets.tcp.TcpSockets.set_options p.tcp one handle options = ok (answer, two)) :
    TcpFreeUnnamed p.tcp two :=
  live.free_kept free (public_tcp_set_options_ran run) (tcp_set_options_kept p.storage.tcpEntries run).kept

theorem TcpTableLive.free_remove (live : TcpTableLive p m one) (free : TcpFreeUnnamed p.tcp one) {slot : Usize}
    (run : sockets.tcp.TcpSockets.remove p.tcp one slot = ok two) : TcpFreeUnnamed p.tcp two := by
  obtain ⟨aborted, host, _, abort, left, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  have free := live.free_kept (two := { one with host, called := aborted.getD false || one.called }) free
    (.of_abort_at p.storage.tcpLayer.rows abort) (.same rfl rfl)
  exact (free.leave p.storage.tcpEntries left).free_if_settled p.storage.tcpEntries p.storage.tcpLayer freed

theorem TcpTableLive.free_release (live : TcpTableLive p m one) (free : TcpFreeUnnamed p.tcp one) {slot : Usize}
    (run : sockets.tcp.TcpSockets.release p.tcp one slot = ok two) : TcpFreeUnnamed p.tcp two := by
  rcases StackEffect.tcpSockets_release_iff.mp run with ⟨_, removed⟩ | ⟨who, _, host, _, call, last⟩
  · exact live.free_remove free removed
  have ran {called : Bool} {opens} :
      TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu opens false one { one with host, called } :=
    .of_host_call (call := .Release who) ⟨nofun, nofun⟩ nofun nofun call
  have free {called : Bool} : TcpFreeUnnamed p.tcp { one with host, called } :=
    live.free_kept free ran (.same rfl rfl)
  rcases last with ⟨_, left⟩ | ⟨_, removed⟩
  · exact free.leave p.storage.tcpEntries left
  · exact (live.ran (ran (called := one.called))).free_remove free removed

variable {ss after : p.Sockets}

theorem TcpFreeUnnamed.add_tcp (free : TcpFreeUnnamed p.tcp ss.tcp) {answer}
    (run : sockets.SocketSet.add_tcp p.tcp p.udp ss = ok (answer, after)) : TcpFreeUnnamed p.tcp after.tcp := by
  obtain ⟨_, _, rfl, names⟩ := StackEffect.socketSet_add_tcp_names run
  exact (TcpFreeUnnamed.names_given (ts := ss.tcp) p.storage.tcpEntries names free).same rfl rfl

theorem TcpTableLive.free_remove_tcp (live : TcpTableLive p m ss.tcp) (free : TcpFreeUnnamed p.tcp ss.tcp)
    {handle answer} (run : sockets.SocketSet.remove_tcp p.tcp p.udp ss handle = ok (answer, after)) :
    TcpFreeUnnamed p.tcp after.tcp := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, _, removed, _, rfl⟩
  · exact free
  · exact live.free_remove free removed

theorem TcpTableLive.free_release_tcp (live : TcpTableLive p m ss.tcp) (free : TcpFreeUnnamed p.tcp ss.tcp)
    {handle answer} (run : sockets.SocketSet.release_tcp p.tcp p.udp ss handle = ok (answer, after)) :
    TcpFreeUnnamed p.tcp after.tcp := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, _, released, _, rfl⟩
  · exact free
  · exact live.free_release free released

/-- A fresh row for a listener. -/
theorem TcpTableLive.free_listen_fresh (live : TcpTableLive p m ss.tcp) (ready : TcpTableReady p.tcp ss.tcp)
    (free : TcpFreeUnnamed p.tcp ss.tcp) {endpoint options result}
    (arm : ListenFreshRun p.tcp p.udp ss endpoint options result after) : TcpFreeUnnamed p.tcp after.tcp := by
  have entries := p.storage.tcpEntries
  have rows := p.storage.tcpLayer.rows
  cases arm with
  | full add => exact free.add_tcp add
  | listening add set listen =>
    have tag := StackEffect.add_tcp_tagged entries add
    have live := live.ran (public_tcp_add_calls add).ran
    exact (live.ran (public_tcp_set_options_ran set)).free_listen
      ((ready.add_tcp entries add).call tag (tcp_set_options_kept entries set)).entries
      (live.free_set_options (free.add_tcp add) set) tag listen
  | listenRefused add set listen _ remove =>
    have tag := StackEffect.add_tcp_tagged entries add
    have live := live.ran (public_tcp_add_calls add).ran
    have free := live.free_set_options (free.add_tcp add) set
    have live := live.ran (public_tcp_set_options_ran set)
    have free := live.free_listen
      ((ready.add_tcp entries add).call tag (tcp_set_options_kept entries set)).entries free tag listen
    exact (live.ran (public_tcp_listen_ran rows (fun _ _ => trivial) listen)).free_remove_tcp free remove
  | optionsRefused add set _ remove =>
    have live := live.ran (public_tcp_add_calls add).ran
    exact (live.ran (public_tcp_set_options_ran set)).free_remove_tcp
      (live.free_set_options (free.add_tcp add) set) remove

theorem TcpTableLive.free_accept (live : TcpTableLive p m ss.tcp) (ready : TcpTableReady p.tcp ss.tcp)
    (free : TcpFreeUnnamed p.tcp ss.tcp) {listener : sockets.listener.Listening} {answer kept}
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
    (run : sockets.listener.SocketSet.accept p.tcp p.udp ss listener = ok (answer, after, kept)) :
    TcpFreeUnnamed p.tcp after.tcp := by
  cases accept_run run with
  | unarmed _ arm | unarmedRefused _ arm | handover _ _ _ _ arm => exact live.free_listen_fresh ready free arm
  | stale | pending => exact free
  | relisten row _ _ _ listen | relistenRefused row _ _ _ listen _ =>
    exact live.free_listen ready.entries free (minted _ row) listen

end StackGlue.Poll
