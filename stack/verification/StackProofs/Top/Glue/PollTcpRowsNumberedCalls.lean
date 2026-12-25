import StackProofs.Effect.AddTcp
import StackProofs.Effect.Sockets.TcpAdd
import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Top.Glue.PollReturnsTcpTableAccept
import StackProofs.Top.Glue.PollPublicReachedSettingsNamed
import StackProofs.Top.Glue.PollTcpHostRanNumbers
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import StackProofs.Top.Glue.PollTcpRowsNumberedPolls
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollTcpTableRanClose

/-! # The rows of the entries keep their generations through the calls on a socket

A call numbers a row only by `listen` and `connect`, and only the row of its own handle, whose entry is
named (`TcpEntriesCounted.in_use`) and then keeps the new generation. A refused one numbers no row, and its
ABORT leaves the number. `add_tcp` makes no entry free, and takes one whose row has generation 0.
`remove_tcp` and `release_tcp` leave theirs, which is free once TCP settled the row; the RELEASE changes who holds
that row alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopJoin (NumbersWithin HoldersKept OpensWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts : sockets.tcp.TcpSockets TM TE B G C O}

/-- The entry of a handle the table knows is named. -/
theorem TcpEntriesCounted.named (counted : TcpEntriesCounted tcp ts) {handle : sockets.TcpHandle}
    (tag : handle.tag ≠ 0#u64) {slot : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot))
    {es : Slice sockets.TcpEntry} (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    {e : sockets.TcpEntry} (here : es[slot]? = some e) : e.state = .Named := by
  by_contra isNot
  obtain ⟨es', read', _, unnamed⟩ := counted.read
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  obtain ⟨es', e', read', _, here', same⟩ := tcpSockets_row_of_ok_iff.1 row
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  obtain rfl := Option.some.inj (here'.symm.trans here)
  exact tag (same.symm.trans (unnamed slot _ here isNot))

theorem TcpEntriesCounted.in_use (counted : TcpEntriesCounted tcp ts) {handle : sockets.TcpHandle}
    (tag : handle.tag ≠ 0#u64) {slot : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot)) :
    TcpEntryInUse tcp ts slot := fun _ read => by
  obtain ⟨_, e, read', _, here, _⟩ := tcpSockets_row_of_ok_iff.1 row
  cases Library.ok_inj (read'.symm.trans read)
  exact ⟨e, here, by rw [counted.named tag row read here]; exact nofun⟩

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

private theorem names_given {t last : TE} (names : StackEffect.NamesGiven tcp t last)
    (unopened : TcpLayerTopJoin.RowsUnopened tcp.fictionet_layer_tcpmemoryMemoryInst ts.host)
    (numbered : TcpFreeUnnamed tcp { ts with entries := t } ∧ TcpNamedNumbered tcp { ts with entries := t }) :
    TcpFreeUnnamed tcp { ts with entries := last } ∧ TcpNamedNumbered tcp { ts with entries := last } := by
  induction names with
  | over => exact numbered
  | @passed t _ _ _ i lent _ ih =>
    refine ih ⟨numbered.1.write tcpEntries (HoldersKept.refl _).numbers lent rfl fun e here isFree row slot => ?_,
      numbered.2.write tcpEntries (HoldersKept.refl _).heldBut lent rfl fun e here inUse => .inl ⟨e, here, inUse, rfl⟩⟩
    obtain ⟨es, _, read, lent', _⟩ := tcpEntries t
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent'.symm.trans lent)
    exact numbered.1.entry read here isFree slot
  | @named t _ _ _ i old _ lent there wasFree names never _ ih =>
    refine ih ⟨numbered.1.write tcpEntries (HoldersKept.refl _).numbers lent rfl fun e here isFree => ?_,
      numbered.2.write tcpEntries (HoldersKept.refl _).heldBut lent rfl fun e here _ => .inr fun row slot => ?_⟩
    · cases here
      rw [names] at isFree
      cases isFree
    · cases here
      obtain ⟨es, _, read, lent', _⟩ := tcpEntries t
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent'.symm.trans lent)
      have zero := numbered.1.entry read there wasFree slot
      rw [never]
      exact ⟨zero, nofun, (unopened i row slot zero).owned⟩

theorem TcpFreeUnnamed.leave (free : TcpFreeUnnamed tcp ts) {slot : Usize} {after}
    (run : sockets.tcp.TcpSockets.leave tcp ts slot = ok after) : TcpFreeUnnamed tcp after := by
  obtain ⟨es, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp run
  refine free.write tcpEntries (HoldersKept.refl _).numbers lent rfl fun e left isFree => ?_
  cases here : es[slot]? with
  | none => rw [here] at left; cases left
  | some _ => rw [here] at left; cases left; cases isFree

end

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable}

/-- A call that opens no row and keeps the entries in use. -/
theorem TcpTableLive.numbered_kept (live : TcpTableLive p m one) (numbered : TcpRowsNumbered p.tcp one)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => False) false one two)
    (kept : TcpTableKept p.tcp one two) (entries : TcpOpenedKept p.tcp (fun _ => False) one two) :
    TcpRowsNumbered p.tcp two :=
  ⟨numbered.free.keep p.storage.tcpEntries (live.heldBut ran).kept kept.entries fun _ no => no.elim,
    numbered.named.step (live.heldBut ran) entries fun _ _ _ _ _ no => no.elim,
    numbered.seated.step (live.seats ran) (.of_meta p.storage.tcpEntries kept.entries),
    live.listens ran numbered.listens⟩

/-- A call whose OPEN of the handle's row was answered with a name, and that wrote the name's generation in
the entry. -/
private theorem TcpTableLive.named_opened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    {handle : sockets.TcpHandle} {who : fictionet_interface_streams.tcp.TcpName} {call} {data : Slice U8}
    {octets : List U8} {pre post : List (TcpSettleCall × TcpSettleAnswer)} {es es' : Slice sockets.TcpEntry}
    {written : sockets.TcpEntry → sockets.TcpEntry}
    (row : sockets.tcp.TcpSockets.row_of p.tcp one handle = ok (.Ok who.row))
    (opening : TcpLayerTopJoin.opensCall call = true)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu
      (fun i => sockets.tcp.TcpSockets.row_of p.tcp one handle = ok (.Ok i)) false one
      (pre ++ [(.inl (call, data), .inl (.Named who, octets))] ++ post) two)
    (later : ∀ c ∈ post, NumbersWithin (· ≠ who.row) c.1 c.2)
    (entries : TcpOpenedKept p.tcp (fun i => sockets.tcp.TcpSockets.row_of p.tcp one handle = ok (.Ok i)) one two)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (read' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es')
    (wrote : ∀ e, es[who.row]? = some e → es'[who.row]? = some (written e))
    (opened : ∀ e, (written e).opened = some who.generation) : TcpNamedNumbered p.tcp two := by
  refine named.step (live.heldBut ran.ran) entries fun es'' read'' i e' line asked here' _ slot => ?_
  cases Library.ok_inj (asked.symm.trans row)
  cases Library.ok_inj (read''.symm.trans read')
  obtain ⟨_, e, held, _, here, _⟩ := tcpSockets_row_of_ok_iff.1 row
  cases Library.ok_inj (held.symm.trans read)
  cases Option.some.inj (here'.symm.trans (wrote e here))
  rw [List.append_assoc, List.singleton_append] at ran
  rw [opened e]
  exact live.opened opening ran later line slot

theorem TcpTableLive.numbered_listen (live : TcpTableLive p m one) (counted : TcpEntriesCounted p.tcp one)
    (numbered : TcpRowsNumbered p.tcp one) {handle : sockets.TcpHandle} (tag : handle.tag ≠ 0#u64) {endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp one handle endpoint = ok (answer, two)) :
    TcpRowsNumbered p.tcp two := by
  have entries := p.storage.tcpEntries
  obtain ⟨calls, named, ran⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    p.storage.tcpLayer.rows (fun _ row => row) run
  have kept := (tcp_listen_kept entries run).kept.entries
  refine ⟨numbered.free.keep entries (live.heldBut ran.ran).kept kept fun _ row => counted.in_use tag row, ?_,
    numbered.seated.step (live.seats ran.ran) (.of_meta entries kept), live.listens ran.ran numbered.listens⟩
  cases answer with
  | Err _ =>
    exact numbered.named.step (live.heldBut_of ran fun c mem =>
      let ⟨_, _, _, _, unopened⟩ := public_tcp_listen_err_calls entries run named
      let ⟨_, _, unopened⟩ := unopened c mem
      unopened.numbers)
      ((tcpOpenedKept_frame entries one (fun _ => False)).listen (fun _ _ ok => by cases ok) run (.refl one))
      fun _ _ _ _ _ no => no.elim
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, _, nm, _, _, _, _, row, rfl, -, -, read', -, wrote, -, rfl, -, later, -⟩ :=
      public_tcp_listen_ok_entries entries run named read
    exact live.named_opened numbered.named row rfl ran (fun c mem => by
      obtain ⟨_, _, rfl⟩ := later c mem; exact OpensWithin.numbers (by exact nofun) _)
      ((tcpOpenedKept_frame entries one _).listen (fun _ row _ => tcpOpenedKept_opens entries one row) run (.refl one))
      read read' wrote fun _ => rfl

theorem TcpTableLive.numbered_connect (live : TcpTableLive p m one) (counted : TcpEntriesCounted p.tcp one)
    (numbered : TcpRowsNumbered p.tcp one) {handle : sockets.TcpHandle} (tag : handle.tag ≠ 0#u64)
    {cx cx' : iface.context.Context} {remote endpoint answer} (device : cx.device_ip_mtu = m.base.mtu)
    (run : sockets.tcp_calls.TcpSockets.connect p.tcp one handle cx remote endpoint = ok (answer, two, cx')) :
    TcpRowsNumbered p.tcp two := by
  have entries := p.storage.tcpEntries
  obtain ⟨calls, named, ran⟩ := public_tcp_connect_calls (laws := p.storage.tcpLayer) p.storage.tcpLayer.rows device
    (fun _ row => row) run
  have kept := (tcp_connect_kept entries run).kept.entries
  refine ⟨numbered.free.keep entries (live.heldBut ran.ran).kept kept fun _ row => counted.in_use tag row, ?_,
    numbered.seated.step (live.seats ran.ran) (.of_meta entries kept), live.listens ran.ran numbered.listens⟩
  cases answer with
  | Err _ =>
    exact numbered.named.step (live.heldBut_of ran fun c mem =>
      let ⟨_, _, _, _, unopened⟩ := public_tcp_connect_err_calls entries run named
      let ⟨_, _, unopened⟩ := unopened c mem
      unopened.numbers)
      ((tcpOpenedKept_frame entries one (fun _ => False)).connect (fun _ _ ok => by cases ok) run (.refl one))
      fun _ _ _ _ _ no => no.elim
  | Ok _ =>
    obtain ⟨es, _, read, _⟩ := entries one.entries
    obtain ⟨-, -, -, -, -, _, nm, _, _, _, _, _, _, row, rfl, -, -, -, read', -, wrote, -, rfl, -, later, -⟩ :=
      public_tcp_connect_ok_entries entries run named read
    exact live.named_opened numbered.named row rfl ran (fun c mem => by
      obtain ⟨_, _, rfl⟩ := later c mem; exact OpensWithin.numbers (by exact nofun) _)
      ((tcpOpenedKept_frame entries one _).connect (fun _ row _ => tcpOpenedKept_opens entries one row) run (.refl one))
      read read' wrote fun _ => rfl

theorem TcpTableLive.numbered_set_options (live : TcpTableLive p m one) (numbered : TcpRowsNumbered p.tcp one)
    {handle : sockets.TcpHandle} {options answer}
    (run : sockets.tcp.TcpSockets.set_options p.tcp one handle options = ok (answer, two)) :
    TcpRowsNumbered p.tcp two :=
  live.numbered_kept numbered (public_tcp_set_options_ran run) (tcp_set_options_kept p.storage.tcpEntries run).kept
    (tcpOpenedKept_set_options p.storage.tcpEntries run)

/-- `name_at` names the place it was asked for. -/
private theorem name_at_row {ts : p.TcpTable} {slot : Usize} {who : fictionet_interface_streams.tcp.TcpName}
    (run : sockets.tcp.TcpSockets.name_at p.tcp ts slot = ok (some who)) : who.row = slot := by
  unfold sockets.tcp.TcpSockets.name_at at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => cases Library.ok_inj run
  | some e =>
    dsimp only at run
    cases opened : e.opened <;> rw [opened] at run <;> cases Library.ok_inj run
    rfl

/-- What the ABORT of `remove`, its leaving and its settlement do to the rows. -/
theorem TcpTableLive.remove_rows (live : TcpTableLive p m one) (free : TcpFreeUnnamed p.tcp one) {slot : Usize}
    (run : sockets.tcp.TcpSockets.remove p.tcp one slot = ok two) :
    TcpFreeUnnamed p.tcp two ∧ TcpNamedRowsKept p.tcp one two := by
  have entries := p.storage.tcpEntries
  obtain ⟨aborted, host, _, abort, left, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  have held := live.heldBut (two := { one with host, called := aborted.getD false || one.called })
    (opens := fun _ => False) (.of_abort_at p.storage.tcpLayer.rows abort)
  have free := free.keep (two := { one with host, called := aborted.getD false || one.called }) entries held.kept
    (TcpEntriesMetaEq.refl p.tcp one) fun _ no => no.elim
  have laws := p.storage.tcpLayer
  exact ⟨(tcpFreeUnnamed_frame entries laws).free_if_settled laws entries freed (free.leave entries left),
    (tcpNamedRowsKept_frame entries laws one).free_if_settled laws entries freed
      (.leave entries (one := one) (by rfl) (by exact fun i row slot _ => held i row slot id) left)⟩

theorem TcpTableLive.release_rows (live : TcpTableLive p m one) (free : TcpFreeUnnamed p.tcp one) {slot : Usize}
    (inUse : TcpEntryInUse p.tcp one slot) (run : sockets.tcp.TcpSockets.release p.tcp one slot = ok two) :
    TcpFreeUnnamed p.tcp two ∧ TcpNamedRowsKept p.tcp one two := by
  have entries := p.storage.tcpEntries
  rcases StackEffect.tcpSockets_release_iff.mp run with ⟨_, removed⟩ | ⟨who, answer, host, name_, call, last⟩
  · exact live.remove_rows free removed
  have ran {called : Bool} : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) false one
      [(.inl (.Release who, tcpNoOctets), .inl (answer, []))] { one with host, called } :=
    .of_host_call (call := .Release who) ⟨nofun, nofun⟩ nofun (fun _ _ => trivial) call
  rcases last with ⟨rfl, left⟩ | ⟨refused, removed⟩
  · have held := live.heldBut_of (but := (· = slot)) (ran (called := true)) fun _ mem => by
      cases List.mem_singleton.mp mem
      rintro _ ⟨⟩
      exact name_at_row name_
    have free := free.keep entries (two := { one with host, called := true }) held.kept
      (TcpEntriesMetaEq.refl p.tcp one) fun _ here => here ▸ inUse
    exact ⟨free.leave entries left, .leave entries (one := one) (by rfl) (by exact held) left⟩
  · have held := live.heldBut_of (but := fun _ => False) (ran (called := one.called)) fun _ mem => by
      cases List.mem_singleton.mp mem
      rcases TcpTop.host_call_release_answer call with rfl | rfl
      · exact absurd rfl refused
      · trivial
    have gone := (live.ran ran.ran).remove_rows
      (free.keep entries (two := { one with host }) held.kept (TcpEntriesMetaEq.refl p.tcp one) fun _ no => no.elim)
      removed
    exact ⟨gone.1, (TcpNamedRowsKept.of_entries held rfl).trans gone.2⟩

variable {ss after : p.Sockets}

theorem TcpTableLive.numbered_add_tcp (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    {answer} (run : sockets.SocketSet.add_tcp p.tcp p.udp ss = ok (answer, after)) :
    TcpRowsNumbered p.tcp after.tcp := by
  have entries := p.storage.tcpEntries
  have ran := (public_tcp_add_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu) (opens := fun _ => True)
    (timed := false) run).ran
  have seated := numbered.seated.step (live.seats ran)
    ((tcpPlacesKept_frame entries ss.tcp).add_tcp run (.of_entries rfl))
  obtain ⟨_, _, rfl, names⟩ := StackEffect.socketSet_add_tcp_names run
  have named := names_given (ts := ss.tcp) entries names live.unopened ⟨numbered.free, numbered.named⟩
  exact ⟨named.1.same rfl rfl, named.2.same rfl rfl, seated, live.listens ran numbered.listens⟩

theorem TcpTableLive.numbered_remove_tcp (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    {handle answer} (run : sockets.SocketSet.remove_tcp p.tcp p.udp ss handle = ok (answer, after)) :
    TcpRowsNumbered p.tcp after.tcp := by
  have entries := (tcpOpenedKept_frame p.storage.tcpEntries ss.tcp fun _ => False).remove_tcp run (.refl _)
  have ran := public_tcp_remove_ran (laws := p.storage.tcpLayer) (mtu := m.base.mtu) (timed := false)
    p.storage.tcpLayer.rows run
  have seated := numbered.seated.step (live.seats ran)
    ((tcpPlacesKept_frame p.storage.tcpEntries ss.tcp).entry.remove_tcp run (.of_entries rfl))
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, _, removed, _, rfl⟩
  · exact numbered
  · have rows := live.remove_rows numbered.free removed
    exact ⟨rows.1, numbered.named.rows_kept rows.2 entries, seated, live.listens ran numbered.listens⟩

theorem TcpTableLive.numbered_release_tcp (live : TcpTableLive p m ss.tcp) (counted : TcpEntriesCounted p.tcp ss.tcp)
    (numbered : TcpRowsNumbered p.tcp ss.tcp) {handle : sockets.TcpHandle} (tag : handle.tag ≠ 0#u64) {answer}
    (run : sockets.SocketSet.release_tcp p.tcp p.udp ss handle = ok (answer, after)) :
    TcpRowsNumbered p.tcp after.tcp := by
  have entries := (tcpOpenedKept_frame p.storage.tcpEntries ss.tcp fun _ => False).release_tcp run (.refl _)
  have ran := public_tcp_release_ran (laws := p.storage.tcpLayer) (mtu := m.base.mtu) (timed := false)
    p.storage.tcpLayer.rows run
  have seated := numbered.seated.step (live.seats ran)
    ((tcpPlacesKept_frame p.storage.tcpEntries ss.tcp).entry.release_tcp run (.of_entries rfl))
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, row, released, _, rfl⟩
  · exact numbered
  · have rows := live.release_rows numbered.free (counted.in_use tag row) released
    exact ⟨rows.1, numbered.named.rows_kept rows.2 entries, seated, live.listens ran numbered.listens⟩

/-- A fresh row for a listener. -/
theorem TcpTableLive.numbered_listen_fresh (live : TcpTableLive p m ss.tcp) (ready : TcpTableReady p.tcp ss.tcp)
    (numbered : TcpRowsNumbered p.tcp ss.tcp) {endpoint options result}
    (arm : ListenFreshRun p.tcp p.udp ss endpoint options result after) : TcpRowsNumbered p.tcp after.tcp := by
  have entries := p.storage.tcpEntries
  have rows := p.storage.tcpLayer.rows
  cases arm with
  | full add => exact live.numbered_add_tcp numbered add
  | listening add set listen =>
    have tag := StackEffect.add_tcp_tagged entries add
    have added := live.numbered_add_tcp numbered add
    have live := live.ran (public_tcp_add_calls add).ran
    exact (live.ran (public_tcp_set_options_ran set)).numbered_listen
      ((ready.add_tcp entries add).call tag (tcp_set_options_kept entries set)).entries
      (live.numbered_set_options added set) tag listen
  | listenRefused add set listen _ remove =>
    have tag := StackEffect.add_tcp_tagged entries add
    have added := live.numbered_add_tcp numbered add
    have live := live.ran (public_tcp_add_calls add).ran
    have numbered := live.numbered_set_options added set
    have live := live.ran (public_tcp_set_options_ran set)
    have numbered := live.numbered_listen
      ((ready.add_tcp entries add).call tag (tcp_set_options_kept entries set)).entries numbered tag listen
    exact (live.ran (public_tcp_listen_ran rows (fun _ _ => trivial) listen)).numbered_remove_tcp numbered remove
  | optionsRefused add set _ remove =>
    have added := live.numbered_add_tcp numbered add
    have live := live.ran (public_tcp_add_calls add).ran
    exact (live.ran (public_tcp_set_options_ran set)).numbered_remove_tcp
      (live.numbered_set_options added set) remove

theorem TcpTableLive.numbered_accept (live : TcpTableLive p m ss.tcp) (ready : TcpTableReady p.tcp ss.tcp)
    (numbered : TcpRowsNumbered p.tcp ss.tcp) {listener : sockets.listener.Listening} {answer kept}
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
    (run : sockets.listener.SocketSet.accept p.tcp p.udp ss listener = ok (answer, after, kept)) :
    TcpRowsNumbered p.tcp after.tcp := by
  cases accept_run run with
  | unarmed _ arm | unarmedRefused _ arm | handover _ _ _ _ arm => exact live.numbered_listen_fresh ready numbered arm
  | stale | pending => exact numbered
  | relisten row _ _ _ listen | relistenRefused row _ _ _ listen _ =>
    exact live.numbered_listen ready.entries numbered (minted _ row) listen

end StackGlue.Poll
