import StackProofs.Top.Accept.AcceptHandshake
import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Accept.TcpFreshRow
import StackProofs.Top.Accept.TcpOpened
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollTcpTableRanConnectEntries

/-! # `Tells` for `listen`, `connect` and `accept` answering `Ok`

`tellsCall_listen_ok`, `tellsCall_connect_ok`, `tellsCall_accept_none` for `accept` answering `Ok none`, whichever way it
went, and `tellsCall_accept_handover` for one that handed a stream over that is not CLOSED, and has a fresh row, or
found no place for one.

NOT PROVED: `accept` that handed a CLOSED stream over (`AcceptHandshake` says what is missing), and one whose fresh row
was refused (`listenRefused`, `optionsRefused`). There the text is false of the code: it answers no row while a place is
free (#1459).

The three refused by TCP are in `TellsTcpLastName`, for a host that has given its last name. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r : Records}

theorem tellsCall_listen_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (.Ok (), next)) :
    TellsCall o s (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Ok ()) next ran) := by
  have calls_ mtu := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    (timed := true) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m _ _ _ _ stands _ _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨held, call, nm, once, listens, runs⟩ := stands.opens_listening made stands.program.tcpTable
    stands.reached.tcpLive stands.table.named minted ran named
  exact ⟨_, held, call, nm, once, listens, rfl, runs⟩

theorem tellsCall_connect_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (remote : sockets.Endpoint) (from_ : sockets.ListenEndpoint) (next : p.TcpTable) (cx' : iface.context.Context)
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx
      remote from_ = ok (.Ok (), next, cx')) :
    TellsCall o s (PublicCall.connect (p := p) (before := before) handle minted remote from_ (.Ok ()) next cx' ran) := by
  have calls_ mtu device := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    (timed := true) p.storage.tcpLayer.rows device (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ _ rfl
  refine tellsCall_tcp named @fun _ m _ _ _ step stands shown _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu stands.reached.lower.deviceMtu
  cases Library.ok_inj (named.symm.trans again)
  have table := stands.program.tcpTable
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := table.tcpPlaces
  obtain ⟨context, -, -, -, -, slot, nm, source, drawn, port, _, pre, post, row, -, ends, fixed, chosen, -, -, -, -, split,
    first, -, gave⟩ := public_tcp_connect_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨held, once, runs⟩ := stands.opens_once made table stands.reached.tcpLive stands.table.named made minted row read
    split rfl (fun c mem => tcpUnopened_iff.mpr ((first c mem).imp_right (.imp_left fun ⟨_, e, is⟩ => ⟨_, e, rfl, is⟩))) gave
  have addressing : step.addressing = before.ifaceState.cx.addressing :=
    (Library.ok_inj ((public_context_reads _).addressing.symm.trans shown.addressing)).symm.trans
      (by rw [show cx' = _ from context])
  refine ⟨_, held, _, nm, source, port, once, ?_, ⟨slot, rfl⟩, rfl, runs⟩
  rw [addressing]
  exact connectsTo_of_active_ends ends
    (fun is => (chosen is).elim (fun ⟨_, drew⟩ => draw_port_ne_zero drew) fun ⟨_, next⟩ => next_ephemeral_ne_zero next) fixed

/-- The row `accept` took for the listener, or that it has none. -/
theorem StandsWith.next_row {listener : sockets.listener.Listening} {fresh : Option sockets.TcpHandle} {last : p.Sockets}
    {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop} {timed : Bool}
    (stands : StandsWith o s n before m g r)
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options (.Ok fresh) last)
    (named : tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls last.tcp)
    (steps : List TcpLayerTopJoin.TcpSettleEv) (step : Step) :
    ∃ told, NextRow (userCalls (tcpHostEvents calls)) g told s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      listener { listener with row := fresh } := by
  cases arm with
  | full add =>
    simp only [tcpListenFreshCalls, add, Std.bind_ok] at named
    cases Library.ok_inj named
    exact ⟨g, .inl ⟨rfl, List.forall_mem_nil _, rfl,
      .inl (tellsTcp_add_refused stands.program stands.table add r step).2.2⟩⟩
  | listening add set listen =>
    obtain ⟨minted, new, apart, unnamed, -, live, -, table⟩ := fresh_row stands.program stands.reached.tcpLive add set
    have numbered := (stands.reached.tcpLive.ran (public_tcp_add_calls add).ran).numbered_set_options
      (stands.reached.tcpLive.numbered_add_tcp stands.table.toTcpRowsNumbered add) set
    obtain ⟨-, call, nm, once, listens, runs⟩ := stands.opens_listening made table
      live numbered.named minted listen
      (fresh_row_calls stands.program stands.reached.tcpLive add set listen named)
    refine ⟨_, .inr ⟨_, rfl, new, apart, call, nm, ?_, listens, rfl, ?_⟩⟩
    · simpa [Program.withoutTcp, put, unnamed] using once
    · simpa [Program.opened, put, Records.and] using runs

/-- `accept` answering `Ok none`, whichever way it went. -/
theorem tellsCall_accept_none (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (.Ok none, next, kept)) :
    TellsCall codeOffsets s
      (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran) := by
  have calls_ mtu := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := mtu) (timed := true)
    p.storage.tcpLayer.rows ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m g _ steps step stands _ silent _ _ => ?_
  obtain ⟨_, again, made, -⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  cases accept_run ran with
  | unarmed row arm =>
    obtain ⟨told, next⟩ := stands.next_row arm (by simpa only [tcpAcceptCalls, row] using named) made steps step
    exact ⟨told, rfl, rfl, by rw [row]; exact next⟩
  | @pending h _ row status waits =>
    cases (accept_pending_no_call (named := minted) row status waits ran).unique named
    refine ⟨g, rfl, rfl, ?_⟩
    rw [row, Records.and_silent _ silent rfl]
    exact ⟨rfl, .inl ⟨rfl, rfl, fun _ _ has => stands.handshake_waits (minted h row) has status waits⟩⟩
  | @relisten h _ _ row status closed nothing listen =>
    obtain ⟨-, call, nm, once, listens, runs⟩ := stands.opens_listening made stands.program.tcpTable
      stands.reached.tcpLive stands.table.named (minted h row) listen
      ((tcpAcceptCalls_relisten row status closed nothing).symm.trans named)
    refine ⟨g.opened h nm (some listener.«local»), rfl, rfl, ?_⟩
    rw [row]
    exact ⟨rfl, .inr ⟨call, nm, once, listens, rfl, runs⟩⟩

/-- `accept` that handed a stream over, where the fresh row was not refused. -/
theorem tellsCall_accept_handover {listener : sockets.listener.Listening}
    {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
    {fresh : Option sockets.TcpHandle} {next : p.Sockets} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (open_ : st.state ≠ .Closed)
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options (.Ok fresh) next)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Ok (some h), next, { listener with row := fresh })) :
    TellsCall codeOffsets s (PublicCall.accept (p := p) (before := before) listener minted (.Ok (some h)) next
      { listener with row := fresh } ran) := by
  have calls_ mtu := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := mtu) (timed := true)
    p.storage.tcpLayer.rows ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m g _ steps step stands _ _ reached _ => ?_
  obtain ⟨_, again, made, -⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨told, next⟩ := stands.next_row arm ((tcpAcceptCalls_handover row status state fun closed => (open_ closed).elim).symm.trans named) made
    steps step
  refine ⟨told, row, rfl, rfl, next, fun listens _ has => stands.handshake_of_handover (minted h row) listens has status
    state open_ (rel_after stands.records stands.holds reached rfl rfl) (accept_row_kept arm fun k is => ?_)⟩
  obtain ⟨held, place⟩ := stands.program.tcpTable.name_row has
  subst is
  cases arm with
  | listening add =>
    rw [place, u32_cast_usize_val]
    exact fun same => (TcpTableOf.added stands.program add).2.1 h held (UScalar.eq_of_val_eq same)

#print axioms tellsCall_listen_ok
#print axioms tellsCall_connect_ok
#print axioms tellsCall_accept_none
#print axioms tellsCall_accept_handover

end StackAccept
