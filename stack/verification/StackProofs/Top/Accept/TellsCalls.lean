import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.NoHostCalls
import StackProofs.Top.Accept.QuietSettings
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Accept.TellsTcpAdd
import StackProofs.Top.Accept.TellsTcpOpen
import StackProofs.Top.Accept.TellsTcpOpenRefused
import StackProofs.Top.Accept.TellsTcpOptions
import StackProofs.Top.Accept.TellsTcpRefused
import StackProofs.Top.Accept.TellsTcpTakes
import StackProofs.Top.Accept.UdpUnfitItems

/-! # `Tells` for one call of a program

`TellsCall o s call`: from what stands before the call, and at the step its native code made, there is a
ledger after the call with which the clause `Tells` holds. It is the shape the last join asks for every
call. Its premises are those of `KeepsProgram`, which the join has at every state of a run.
Here it is proved for

* the calls that call no layer and are on no socket (the reads, `pollAt`, `pollDelay`, `setRoutes`,
  `drawPort`, `udpMaxSizes`), the calls that set the interface, and `syncSockets`;
* `addTcp`, `setTcpOptions`, `takeTcpIcmpError` and `takeAbandoned`, whatever they answer;
* `removeTcp`, `releaseTcp` and `abortTcp` answering `Err`, and `listen`, `connect`, `accept` and `closeTcp` on
  a handle that names no socket, `listen` and `accept` on port 0 (`accept` where its row is CLOSED);
* `accept` answering `Ok none` where its row waits in LISTEN or SYN-RECEIVED, or it has no row and none is free.

NOT PROVED here: every other call and every other answer of these. The polls, the calls on the data of a TCP
socket (TellsTcpSend, TellsTcpRecvConsume, TellsTcpRead) and the calls on a UDP socket have no `TellsCall` in
this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings}

/-- What the call told its caller is true of the records after it, for the step of the model its native
code made (`PublicCall.Saw`). -/
def TellsCall (o : Offsets) (s : Settings) {before after : p.State} (call : PublicCall p before after) : Prop :=
  ∀ {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g : Program} {r : Records}
    {step : Step} {items : List UdpItem},
    StandsWith o s n before m g r → call.Saw m next seen → call.Valid p m next seen →
    PublicReached p after next → StepOf call step → UdpItemsOf (PublicObservation.udps seen) items →
    ∃ told, Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step ∧
      DraftAsPlaced after.sockets told step.call

/-- A call that saw nothing, from the two arms of `Tells` with no call on record. -/
theorem tellsCall_quiet {call : PublicCall p before after}
    (quiet : ∀ {m next : PublicModel p} {seen : List (PublicObservation p)}, call.Saw m next seen → seen = [])
    (placed : ∀ told, DraftAsPlaced after.sockets told (shownBy call))
    (tells : ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records} (step : Step),
      StandsWith o s n before m g r → ∃ told, TellsTcp o s (r.and {}) step [] g told (shownBy call) ∧
        TellsUdp s (r.and {}) step.addressing [] [] g told (shownBy call) ∧
        (onInterface (shownBy call) = true → told = g)) : TellsCall o s call := by
  intro n m next seen g r step items stands saw _ _ shown read
  obtain rfl := quiet saw
  obtain rfl := no_items read rfl
  obtain ⟨told, onTcp, onUdp, same⟩ := tells step stands
  rw [← shown.said] at onTcp onUdp same
  exact ⟨told, ⟨onTcp, onUdp, same⟩, by rw [shown.said]; exact placed told⟩

/-- A call on no socket that shows nothing of TCP, and of UDP at most that datagrams no longer fit, tells nothing of
the sockets. -/
private theorem tellsCall_onInterface {call : PublicCall p before after} (on : onInterface (shownBy call) = true)
    (quiet : before.sockets.udp.udp.send_error = none →
      ∀ {m next : PublicModel p} {seen : List (PublicObservation p)}, call.Saw m next seen → QuietTransports seen) :
    TellsCall o s call := by
  intro n m next seen g r step items stands saw _ _ shown read
  have none_ := quiet stands.unowed saw
  have unfit := none_.udps.items read
  rw [← shown.said] at on
  refine ⟨g, ⟨?_, ?_, fun _ => rfl⟩, ?_⟩ <;> generalize step.call = c at on ⊢ <;> cases c <;>
    first
    | exact nomatch on
    | exact congrArg userCalls none_.tcps
    | exact ⟨unfit.accepted, unfit.udpCalls⟩
    | exact trivial

/-- The calls that call no layer and are on no socket. -/
theorem tellsCall_interface (call : PublicCall p before after) (free : call.layerFree = true)
    (on : onInterface (shownBy call) = true) : TellsCall o s call :=
  tellsCall_onInterface on fun _ saw => (saw.of_free free).1 ▸ .nil

/-- The calls that set the interface. -/
theorem tellsCall_setting (call : PublicCall p before after) (sets : setsInterface (shownBy call) = true) :
    TellsCall o s call :=
  tellsCall_onInterface (by cases call <;> first | rfl | exact nomatch sets) fun _ => quiet_of_saw sets

theorem tellsCall_syncSockets (next : p.Sockets)
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    TellsCall o s (PublicCall.syncSockets (p := p) (before := before) next ran) :=
  tellsCall_onInterface rfl quiet_of_sync

theorem tellsCall_addTcp (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets)
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)) :
    TellsCall o s (PublicCall.addTcp (p := p) (before := before) answer next ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun step stands _ => ?_
  cases answer with
  | Ok h => exact ⟨_, tellsTcp_add_given stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩
  | Err e => exact ⟨_, tellsTcp_add_refused stands.program stands.table ran _ step, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_takeTcpIcmpError (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle)
    (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (answer, next)) :
    TellsCall o s (PublicCall.takeTcpIcmpError (p := p) (before := before) handle minted answer next ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun step stands _ => ?_
  cases answer with
  | Ok told => exact ⟨_, tellsTcp_error_ok stands.program minted ran _ step, ⟨rfl, rfl⟩, nofun⟩
  | Err e => exact ⟨_, tellsTcp_error_refused stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_takeAbandoned (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result U64 sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)) :
    TellsCall o s (PublicCall.takeAbandoned (p := p) (before := before) handle minted answer next ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun step stands _ => ?_
  cases answer with
  | Ok count => exact ⟨_, tellsTcp_abandoned_ok stands.program minted ran _ step, ⟨rfl, rfl⟩, nofun⟩
  | Err e => exact ⟨_, tellsTcp_abandoned_refused stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩

/-- A call on the TCP table is on no socket of UDP and on no interface. -/
private theorem tcpCall_elsewhere {call : PublicCall p before after} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (has : call.TcpCallsOf calls) :
    (∀ (r : Records) (addressing : iface.Addressing) (g told : Program),
      TellsUdp s r addressing [] [] g told (shownBy call)) ∧ onInterface (shownBy call) = false ∧
      ∀ told, DraftAsPlaced after.sockets told (shownBy call) := by
  cases call <;> first | exact has.elim | exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, rfl, fun _ => trivial⟩

/-- A call on the TCP table, from its arm of `TellsTcp` at the host calls it made. A call that made none added
nothing to TCP's record. -/
theorem tellsCall_tcp {call : PublicCall p before after} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (has : call.TcpCallsOf calls)
    (tells : ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records} (steps : List TcpLayerTopJoin.TcpSettleEv)
      (step : Step), StandsWith o s n before m g r → StepOf call step →
      (calls = [] → steps = []) → PublicReached p after (m.tcpRan steps calls) →
      RecordsOf n (m.tcpRan steps calls) (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) →
      ∃ told, TellsTcp o s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) step
        (userCalls (tcpHostEvents calls)) g told (shownBy call)) : TellsCall o s call := by
  intro n m next seen g r step items stands saw valid reached shown read
  obtain ⟨_, steps, has', silent, rfl, rfl⟩ := saw_tcp_step saw has
  obtain rfl := has'.unique has
  obtain rfl := no_items read (udps_tcpRanSeen steps _)
  have records := stands.records.step valid read
  rw [recordsSeen_tcpRanSeen] at records
  obtain ⟨told, onTcp⟩ := tells steps step stands shown silent reached records
  obtain ⟨onUdp, onSocket, placed⟩ := tcpCall_elsewhere (s := s) has
  rw [recordsSeen_tcpRanSeen, Tells, shown.said]
  exact ⟨told, ⟨onTcp, onUdp _ _ g told, by rw [onSocket]; exact nofun⟩, placed told⟩

/-- The records after a call that made no host call are those before it. -/
theorem Records.and_silent (r : Records) {steps : List TcpLayerTopJoin.TcpSettleEv}
    {calls : List (TcpSettleCall × TcpSettleAnswer)} (silent : calls = [] → steps = []) (none_ : calls = []) :
    r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls } = r := by
  rw [silent none_, none_]
  exact Records.and_nothing r

/-- A call that made no host call, from its arm of `TellsTcp` with no call on record. -/
theorem tellsCall_no_call {call : PublicCall p before after} (none_ : call.TcpCallsOf [])
    (tells : ∀ {g : Program} {r : Records} (r' : Records) (step : Step), ProgramOf o s before g r →
      ∃ told, TellsTcp o s r' step [] g told (shownBy call)) : TellsCall o s call :=
  tellsCall_tcp none_ fun _ step stands _ _ _ _ _ => tells _ step stands.program

theorem tellsCall_setTcpOptions (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.tcp.TcpOptions) (answer : core.result.Result Unit sockets.tcp.OptionsError)
    (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
    TellsCall o s (PublicCall.setTcpOptions (p := p) (before := before) handle minted options answer next ran) := by
  obtain ⟨calls, named, -⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
    (opens := fun _ => True) (timed := true) ran
  refine tellsCall_tcp named fun steps step stands _ _ _ _ _ => ?_
  cases answer with
  | Ok done => exact ⟨_, tellsTcp_options_ok stands.program minted ran named _ rfl step⟩
  | Err e =>
    obtain rfl := Library.ok_inj (named.symm.trans (setTcpOptions_refused_no_call (minted := minted) ran))
    exact ⟨_, tellsTcp_options_refused stands.program ran _ step⟩

theorem tellsCall_removeTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    TellsCall o s (PublicCall.removeTcp (p := p) (before := before) handle minted (.Err e) next ran) :=
  tellsCall_no_call (removeTcp_refused_no_call ran) fun r' step program =>
    ⟨_, tellsTcp_remove_refused program ran r' step⟩

theorem tellsCall_releaseTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    TellsCall o s (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Err e) next ran) :=
  tellsCall_no_call (releaseTcp_refused_no_call ran) fun r' step program =>
    ⟨_, tellsTcp_release_refused program ran r' step⟩

theorem tellsCall_abortTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Err e, next)) :
    TellsCall o s (PublicCall.abortTcp (p := p) (before := before) handle minted (.Err e) next ran) :=
  tellsCall_no_call (abortTcp_refused_no_call ran) fun r' step program =>
    ⟨_, tellsTcp_abort_refused program ran r' step⟩

theorem tellsCall_listen_unknown {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64}
    {at_ : sockets.ListenEndpoint} {next : p.TcpTable}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ = ok (.Err .InvalidHandle, next)) :
    TellsCall o s (PublicCall.listen (p := p) (before := before) handle minted at_ _ next ran) :=
  tellsCall_no_call (listen_unknown_no_call row ran) fun r' step program =>
    ⟨_, tellsTcp_listen_unknown program at_ row r' step⟩

theorem tellsCall_listen_port {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {at_ : sockets.ListenEndpoint}
    {next : p.TcpTable}
    {place : Usize} (zero : at_.port = 0#u16)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle at_ = ok (.Err .Unaddressable, next)) :
    TellsCall o s (PublicCall.listen (p := p) (before := before) handle minted at_ _ next ran) :=
  tellsCall_no_call (listen_port_no_call zero row ran) fun r' step _ => ⟨_, tellsTcp_listen_port zero r' step⟩

theorem tellsCall_connect_unknown {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {remote :
    sockets.Endpoint}
    {from_ : sockets.ListenEndpoint} {next : p.TcpTable} {cx : iface.context.Context}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote from_ =
      ok (.Err .InvalidHandle, next, cx)) :
    TellsCall o s (PublicCall.connect (p := p) (before := before) handle minted remote from_ _ next cx ran) :=
  tellsCall_no_call (connect_unknown_no_call row ran) fun r' step program =>
    ⟨_, tellsTcp_connect_unknown program remote from_ row r' step⟩

theorem tellsCall_accept_unknown {handle : sockets.TcpHandle} {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {next : p.Sockets} (held : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .InvalidHandle, next, listener)) :
    TellsCall o s (PublicCall.accept (p := p) (before := before) listener named _ next _ ran) :=
  tellsCall_no_call (accept_unknown_no_call held status ran) fun r' step program =>
    ⟨_, tellsTcp_accept_unknown program held status r' step⟩

theorem tellsCall_accept_port {handle : sockets.TcpHandle} {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {next : p.Sockets} {st : sockets.tcp.TcpStatus} {place : Usize}
    (zero : listener.«local».port = 0#u16) (held : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok st)) (closed : st.state =
    .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets handle = ok true)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .Unaddressable, next, listener)) :
    TellsCall o s (PublicCall.accept (p := p) (before := before) listener named _ next _ ran) :=
  tellsCall_no_call (accept_port_no_call zero held status closed nothing row ran) fun r' step _ =>
    ⟨_, tellsTcp_accept_port zero r' step⟩

theorem tellsCall_accept_full {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {next : p.Sockets} (none_ : listener.row = none)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err (), next))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Ok none, next, { listener with row := none })) :
    TellsCall o s (PublicCall.accept (p := p) (before := before) listener named _ next _ ran) :=
  tellsCall_tcp (accept_full_no_call none_ add ran) fun _ step stands _ _ _ _ =>
    ⟨_, tellsTcp_accept_unarmed_full_ok stands.program stands.table none_ add _ step⟩

theorem tellsCall_accept_pending {handle : sockets.TcpHandle} {listener : sockets.listener.Listening}
    {named : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {st : sockets.tcp.TcpStatus}
    (held : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok st))
    (waits : st.state = .Listen ∨ st.state = .SynReceived)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Ok none, before.sockets, listener)) :
    TellsCall codeOffsets s (PublicCall.accept (p := p) (before := before) listener named _ _ _ ran) :=
  tellsCall_tcp (accept_pending_no_call held status waits ran) fun _ step stands _ silent _ _ =>
    ⟨_, tellsTcp_accept_pending_ok held _ step fun _ _ has => by
      rw [Records.and_silent _ silent rfl]
      exact (handshake_of_status stands (named _ held) has status).1 waits⟩

theorem tellsCall_close_unknown {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {next : p.TcpTable}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Err ()))
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (.Err .InvalidHandle, next)) :
    TellsCall o s (PublicCall.closeTcp (p := p) (before := before) handle minted _ next ran) :=
  tellsCall_no_call (close_unknown_no_call row ran) fun r' step program =>
    ⟨_, tellsTcp_close_unknown program row r' step⟩

#print axioms tellsCall_interface
#print axioms tellsCall_setting
#print axioms tellsCall_syncSockets
#print axioms tellsCall_addTcp
#print axioms tellsCall_takeTcpIcmpError
#print axioms tellsCall_takeAbandoned
#print axioms tellsCall_tcp
#print axioms tellsCall_no_call
#print axioms tellsCall_setTcpOptions
#print axioms tellsCall_removeTcp_refused
#print axioms tellsCall_releaseTcp_refused
#print axioms tellsCall_abortTcp_refused
#print axioms tellsCall_listen_unknown
#print axioms tellsCall_listen_port
#print axioms tellsCall_connect_unknown
#print axioms tellsCall_accept_unknown
#print axioms tellsCall_accept_port
#print axioms tellsCall_accept_full
#print axioms tellsCall_accept_pending
#print axioms tellsCall_close_unknown

end StackAccept
