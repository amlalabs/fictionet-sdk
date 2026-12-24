import StackProofs.Top.Accept.TcpOpened
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Glue.PollTcpTableRanAccept

/-! # `Tells` for `listen`, `connect` and `accept` refused after the last name

`last`: TCP's host has given its last name (`generation = U64.MAX`), so it refuses every OPEN (RFC 9293 3.10.1,
"insufficient resources"). The three calls say `InvalidState`, and `NamesUsed` is the reason: the record has as many
OPENs with a name (`NamesCounted.used`). `accept` is here with a CLOSED row that it listens on again.

NOT PROVED: the same refusals while a name is left. A CLOSED row is then refused for a reset that has no place
(`NoRoomForReset`), and no fact of the TCP layer says that the ring of resets has the places of the settings
(`memory.Config.resets`). A row with a connection needs its reading on record (`StillOpen`).

NOT PROVED: `accept` whose fresh row was refused, #1459. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r : Records} {handle : sockets.TcpHandle} {calls : List (TcpSettleCall × TcpSettleAnswer)}

/-- A refused open made OPENs that were refused, and an ABORT of the connection the handle had. -/
theorem StandsWith.around_of_refused {opens : Usize → Prop} {timed : Bool} {next : p.TcpTable}
    (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls next)
    (unopened : ∀ c ∈ calls, ∃ slot, sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot) ∧
      TcpUnopened (opensCall · = true) slot c) :
    ∀ c ∈ userCalls (tcpHostEvents calls), AroundOpen (g.nm handle) none c := by
  cases calls with
  | nil => exact List.forall_mem_nil _
  | cons first rest =>
    obtain ⟨slot, row, -⟩ := unopened first (.head _)
    have here : ∀ c ∈ first :: rest, TcpUnopened (opensCall · = true) slot c := fun c mem => by
      obtain ⟨_, again, is⟩ := unopened c mem
      cases Library.ok_inj (row.symm.trans again)
      exact is
    exact around_of_unopened here fun number taken => stands.program.tcpTable.abort_taken stands.reached.tcpLive
      stands.table.named minted row rfl (post := []) ((List.append_nil (first :: rest)).symm ▸ made)
      (fun c mem => (here c mem).numbers) taken

variable (last : before.sockets.tcp.host.generation = core.num.U64.MAX)
include last

theorem tellsCall_listen_last (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint =
      ok (.Err .InvalidState, next)) :
    TellsCall o s
      (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Err .InvalidState) next ran) := by
  have calls_ mtu := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    (timed := true) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries ran named
  exact ⟨g, stands.around_of_refused minted made unopened,
    .names ((stands.counted.used stands.reached stands.records last).and _), rfl⟩

theorem tellsCall_connect_last (minted : handle.tag ≠ 0#u64) (remote : sockets.Endpoint)
    (from_ : sockets.ListenEndpoint) (next : p.TcpTable) (cx' : iface.context.Context)
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote from_ =
      ok (.Err .InvalidState, next, cx')) :
    TellsCall o s (PublicCall.connect (p := p) (before := before) handle minted remote from_
      (.Err .InvalidState) next cx' ran) := by
  have calls_ mtu device := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    (timed := true) p.storage.tcpLayer.rows device (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ _ rfl
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu stands.reached.lower.deviceMtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_connect_err_calls p.storage.tcpEntries ran named
  exact ⟨g, stands.around_of_refused minted made unopened, rfl,
    .names ((stands.counted.used stands.reached stands.records last).and _)⟩

/-- `accept` whose CLOSED row had nothing to hand over, and `listen` on it was refused. -/
theorem tellsCall_accept_relisten_last {listener : sockets.listener.Listening}
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) {st : sockets.tcp.TcpStatus} {ts : p.TcpTable}
    (row : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok st)) (closed : st.state = .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets handle = ok true)
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle listener.«local» =
      ok (.Err .InvalidState, ts))
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .InvalidState, { before.sockets with tcp := ts }, listener)) :
    TellsCall o s (PublicCall.accept (p := p) (before := before) listener minted (.Err .InvalidState) _ _ ran) := by
  have calls_ mtu := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := mtu) (timed := true)
    p.storage.tcpLayer.rows ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ _ _ => ?_
  obtain ⟨_, again, made, -⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries listen
    ((tcpAcceptCalls_relisten row status closed nothing).symm.trans named)
  refine ⟨g, ?_, rfl, rfl, .names ((stands.counted.used stands.reached stands.records last).and _)⟩
  rw [row]
  exact stands.around_of_refused (minted handle row) made unopened

#print axioms tellsCall_listen_last
#print axioms tellsCall_connect_last
#print axioms tellsCall_accept_relisten_last

end StackAccept
