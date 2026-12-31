import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpConnectRefused
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Accept.TcpRefusedOpen

/-! # `Tells` for `connect` whose active OPEN the host refused

It says `InvalidState` (`tcp_connect_refused`), and the reason is on record (RFC 9293 3.10.1): every port `connect` could
open from is in use to that remote, or the socket has no memory, or no name is left, or the resets that leave before its SYN have no place. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {handle : sockets.TcpHandle}

/-- The two sockets of ends in use have a connection between them, or a SYN,ACK with a cookie waits between them. -/
theorem taken_of_endsInUse {r : Records} {set : p.TcpTable} {place : Usize} {source : addresses.Address}
    {remote : addresses.Endpoint} {port : U16} {net : fictionet_proto_tcp.segment.Network}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu set.host s.mtu) r.tcpLog r.tcpEvents)
    (one : fictionet_layer_tcp.network_of source remote.address = ok (some net))
    (used : TcpTop.EndsInUse p.storage.tcpLayer set.host place ⟨net, port, remote.port⟩) :
    EndsTaken codeOffsets s r remote port ∨ CookieWaits r remote port := by
  rcases used with taken | queued
  · obtain ⟨nm, live⟩ := TcpTop.taken_live rel one taken
    exact .inl ⟨nm, connectionNow_of_log (live.mono fun _ _ ⟨live, unaborted, here, there⟩ =>
      ⟨live, unaborted, pairTo_of_sockets here there⟩)⟩
  · obtain ⟨st, state, r, inside, syn, pair⟩ :=
      TcpTop.CookieQueued.on_record (s := tcpAtMtu set.host s.mtu) queued rel
    exact .inr ⟨st, state, r, inside, syn, pair ▸ pairTo_of_ends one⟩

theorem tellsCall_connect_refused {minted : handle.tag ≠ 0#u64} {remote : addresses.Endpoint}
    {from_ : sockets.ListenEndpoint} {next : p.TcpTable} {cx : p.Iface} {place : Usize}
    {state : sockets.tcp.State} {source : addresses.Address} {drawn : Bool} {e : sockets.tcp.ConnectError}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (read : sockets.tcp.TcpSockets.state_at p.tcp before.sockets.tcp place = ok state)
    (opens : StackEffect.tcpConnectFrom state = true)
    (chosen : sockets.tcp_calls.active_ends p.link.mem p.ip.mem before.ifaceState.cx before.ifaceState.stack remote from_ = ok (.Ok (source, drawn)))
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState remote from_ =
      ok (.Err e, next, cx)) :
    TellsCall codeOffsets s (PublicCall.connect (p := p) (before := before) handle minted remote from_ _ next cx ran) := by
  rw [StackEffect.tcp_view_connect] at ran
  have calls_ mtu device := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    p.storage.tcpLayer.rows device (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ _ rfl
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ _ reached _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu stands.reached.lower.deviceMtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_connect_err_calls p.storage.tcpEntries ran named
  refine ⟨g, stands.around_of_refused minted made unopened, rfl, ?_⟩
  have rel₀ := tcpRel_of_reached stands.reached stands.records stands.holds
  have rel := rel_ran stands.records stands.holds reached
  obtain ⟨held, seen, owner⟩ := stands.row_at minted row
  have seat := TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer (related_counted rel₀) seen
  have owned : held.orphaned = false := owner.elim (·.2.owned) (·.2.2)
  obtain ⟨rfl, drew, cause⟩ := tcp_connect_refused (nm := ⟨place, held.generation⟩)
    (stands.reached.lower.deviceMtu.trans stands.holds.mtu.symm) rel₀ row ⟨rfl, held, seat, rfl, owned, rfl⟩ read opens
    chosen ran
  simp only [drew, decide_eq_true_eq] at cause
  rcases cause with bare | last | ⟨_, one, used | ⟨port, asked, stuck⟩⟩
  · exact (stands.has_memory minted row owner made (tcp_connect_bring_none p.storage.tcpEntries ran named) bare).elim
  · exact .names ((stands.counted.used stands.reached stands.records last).and _)
  · exact .ends fun port asked => taken_of_endsInUse rel one (used port asked)
  · exact .resets port asked (noRoomForResets_of_held rel owner one stuck)

#print axioms taken_of_endsInUse
#print axioms tellsCall_connect_refused

end StackAccept
