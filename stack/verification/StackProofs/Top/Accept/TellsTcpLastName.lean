import StackProofs.Top.Accept.TcpRefusedOpen

/-! # `Tells` for `connect` refused after the last name

`last`: TCP's host has given its last name (`generation = U64.MAX`), so it refuses every OPEN (RFC 9293 3.10.1,
"insufficient resources"). `connect` says `InvalidState`, and `NamesUsed` is the reason: the record has as many OPENs with
a name (`NamesCounted.used`).

NOT PROVED: the same refusal while a name is left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r : Records} {handle : sockets.TcpHandle} {calls : List (TcpSettleCall × TcpSettleAnswer)}

variable (last : before.sockets.tcp.host.generation = core.num.U64.MAX)
include last

theorem tellsCall_connect_last (minted : handle.tag ≠ 0#u64) (remote : sockets.Endpoint)
    (from_ : sockets.ListenEndpoint) (next : p.TcpTable) (cx' : iface.context.Context)
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx remote from_ =
      ok (.Err .InvalidState, next, cx')) :
    TellsCall o s (PublicCall.connect (p := p) (before := before) handle minted remote from_
      (.Err .InvalidState) next cx' ran) := by
  have calls_ mtu device := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    p.storage.tcpLayer.rows device (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ _ rfl
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu stands.reached.lower.deviceMtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_connect_err_calls p.storage.tcpEntries ran named
  exact ⟨g, stands.around_of_refused minted made unopened, rfl,
    .names ((stands.counted.used stands.reached stands.records last).and _)⟩

#print axioms tellsCall_connect_last

end StackAccept
