import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.ActiveEndsRefused
import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Accept.TcpOpened
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.UdpSourceChosen
import StackProofs.Top.Glue.PollTcpTableRanConnectEntries

/-! # `Tells` for `listen` and `connect` answering `Ok`

Those that TCP refused are in `TellsTcpListenRefused` and `TellsTcpConnectRefused`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r : Records}

theorem tellsCall_listen_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (.Ok (), next)) :
    TellsCall o s (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Ok ()) next ran) := by
  rw [StackEffect.tcp_view_listen] at ran
  have calls_ mtu := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m _ _ _ _ stands _ _ _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨held, call, nm, once, listens, runs⟩ := stands.opens_listening (early := []) made.grew stands.program.tcpTable
    stands.reached.tcpLive stands.table.named minted ran named
  exact ⟨_, held, call, nm, once, listens, rfl, runs⟩

theorem tellsCall_connect_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint)
    (next : p.TcpTable) (cx' : p.Iface)
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState
      remote from_ = ok (.Ok (), next, cx')) :
    TellsCall o s (PublicCall.connect (p := p) (before := before) handle minted remote from_ (.Ok ()) next cx' ran) := by
  rw [StackEffect.tcp_view_connect] at ran
  have calls_ mtu device := public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    p.storage.tcpLayer.rows device (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ _ rfl
  refine tellsCall_tcp named @fun _ m _ _ _ step stands shown _ _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu stands.reached.lower.deviceMtu
  cases Library.ok_inj (named.symm.trans again)
  have table := stands.program.tcpTable
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨context, -, -, -, -, slot, nm, source, drawn, port, _, pre, post, row, -, ends, fixed, chosen, -, -, -, -, split,
    first, -, gave⟩ := public_tcp_connect_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨held, once, runs⟩ := stands.opens_once (early := []) made.grew table stands.reached.tcpLive stands.table.named made minted row read
    split rfl (fun c mem => tcpUnopened_iff.mpr ((first c mem).imp_right (.imp_left fun ⟨_, e, is⟩ => ⟨_, e, rfl, is⟩))) gave
  have addressing : step.addressing = before.ifaceState.cx.addressing :=
    (Library.ok_inj ((public_context_reads _).addressing.symm.trans shown.addressing)).symm.trans
      (by rw [context])
  have away : ¬ NoRemote remote.address := fun no =>
    Bool.false_ne_true (Library.ok_inj ((StackEffect.active_ends_passed ends).2.1.symm.trans (bad_remote_iff.mpr no)))
  refine ⟨_, held, _, nm, source, port, once, ?_, away, ?_, ⟨slot, rfl⟩, rfl, runs⟩ <;> rw [addressing]
  · exact connectsTo_of_active_ends ends
      (fun picked => holdsNow_of_ipHas stands.reached (ipHas_of_picked stands.reached (source_for_iff.mp picked)))
      (fun is => (chosen is).elim (fun ⟨_, drew⟩ => draw_port_ne_zero drew) fun ⟨_, next⟩ => next_ephemeral_ne_zero next) fixed
  · exact notBroadcast_of_active_ends ends

#print axioms tellsCall_listen_ok
#print axioms tellsCall_connect_ok

end StackAccept
