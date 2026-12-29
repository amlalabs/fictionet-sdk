import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.AcceptHandshake
import StackProofs.Top.Accept.ActiveEndsRefused
import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Accept.TcpFreshRow
import StackProofs.Top.Accept.TcpOpened
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.UdpSourceChosen
import StackProofs.Top.Glue.PollTcpTableRanAccept
import StackProofs.Top.Glue.PollTcpTableRanConnectEntries

/-! # `Tells` for `listen`, `connect` and `accept` answering `Ok`

`tellsCall_listen_ok`, `tellsCall_connect_ok`, and `tellsCall_accept_none` for `accept` answering `Ok none`, whichever way
it went. One that handed a stream over is in `TellsTcpAcceptHandover`.

The three refused by TCP are in `TellsTcpListenRefused` and `TellsTcpConnectRefused`. -/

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
  refine tellsCall_tcp named @fun _ m _ _ _ _ stands _ _ _ _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨held, call, nm, once, listens, runs⟩ := stands.opens_listening made stands.program.tcpTable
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
      (by rw [context])
  refine ⟨_, held, _, nm, source, port, once, ?_, ?_, ⟨slot, rfl⟩, rfl, runs⟩ <;> rw [addressing]
  · exact connectsTo_of_active_ends ends
      (fun picked => holdsNow_of_ipHas stands.reached (ipHas_of_picked stands.reached (source_for_iff.mp picked)))
      (fun is => (chosen is).elim (fun ⟨_, drew⟩ => draw_port_ne_zero drew) fun ⟨_, next⟩ => next_ephemeral_ne_zero next) fixed
  · exact notBroadcast_of_active_ends ends

/-- The row `accept` took for the listener, or that it has none. -/
theorem StandsWith.next_row {listener : sockets.listener.Listening} {fresh : Option sockets.TcpHandle} {last : p.Sockets}
    {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop}
    (stands : StandsWith o s n before m g r) (usable : ListenerUsable listener)
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options fresh last)
    (named : tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls last.tcp)
    (steps : List TcpLayerTopJoin.TcpSettleEv) :
    ∃ told, NextRow (userCalls (tcpHostEvents calls)) g told s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      listener { listener with row := fresh } := by
  rcases stands.fresh_run usable arm with ⟨rfl, none_, -, -, -, why⟩ | ⟨_, _, _, _, rfl, rfl, left, add, set, listen⟩
  · cases Library.ok_inj (none_.symm.trans named)
    exact ⟨g, .inl ⟨rfl, List.forall_mem_nil _, rfl, why.imp_right (·.and _)⟩⟩
  · obtain ⟨minted, new, apart, unnamed, -, live, -, table⟩ := fresh_row stands.program stands.reached.tcpLive stands.holds add set
    have numbered := (stands.reached.tcpLive.ran (public_tcp_add_calls add).ran).numbered_set_options
      (stands.reached.tcpLive.numbered_add_tcp stands.table.toTcpRowsNumbered add) set
    obtain ⟨-, call, nm, once, listens, runs⟩ := stands.opens_listening made table
      live numbered.named minted listen
      (fresh_row_calls stands.program stands.reached.tcpLive stands.holds left add set named)
    refine ⟨_, .inr ⟨_, rfl, new, apart, call, nm, ?_, listens, rfl, ?_⟩⟩
    · simpa [Program.withoutTcp, put, unnamed] using once
    · simpa [Program.opened, put, Records.and] using runs

/-- `accept` answering `Ok none`, whichever way it went. -/
theorem tellsCall_accept_none (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (.Ok none, next, kept)) :
    TellsCall codeOffsets s
      (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran) := by
  have calls_ mtu := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := mtu)
    p.storage.tcpLayer.rows ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m g _ steps _ stands _ silent _ _ => ?_
  obtain ⟨_, again, made, -⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  cases accept_run ran with
  | unarmed row arm usable =>
    obtain ⟨told, next⟩ := stands.next_row usable arm
      (by simpa only [tcpAcceptCalls, usable.1, usable.2, or_self, ↓reduceIte, row] using named) made steps
    exact ⟨told, rfl, rfl, by rw [row]; exact next⟩
  | @pending h _ row status waits =>
    obtain rfl : [] = calls := (accept_pending_no_call (named := minted) row status waits ran).unique (by exact named)
    refine ⟨g, rfl, rfl, ?_⟩
    rw [row, Records.and_silent _ silent rfl]
    exact ⟨rfl, .inl ⟨rfl, rfl, fun _ _ has => stands.handshake_waits (minted h row) has status waits⟩⟩
  | @relisten h _ _ row status closed nothing listen usable =>
    obtain ⟨-, call, nm, once, listens, runs⟩ := stands.opens_listening made stands.program.tcpTable
      stands.reached.tcpLive stands.table.named (minted h row) listen
      ((tcpAcceptCalls_relisten row status closed nothing usable).symm.trans named)
    refine ⟨g.opened h nm (some listener.«local»), rfl, rfl, ?_⟩
    rw [row]
    exact ⟨rfl, .inr ⟨call, nm, once, listens, rfl, runs⟩⟩

#print axioms tellsCall_listen_ok
#print axioms tellsCall_connect_ok
#print axioms tellsCall_accept_none

end StackAccept
