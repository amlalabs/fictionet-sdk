import StackProofs.Effect.Iface.TurnBack
import StackProofs.Top.Glue.PollNetTraceIpTransport

/-! # A unit that stays inside the host made the one call listed for it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Iface StackEffect.Tx

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {TM UM TE UE B G C O P Q Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr} {s after : ifaceOn! lm im}
  {set set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr} {plan : tx.IpPlan} {went : iface.Went}

/-- The calls listed for a turn inside the host from `s` to `after`, where `emit` writes the transport's octets: none, and
nothing moved; or the packet stood behind its header, IP wrapped it, and took in what it had wrapped. -/
inductive CrossCalls {Host : Type} (emit : Slice U8 → Result (Host × Slice U8)) (s : stackOn! lm im) (plan : tx.IpPlan) :
    iface.Went → stackOn! lm im → List (IpCallAt im) → Prop
  | later {went : iface.Went} (unsent : went = .Full ∨ went = .Nothing) : CrossCalls emit s plan went s []
  | crossed {lent body room packet : Slice U8} {host : Host} {wrapped} {after : stackOn! lm im}
      (wrote : emit lent = ok (host, body))
      (stood : BodyWritten plan lent body room)
      (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem im) s.ip.host s.last_now plan.request room = ok (wrapped, packet))
      (ran : IpNativeCall (.crosses plan.request room packet) s.last_now s.ip after.ip) :
      CrossCalls emit s plan .Sent after [⟨.crosses plan.request room packet, s.last_now, s.ip, after.ip⟩]

theorem CrossCalls.ran {Host : Type} {emit : Slice U8 → Result (Host × Slice U8)} {s after : stackOn! lm im}
    {calls : List (IpCallAt im)} (made : CrossCalls emit s plan went after calls) : IpCallsRan calls s.ip after.ip := by
  cases made with
  | later _ => exact .none _
  | crossed _ _ _ ran => exact .one ran

theorem tcp_crossCalls_ran (run : iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp s set plan = ok
    (went, after, set')) :
    ∃ calls, crossCalls s.stack (tcpWriter tcp set.tcp.host s.stack.last_now) plan
        (tx.Stack.emit_local_tcp_into lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host plan)
        (iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp s set plan) = ok calls ∧
      CrossCalls ((StackHeadlineJoin.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.emit set.tcp.host s.stack.last_now)
        s.stack plan went after.stack calls := by
  have back := TurnBackTcp.of_run run
  rw [run]
  cases back with
  | full => exact ⟨[], by simp only [crossCalls, bind_ok, uncurry_apply_pair], .later (.inl rfl)⟩
  | sent _ _ emitted delivered rest placed =>
    obtain ⟨_, emit, reach, _, octets, stands⟩ := placed
    cases emitted with
    | wrote _ _ emitted wraps _ body given =>
      replace given : localRoom _ _ _ (tcpWriter tcp set.tcp.host s.stack.last_now) = _ := given
      exact ⟨_, by simp only [crossCalls, bind_ok, uncurry_apply_pair, emit, reach, octets, stands, given],
        .crossed emitted body wraps (.crosses wraps ((deliver_local_packet_run delivered).trans rest.run))⟩

theorem udp_crossCalls_ran (run : iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp s set plan = ok
    (went, after, set')) :
    ∃ calls, crossCalls s.stack (udpWriter udp set.udp.udp s.stack.last_now) plan
        (tx.Stack.emit_local_udp_into lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp plan)
        (iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp s set plan) = ok calls ∧
      CrossCalls ((StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit set.udp.udp s.stack.last_now)
        s.stack plan went after.stack calls := by
  have back := TurnBackUdp.of_run run
  rw [run]
  cases back with
  | full => exact ⟨[], by simp only [crossCalls, bind_ok, uncurry_apply_pair], .later (.inl rfl)⟩
  | waits => exact ⟨[], by simp only [crossCalls, bind_ok, uncurry_apply_pair], .later (.inr rfl)⟩
  | sent _ _ emitted delivered rest placed =>
    obtain ⟨_, emit, reach, _, octets, stands⟩ := placed
    cases emitted with
    | wrote _ _ emitted wraps _ body given =>
      replace given : localRoom _ _ _ (udpWriter udp set.udp.udp s.stack.last_now) = _ := given
      exact ⟨_, by simp only [crossCalls, bind_ok, uncurry_apply_pair, emit, reach, octets, stands, given],
        .crossed emitted body wraps (.crosses wraps ((deliver_local_packet_run delivered).trans rest.run))⟩

end StackGlue.Poll
