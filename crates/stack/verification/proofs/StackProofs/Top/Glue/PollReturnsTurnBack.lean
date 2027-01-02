import FictionetStack.Groups.iface_egress_InterfaceOf_turn_back_tcp
import FictionetStack.Groups.iface_egress_InterfaceOf_turn_back_udp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Top.Glue.PollReturnsInsideSend
import StackProofs.Top.Glue.PollReturnsUnitSends
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload
import StackProofs.Top.Glue.TransportProtocolNumbers
import UdpLayer.Top.SentUnit

/-! # A transport's packet to the host itself is written and taken in, and that returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {before : p.State}

/-- What TCP plans in `i` for the host itself is taken in. -/
structure TcpTurnsBack (i : p.Iface) (set : p.Sockets) : Prop where
  ip : ∀ {plan s host}, tx.Stack.prepare_tcp_ip p.link.mem p.ip.mem p.tcp.fictionet_layer_tcpmemoryMemoryInst i.stack set.tcp.host =
      ok (.Local plan, s, host) →
    ∃ r, iface.egress.InterfaceOf.turn_back_tcp p.link.mem p.ip.mem p.tcp p.udp { i with stack := s }
        { set with tcp := { set.tcp with host } } plan = ok r
  eth : ∀ {plan s host}, tx.Stack.prepare_tcp_eth p.link.mem p.ip.mem p.tcp.fictionet_layer_tcpmemoryMemoryInst i.stack set.tcp.host
      =
      ok (.Local plan, s, host) →
    ∃ r, iface.egress.InterfaceOf.turn_back_tcp p.link.mem p.ip.mem p.tcp p.udp { i with stack := s }
        { set with tcp := { set.tcp with host } } plan = ok r

/-- What UDP plans in `i` for the host itself is taken in. -/
structure UdpTurnsBack (i : p.Iface) (set : p.Sockets) : Prop where
  ip : ∀ {plan s udp}, tx.Stack.prepare_udp_ip p.link.mem p.ip.mem p.udp.fictionet_layer_udpmemoryMemoryInst i.stack set.udp.udp =
      ok (.Local plan, s, udp) →
    ∃ r, iface.egress.InterfaceOf.turn_back_udp p.link.mem p.ip.mem p.tcp p.udp { i with stack := s }
        { set with udp := { set.udp with udp } } plan = ok r
  eth : ∀ {plan s udp}, tx.Stack.prepare_udp_eth p.link.mem p.ip.mem p.udp.fictionet_layer_udpmemoryMemoryInst i.stack set.udp.udp =
      ok (.Local plan, s, udp) →
    ∃ r, iface.egress.InterfaceOf.turn_back_udp p.link.mem p.ip.mem p.tcp p.udp { i with stack := s }
        { set with udp := { set.udp with udp } } plan = ok r

/-- What a turn begins with: its clock is in range, and IP and Link are on the record at it. -/
private structure TurnStart (m : PublicModel p) (s : stackOn! p.link p.ip) : Prop where
  within : callNow s.last_now = s.last_now
  ready : IpTurnReadyAt s.last_now s.ip
  linked : LinkedRecords m.linkEvents m.ipEvents
  link : ∃ l, m.base.link.Rel₁ s.link l m.linkEvents
  since : PublicIpTimed m s.last_now s.ip []
  owes : ∃ owed, IpLayerQueue.Owes (ipMem p.ip) s.ip.host.icmp owed

private theorem PublicReached.turn (reached : PublicReached p before m) (ready : PublicTurnReady p before m) :
    TurnStart m (unlimitedStack before.ifaceState.stack) :=
  have ⟨_, within, _⟩ := callTime_eq_val_of_le_max_instant reached.lower.maxTime
  have ⟨_, _, _, _, _, _, at_⟩ := PublicPollAt.ip_at reached
  ⟨within, ready.turn, reached.crossed.lower.linked, ⟨_, ready.lower.link⟩, .start ⟨⟨ready.lower.ip, .refl⟩, rfl⟩, _, at_.inv.owed⟩

private theorem turn_counts {turns : U8} (room : ¬ turns ≥ iface.egress.LOCAL_TURN_LIMIT) : ∃ next, turns + 1#u8 = ok next := by
  have most : iface.egress.LOCAL_TURN_LIMIT.val = 64 := by simp [iface.egress.LOCAL_TURN_LIMIT]
  obtain ⟨next, count, -⟩ := Library.ok_of_spec (U8.add_spec (x := turns) (y := 1#u8) (by scalar_tac))
  exact ⟨next, count⟩

private theorem tcp_stays_returns (reached : PublicReached p before m) (synced : PublicSynced p before m) {i : p.Iface}
    (start : TurnStart m i.stack) {unit hd next} {total : Usize}
    (offered : (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare before.sockets.tcp.host i.stack.last_now =
      ok (some unit, next))
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) i.stack.ip unit.requested = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem i.stack unit.requested.destination = ok true)
        (sum : hd.len + unit.len = ok total) (turn : layer.Turn) :
    ∃ r, iface.egress.InterfaceOf.turn_back_tcp p.link.mem p.ip.mem p.tcp p.udp { i with stack := { i.stack with turn } }
      { before.sockets with tcp := { before.sockets.tcp with host := next } } ⟨hd.len, total, unit.requested⟩ = ok r := by
  obtain ⟨payload, protocol, bare⟩ := tcp_unit_request offered
  have payload := length_min payload
  have not4 : unit.requested.protocol.val ≠ 1 := by rw [protocol, tcp_protocol_number]; decide
  have not6 : unit.requested.protocol.val ≠ 58 := by rw [protocol, tcp_protocol_number]; decide
  obtain ⟨_, _, run, sends⟩ := reached.tcp_prepares synced i.stack.last_now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (offered.symm.trans run)
  obtain ⟨place, stop, room⟩ := inside_room (turn := turn) rfl start.within start.ready header home not4 not6 (fun _ => bare) payload sum
      start.since
  obtain ⟨wrote, after, emit⟩ := emit_local_tcp_returns room (sends _ rfl).emit
  unfold iface.egress.InterfaceOf.turn_back_tcp
  split
  · exact ⟨_, rfl⟩
  rename_i few
  obtain ⟨turns, count⟩ := turn_counts few
  obtain ⟨no, -⟩ | ⟨_, _, _, is, reach, stands, wrote⟩ := StackEffect.Tx.EmitLocalTcp.of_run emit
  · cases no
  cases is
  cases wrote with
  | wrote _ _ emitted wraps written stood =>
    have long := tcp_emit_length emitted
    obtain ⟨_, gave, -⟩ := publicTcp_gave (mid := { before.sockets with tcp := { before.sockets.tcp with host := after } })
      reached.tcp synced (PublicPollAt.udpSince reached) rfl offered (inside_out_length stood long sum) emitted
    obtain ⟨⟨_, _⟩, back⟩ := deliver_local_scratch_returns (public_udp_lawful_since p) start.linked
      (links := fun l h => l = i.stack.link ∧ h = []) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact ⟨_, start.link⟩) rfl
          start.within
      start.ready header home not4 not6 (fun _ => bare) payload sum long stood wraps written gave ⟨rfl, rfl⟩ start.since reach stands
    exact ⟨_, by
      rw [emit, bind_ok]
      simp only [uncurry_apply_pair]
      rw [count, bind_ok, back, bind_ok, uncurry_apply_pair]⟩

private theorem udp_stays_returns (reached : PublicReached p before m) (synced : PublicSynced p before m) {i : p.Iface}
    (start : TurnStart m i.stack) {unit hd next} {total : Usize}
    (offered : (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare before.sockets.udp.udp i.stack.last_now =
      ok (some unit, next))
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) i.stack.ip unit.requested = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem i.stack unit.requested.destination = ok true)
        (sum : hd.len + unit.len = ok total) (turn : layer.Turn) :
    ∃ r, iface.egress.InterfaceOf.turn_back_udp p.link.mem p.ip.mem p.tcp p.udp { i with stack := { i.stack with turn } }
      { before.sockets with udp := { before.sockets.udp with udp := next } } ⟨hd.len, total, unit.requested⟩ = ok r := by
  have payload := UdpLayerTop.udp_prepare_payload offered
  have protocol := (UdpLayerTop.udp_prepare_receiver_limit_none _ _ _ _ _ offered).2
  have not4 : unit.requested.protocol.val ≠ 1 := by rw [protocol]; decide
  have not6 : unit.requested.protocol.val ≠ 58 := by rw [protocol]; decide
  have bare (other : unit.requested.protocol.val ≠ 17) : unit.requested.options.len = 0#u8 := absurd (by rw [protocol]; decide) other
  obtain ⟨_, _, run, sends⟩ := reached.udp_prepares i.stack.last_now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (offered.symm.trans run)
  obtain ⟨place, stop, room⟩ := inside_room (turn := turn) rfl start.within start.ready header home not4 not6 bare payload sum
      start.since
  obtain ⟨wrote, after, emit⟩ := emit_local_udp_returns room (sends _ rfl).emit
  obtain ⟨_, owes⟩ := start.owes
  obtain ⟨pressed, asked⟩ := pressed_runs (lm := p.link) (s := { i.stack with turn }) owes
  unfold iface.egress.InterfaceOf.turn_back_udp
  split
  · exact ⟨_, rfl⟩
  rename_i few
  rw [asked, Std.bind_ok]
  cases pressed with
  | true => exact ⟨_, rfl⟩
  | false =>
  obtain ⟨turns, count⟩ := turn_counts few
  obtain ⟨no, -⟩ | ⟨_, _, _, is, reach, stands, wrote⟩ := StackEffect.Tx.EmitLocalUdp.of_run emit
  · cases no
  cases is
  cases wrote with
  | wrote _ _ emitted wraps written stood =>
    have long := UdpLayerTop.udp_emit_length emitted
    obtain ⟨_, _, _, _, _, gave, -⟩ := publicUdp_gave (host := tcpAtMtu before.sockets.tcp.host m.base.mtu)
        (public_udp_lawful_since p)
        reached
      (mid := { before.sockets with udp := { before.sockets.udp with udp := after } }) (reached.tcp.since synced _) offered
      (inside_out_length stood long sum) emitted
    obtain ⟨⟨_, _⟩, back⟩ := deliver_local_scratch_returns (public_udp_lawful_since p) start.linked
      (links := fun l h => l = i.stack.link ∧ h = []) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact ⟨_, start.link⟩) rfl
          start.within
      start.ready header home not4 not6 bare payload sum long stood wraps written gave ⟨rfl, rfl⟩ start.since reach stands
    exact ⟨_, by
      rw [ite_eq_right Bool.false_ne_true, emit, bind_ok]
      simp only [uncurry_apply_pair]
      rw [count, bind_ok, back, bind_ok, uncurry_apply_pair]⟩

theorem tcp_turns_back (reached : PublicReached p before m) (synced : PublicSynced p before m)
    (ready : PublicTurnReady p before m) :
    TcpTurnsBack { before.ifaceState with stack := unlimitedStack before.ifaceState.stack } before.sockets where
  ip run := by
    cases StackEffect.Tx.PrepareTcpIp.of_run run with
    | inside offered found size =>
      cases found with
      | stays header home =>
        exact tcp_stays_returns reached synced (i := { before.ifaceState with stack := unlimitedStack before.ifaceState.stack })
          (reached.turn ready) offered header home size _
  eth run := by
    cases StackEffect.Tx.PrepareTcpEth.of_run run with
    | inside offered found size =>
      cases found with
      | stays header home =>
        exact tcp_stays_returns reached synced (i := { before.ifaceState with stack := unlimitedStack before.ifaceState.stack })
          (reached.turn ready) offered header home size _

theorem udp_turns_back (reached : PublicReached p before m) (synced : PublicSynced p before m)
    (ready : PublicTurnReady p before m) :
    UdpTurnsBack { before.ifaceState with stack := unlimitedStack before.ifaceState.stack } before.sockets where
  ip run := by
    cases StackEffect.Tx.PrepareUdpIp.of_run run with
    | inside offered found size =>
      cases found with
      | stays header home =>
        exact udp_stays_returns reached synced (i := { before.ifaceState with stack := unlimitedStack before.ifaceState.stack })
          (reached.turn ready) offered header home size _
  eth run := by
    cases StackEffect.Tx.PrepareUdpEth.of_run run with
    | inside offered found size =>
      cases found with
      | stays header home =>
        exact udp_stays_returns reached synced (i := { before.ifaceState with stack := unlimitedStack before.ifaceState.stack })
          (reached.turn ready) offered header home size _

#print axioms tcp_turns_back
#print axioms udp_turns_back

end StackGlue.Poll
