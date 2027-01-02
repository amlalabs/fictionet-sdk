import StackProofs.Effect.Tx.EmitLocal
import StackProofs.Effect.Tx.InsideRun
import FictionetStack.Groups.iface_egress_InterfaceOf_turn_back_tcp
import FictionetStack.Groups.iface_egress_InterfaceOf_turn_back_udp

/-! # `turn_back_tcp`, `turn_back_udp`: a transport's packet to the host itself is taken in -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx

set_option autoImplicit false

namespace StackEffect.Iface

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

/-- A step took a packet of the host in. A poll does so only so many times. -/
structure InsideTurn (went : iface.Went) (before after : ifaceOn! lm im) : Prop where
  sent : went = .Sent
  room : before.local_turns < iface.egress.LOCAL_TURN_LIMIT
  counted : after.local_turns.val = before.local_turns.val + 1

/-- What `turn_back_tcp` does with a planned packet to the host itself: nothing when the poll has taken in as many as it
may, or the packet has no room; or it is written, IP takes in that very packet and the sockets what IP hands up, and
then the messages IP owes the host itself for it. -/
inductive TurnBackTcp (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) : iface.Went → ifaceOn! lm im →
    sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses → Prop
  | full (spent : iface.egress.LOCAL_TURN_LIMIT ≤ self.local_turns ∨
        tx.Stack.emit_local_tcp_into lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst self.stack set.tcp.host plan =
          ok (none, self.stack, set.tcp.host)) :
      TurnBackTcp tcp udp self set plan .Full self set
  | sent {start : Usize} {packet : Slice U8} {turns : U8} {wrote : stackOn! lm im} {ip : StackEffect.StackIp im} {host after heard set'}
      (room : self.local_turns < iface.egress.LOCAL_TURN_LIMIT) (count : self.local_turns + 1#u8 = ok turns)
      (emitted : EmitLocalTcp tcp.fictionet_layer_tcpmemoryMemoryInst self.stack set.tcp.host plan (some (start, packet)) wrote host)
      (delivered : tx.deliver_local_packet (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) im.mem wrote.ip.host
        { set with tcp := { set.tcp with host := host } } wrote.last_now packet = ok (after, heard))
      (rest : Drained (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) wrote after.icmp.count.val
        ({ wrote.ip with host := after }, heard) (ip, set'))
      (placed : ∃ stop, tx.Stack.emit_local_tcp_into lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst self.stack
          set.tcp.host plan =
        ok (some start, wrote, host) ∧ start + plan.total = ok stop ∧ Stands wrote start stop packet) :
      TurnBackTcp tcp udp self set plan .Sent
        { self with local_turns := turns, stack := { wrote with ip := ip } } set'

theorem TurnBackTcp.of_run {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses} {self self' : ifaceOn! lm im}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses} {plan : tx.IpPlan}
    {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp self set plan = ok (went, self', set')) :
    TurnBackTcp tcp udp self set plan went self' set' := by
  unfold iface.egress.InterfaceOf.turn_back_tcp at run
  split at run
  · rename_i spent; cases Library.ok_inj run; exact .full (.inl spent)
  rename_i room
  obtain ⟨⟨place, wrote, host⟩, emit, run⟩ := Library.bind_ok_inv run
  rcases EmitLocalTcp.of_run emit with ⟨rfl, emitted⟩ | ⟨_, _, _, rfl, reach, stands, emitted⟩
  · cases emitted; cases Library.ok_inj run; exact .full (.inr emit)
  · obtain ⟨_, count, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, deliver, run⟩ := Library.bind_ok_inv run
    obtain ⟨same, _, _, delivered, rest⟩ := deliver_local_scratch_run reach stands deliver
    cases Library.ok_inj run
    rw [same]
    exact .sent (Nat.lt_of_not_le room) count emitted delivered rest ⟨_, emit, reach, stands⟩

/-- What every call of the host keeps of IP, a segment that is taken in keeps. -/
theorem TurnBackTcp.keeps_ip {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses} {self self' : ifaceOn! lm im}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses} {plan : tx.IpPlan}
    {went : iface.Went} {Kept : StackEffect.StackIp im → Prop} (back : TurnBackTcp tcp udp self set plan went self' set')
    (inside : ∀ {ip : StackEffect.StackIp im} {host memory},
      IpLayerTop.LocalCall (ipMem im) self.stack.last_now ip.host host → Kept ip →
      Kept { ip with host := host, reasm := { ip.reasm with memory := memory } })
    (holds : Kept self.stack.ip) : Kept self'.stack.ip := by
  cases back with
  | full => exact holds
  | sent _ _ emitted delivered rest =>
    cases emitted with
    | wrote _ _ _ wraps =>
      exact InsideRun.keeps_ip inside ((deliver_local_packet_run delivered).trans rest.run)
        (inside (.wraps (IpLayerTop.wrap_of_inside wraps)) holds)

private theorem turn_counted {before after : U8} (count : before + 1#u8 = ok after) : after.val = before.val + 1 := by
  have more := UScalar.add_equiv before 1#u8
  rw [count] at more
  exact more.2.1

/-- A segment that is taken in leaves the interface but for IP and the turns. -/
theorem TurnBackTcp.beside {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {self self' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {plan : tx.IpPlan} {went : iface.Went} (back : TurnBackTcp tcp udp self set plan went self' set') :
    ∃ local_turns ip turn, self' = { self with local_turns, stack := { self.stack with ip, turn } } := by
  cases back with
  | full => exact ⟨_, _, _, rfl⟩
  | sent _ _ emitted => cases emitted; exact ⟨_, _, _, rfl⟩

/-- A segment that is taken in uses up one of the poll's turns, and the clock stands. -/
theorem TurnBackTcp.counts {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {self self' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {plan : tx.IpPlan} {went : iface.Went} (back : TurnBackTcp tcp udp self set plan went self' set') :
    went = .Full ∧ self' = self ∧ set' = set ∨
      InsideTurn went self self' ∧ self'.stack.last_now = self.stack.last_now := by
  cases back with
  | full => exact .inl ⟨rfl, rfl, rfl⟩
  | sent room count emitted =>
    cases emitted
    exact .inr ⟨⟨rfl, room, turn_counted count⟩, rfl⟩

/-- What `turn_back_udp` does with a planned packet to the host itself: nothing when the poll has taken in as many as it
may, or the packet has no room, or an error about it would have no place while IP can send; or it is written, IP takes in that very packet and the sockets what IP hands up, and
then the messages IP owes the host itself for it. -/
inductive TurnBackUdp (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) : iface.Went → ifaceOn! lm im →
    sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses → Prop
  | full (spent : iface.egress.LOCAL_TURN_LIMIT ≤ self.local_turns ∨
        tx.Stack.emit_local_udp_into lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst self.stack set.udp.udp plan =
          ok (none, self.stack, set.udp.udp)) :
      TurnBackUdp tcp udp self set plan .Full self set
  | waits (pressed : tx.Stack.pressed lm.mem im.mem self.stack = ok true) : TurnBackUdp tcp udp self set plan .Nothing self set
  | sent {start : Usize} {packet : Slice U8} {turns : U8} {wrote : stackOn! lm im} {ip : StackEffect.StackIp im} {host after heard set'}
      (room : self.local_turns < iface.egress.LOCAL_TURN_LIMIT) (count : self.local_turns + 1#u8 = ok turns)
      (emitted : EmitLocalUdp udp.fictionet_layer_udpmemoryMemoryInst self.stack set.udp.udp plan (some (start, packet)) wrote host)
      (delivered : tx.deliver_local_packet (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) im.mem wrote.ip.host
        { set with udp := { set.udp with udp := host } } wrote.last_now packet = ok (after, heard))
      (rest : Drained (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) wrote after.icmp.count.val
        ({ wrote.ip with host := after }, heard) (ip, set'))
      (placed : ∃ stop, tx.Stack.emit_local_udp_into lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst self.stack
          set.udp.udp plan =
        ok (some start, wrote, host) ∧ start + plan.total = ok stop ∧ Stands wrote start stop packet) :
      TurnBackUdp tcp udp self set plan .Sent
        { self with local_turns := turns, stack := { wrote with ip := ip } } set'

theorem TurnBackUdp.of_run {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses} {self self' : ifaceOn! lm im}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses} {plan : tx.IpPlan}
    {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp self set plan = ok (went, self', set')) :
    TurnBackUdp tcp udp self set plan went self' set' := by
  unfold iface.egress.InterfaceOf.turn_back_udp at run
  split at run
  · rename_i spent; cases Library.ok_inj run; exact .full (.inl spent)
  rename_i room
  obtain ⟨pressed, is, run⟩ := Library.bind_ok_inv run
  cases pressed with
  | true => cases Library.ok_inj run; exact .waits is
  | false =>
  obtain ⟨⟨place, wrote, host⟩, emit, run⟩ := Library.bind_ok_inv run
  rcases EmitLocalUdp.of_run emit with ⟨rfl, emitted⟩ | ⟨_, _, _, rfl, reach, stands, emitted⟩
  · cases emitted; cases Library.ok_inj run; exact .full (.inr emit)
  · obtain ⟨_, count, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, deliver, run⟩ := Library.bind_ok_inv run
    obtain ⟨same, _, _, delivered, rest⟩ := deliver_local_scratch_run reach stands deliver
    cases Library.ok_inj run
    rw [same]
    exact .sent (Nat.lt_of_not_le room) count emitted delivered rest ⟨_, emit, reach, stands⟩

/-- What every call of the host keeps of IP, a datagram that is taken in keeps. -/
theorem TurnBackUdp.keeps_ip {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses} {self self' : ifaceOn! lm im}
    {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses} {plan : tx.IpPlan}
    {went : iface.Went} {Kept : StackEffect.StackIp im → Prop} (back : TurnBackUdp tcp udp self set plan went self' set')
    (inside : ∀ {ip : StackEffect.StackIp im} {host memory},
      IpLayerTop.LocalCall (ipMem im) self.stack.last_now ip.host host → Kept ip →
      Kept { ip with host := host, reasm := { ip.reasm with memory := memory } })
    (holds : Kept self.stack.ip) : Kept self'.stack.ip := by
  cases back with
  | full | waits => exact holds
  | sent _ _ emitted delivered rest =>
    cases emitted with
    | wrote _ _ _ wraps =>
      exact InsideRun.keeps_ip inside ((deliver_local_packet_run delivered).trans rest.run)
        (inside (.wraps (IpLayerTop.wrap_of_inside wraps)) holds)

/-- A datagram that is taken in leaves the interface but for IP and the turns. -/
theorem TurnBackUdp.beside {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {self self' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {plan : tx.IpPlan} {went : iface.Went} (back : TurnBackUdp tcp udp self set plan went self' set') :
    ∃ local_turns ip turn, self' = { self with local_turns, stack := { self.stack with ip, turn } } := by
  cases back with
  | full | waits => exact ⟨_, _, _, rfl⟩
  | sent _ _ emitted => cases emitted; exact ⟨_, _, _, rfl⟩

/-- A datagram that is taken in uses up one of the poll's turns, and the clock stands. -/
theorem TurnBackUdp.counts {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {self self' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {plan : tx.IpPlan} {went : iface.Went} (back : TurnBackUdp tcp udp self set plan went self' set') :
    (went = .Full ∨ went = .Nothing) ∧ self' = self ∧ set' = set ∨
      InsideTurn went self self' ∧ self'.stack.last_now = self.stack.last_now := by
  cases back with
  | full => exact .inl ⟨.inl rfl, rfl, rfl⟩
  | waits => exact .inl ⟨.inr rfl, rfl, rfl⟩
  | sent room count emitted =>
    cases emitted
    exact .inr ⟨⟨rfl, room, turn_counted count⟩, rfl⟩

/-- A segment for the host itself is taken in with the link read for its medium only: a change of the link that leaves it
that, and another generation, go through the call. -/
theorem turn_back_tcp_link {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {self : ifaceOn! lm im} {set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {plan : tx.IpPlan} (change : type_of% self.stack.link → type_of% self.stack.link) (gen : U64)
    (medium : ∀ link, (change link).medium = link.medium) :
    iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp
        { self with stack := { self.stack with link := change self.stack.link, config_gen := gen } } set plan =
      (iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp self set plan >>= fun r =>
        ok (r.1, { r.2.1 with stack := { r.2.1.stack with link := change r.2.1.stack.link, config_gen := gen } }, r.2.2)) := by
  unfold iface.egress.InterfaceOf.turn_back_tcp
  simp only [bind_tc_eq, emit_local_tcp_link change gen]
  split
  · simp only [bind_ok]
  simp only [Std.bind_assoc]
  refine Library.bind_congr_of_ok fun ⟨place, _, _⟩ _ => ?_
  cases place with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some =>
    simp only [uncurry_apply_pair, bind_ok, Std.bind_assoc, deliver_local_scratch_link change gen (medium _), bind_tc_eq]
    exact Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun ⟨_, _⟩ _ => by
      simp only [uncurry_apply_pair, bind_ok]

/-- A datagram for the host itself is taken in with the link read for its medium only: a change of the link that leaves it
that, and another generation, go through the call. -/
theorem turn_back_udp_link {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {self : ifaceOn! lm im} {set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    {plan : tx.IpPlan} (change : type_of% self.stack.link → type_of% self.stack.link) (gen : U64)
    (medium : ∀ link, (change link).medium = link.medium) :
    iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp
        { self with stack := { self.stack with link := change self.stack.link, config_gen := gen } } set plan =
      (iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp self set plan >>= fun r =>
        ok (r.1, { r.2.1 with stack := { r.2.1.stack with link := change r.2.1.stack.link, config_gen := gen } }, r.2.2)) := by
  unfold iface.egress.InterfaceOf.turn_back_udp
  simp only [bind_tc_eq, emit_local_udp_link change gen]
  split
  · simp only [bind_ok]
  rw [show tx.Stack.pressed lm.mem im.mem { self.stack with link := change self.stack.link, config_gen := gen } =
    tx.Stack.pressed lm.mem im.mem self.stack from rfl]
  simp only [Std.bind_assoc]
  refine Library.bind_congr_of_ok fun pressed _ => ?_
  cases pressed
  case true => simp only [↓reduceIte, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
  refine Library.bind_congr_of_ok fun ⟨place, _, _⟩ _ => ?_
  cases place with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some =>
    simp only [uncurry_apply_pair, bind_ok, Std.bind_assoc, deliver_local_scratch_link change gen (medium _), bind_tc_eq]
    exact Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun ⟨_, _⟩ _ => by
      simp only [uncurry_apply_pair, bind_ok]

end StackEffect.Iface
