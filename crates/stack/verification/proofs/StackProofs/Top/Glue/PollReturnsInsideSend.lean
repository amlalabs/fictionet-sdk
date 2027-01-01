import FictionetStack.Groups.tx_Stack_deliver_local_scratch
import StackProofs.Top.Glue.PollPublicPollJoinInsideSend
import StackProofs.Top.Glue.PollReturnsEmitLocal
import StackProofs.Top.Glue.PollReturnsInsideOwed

/-! # A packet that a transport sends to the host itself has its room, and is taken in, and that returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackEffect.Tx (ipMem Stands WroteScratch BodyWritten scratch_kept)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
  {links : p.link.State → List PollLinkEv → Prop} {s : p.Iface} {turn : layer.Turn}
  {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {hd} {total : Usize}

/-- A packet with a header inside the host has its room, and IP writes that header. -/
theorem inside_room (now : s.stack.last_now = T) (within : callNow T = T) (ready : IpTurnReadyAt T s.stack.ip)
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) s.stack.ip unit.requested = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem s.stack unit.requested.destination = ok true)
    (not4 : unit.requested.protocol.val ≠ 1) (not6 : unit.requested.protocol.val ≠ 58)
    (bare : unit.requested.protocol.val ≠ 17 → unit.requested.options.len = 0#u8)
    (payload : unit.requested.payload.val = min unit.len.val 4294967295) (sum : hd.len + unit.len = ok total)
    (since : PublicIpTimed m T s.stack.ip []) :
    ∃ place stop, InsideRoom { s.stack with turn } ⟨hd.len, total, unit.requested⟩ unit.len place stop := by
  obtain ⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt⟩, -⟩, -⟩, -⟩ := id since
  obtain ⟨fits, place, stop, gives, reach, inside⟩ := atSt.place header payload sum
  refine ⟨place, stop, sum, fits, gives, reach, inside, fun packet length => ?_⟩
  subst now
  obtain ⟨_, _, _, _, _, wraps, -⟩ := publicIp_crosses_inside (tcpLog := []) (tcp := []) (udp := m.udp) (accepted := [])
      (ends := []) within ready
      header home not4 not6 bare
    (length.trans (inside_bytes header payload sum).symm) (scratch_kept gives) since rfl
  exact ⟨_, wraps⟩

variable {tcpLog : List TcpLayerTopJoin.TcpSettleEv} {tcp : List TcpLayerTopJoin.LayerEvSettle}
    {items : List PublicUdpHistoryItem} {udp : PublicSourceHistory}
    {log : PublicUdpLog}
  {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)}

/-- **`deliver_local_scratch` returns** for a packet that a transport wrote for the host itself. -/
theorem deliver_local_scratch_returns (udpLaws : PublicUdpLawfulSince p)
    (linked : LinkedRecords m.linkEvents m.ipEvents)
    (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) (now : s.stack.last_now = T)
    (within : callNow T = T) (ready : IpTurnReadyAt T s.stack.ip) {mid : p.Sockets}
    (header : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) s.stack.ip unit.requested = ok (.Now hd))
    (home : tx.Stack.turns_back p.link.mem p.ip.mem s.stack unit.requested.destination = ok true)
    (not4 : unit.requested.protocol.val ≠ 1) (not6 : unit.requested.protocol.val ≠ 58)
    (bare : unit.requested.protocol.val ≠ 17 → unit.requested.options.len = 0#u8)
    (payload : unit.requested.payload.val = min unit.len.val 4294967295) (sum : hd.len + unit.len = ok total)
    {out body room packet : Slice U8} {wrapped memory} (same : body.length = out.length)
    (stood : BodyWritten ⟨hd.len, total, unit.requested⟩ out body room)
    (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem p.ip) s.stack.ip.host T unit.requested room = ok (wrapped, packet))
    (written : WroteScratch s.stack.ip memory)
    (gave : PublicGave m host T mid (unit.requested, body.val) tcpLog tcp items udp log accepted ends)
    (link : links s.stack.link []) (since : PublicIpTimed m T s.stack.ip []) {start stop : Usize} (reach : start + total = ok stop)
    (stands : Stands { s.stack with ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }, turn }
      start stop packet) :
    ∃ r, tx.Stack.deliver_local_scratch p.link.mem p.ip.mem (socketUpper p.tcp p.udp)
      { s.stack with ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }, turn } mid start total =
          ok r := by
  obtain ⟨ipLog, -, inside⟩ := publicInside_gave (heard := True) (turn := turn) linked within ready header home not4 not6 bare payload
      sum same stood wraps
    written gave link since now initControl
  obtain ⟨a, taken, arrives, -, -, went, back⟩ := inside.arrives
  obtain ⟨last, after, delivered⟩ := deliver_local_packet_returns udpLaws (ips := PublicIpLeft _ T _ none _)
    (publicOuter_lessons udpLaws publicIp_left_told).toHeldLessons.toLessons (publicNet_hands publicIp_left_reads inside.linked
        related)
    (was := fun _ h => h = [])
    (s := { s with stack := { s.stack with turn } })
    (ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }) now inside.start trivial arrives
    (by rintro _ rfl; exact went) fun is holds => by
      obtain ⟨told, ran, kept⟩ := back is holds
      exact ⟨told, ran, by rintro _ rfl; exact kept⟩
  obtain ⟨_, _, joined, -⟩ := inside.joined (links := links)
      (m := m.gave (unit.requested, body.val) ipLog tcpLog tcp udp accepted ends)
      udpLaws related now
    delivered fun _ => trivial
  obtain ⟨r, drained⟩ := drain_local_icmp_returns (links := links)
      (m := m.gave (unit.requested, body.val) ipLog tcpLog tcp udp accepted
      ends) udpLaws inside.linked related
    (s := { s with stack := { s.stack with ip := { s.stack.ip with host := last, reasm := { s.stack.ip.reasm with memory } }, turn }
        })
    now within (inside.stands delivered) joined
  obtain ⟨_, reads, stands⟩ := stands
  subst now
  refine ⟨r, ?_⟩
  unfold tx.Stack.deliver_local_scratch
  rw [reads, bind_ok, reach, bind_ok, stands, bind_ok, delivered, bind_ok]
  exact drained

#print axioms inside_room
#print axioms deliver_local_scratch_returns

end StackGlue.Poll
