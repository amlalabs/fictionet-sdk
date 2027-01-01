import StackProofs.Top.Glue.InsideTurned
import StackProofs.Top.Glue.PollNetTraceIpTransportCross
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurn

/-! # A transport's step that sent a packet to the host itself

The packet of the call listed for the step is the very one that IP wrote and took in. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Iface StackEffect.Tx
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory}

/-- From `s` a transport of the sockets `mid host` sent a packet to the host itself: it prepared a unit, wrote it with `emit`, IP
wrapped it and took it in, then what the host owes itself for it. Of `calls` only that packet's writes. -/
inductive CrossedTurn {V Host : Type} (above : Upper V) (s : ifaceOn! lm im)
    (prepared : Result (Option (layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) × Host))
    (emit : Host → Slice U8 → Result (Host × Slice U8)) (mid : Host → V) (calls : List (IpCallAt im)) : ifaceOn! lm im → V → Prop
  | mk {unit host head total lent body room packet wrapped memory left last heard ip set' turn} {local_turns : U8}
      (offered : prepared = ok (some unit, host))
      (header : fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip unit.requested = ok (.Now head))
      (home : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok true) (sum : head.len + unit.len = ok total)
      (wrote : emit host lent = ok (left, body)) (stood : BodyWritten ⟨head.len, total, unit.requested⟩ lent body room)
      (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem im) s.stack.ip.host s.stack.last_now unit.requested room
        = ok (wrapped, packet))
      (written : WroteScratch s.stack.ip memory)
      (delivered : tx.deliver_local_packet above im.mem wrapped (mid left) s.stack.last_now packet = ok (last, heard))
      (rest : Drained above
        { s.stack with ip := { s.stack.ip with host := wrapped, reasm := { s.stack.ip.reasm with memory } }, turn }
        last.icmp.count.val ({ s.stack.ip with host := last, reasm := { s.stack.ip.reasm with memory } }, heard) (ip, set'))
      (one : ipCallsWriting calls = [⟨.crosses unit.requested room packet, s.stack.last_now, s.stack.ip, ip⟩]) :
      CrossedTurn above s prepared emit mid calls { s with local_turns, stack := { s.stack with ip, turn } } set'

variable {D TM UM TE UE B G C O P Q Rows Addr : Type} {driver : device.Device D} {isIp : Bool} {now : fictionet_core.Time} {dev : D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}
  {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr}
  {ask cross calls : List (IpCallAt im)} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {head : layer.Header (fictionet_interface_packets.Frame U32)} {total : Usize}

local notation "PTcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => udp.fictionet_layer_udpmemoryMemoryInst

private theorem tcp_sent {host} {turn : layer.Turn} (offered : (tcpTakes PTcp).LayerInst.prepare set.tcp.host s.stack.last_now = ok
    (some unit, host))
    (header : fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip unit.requested = ok (.Now head))
    (home : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok true) (sum : head.len + unit.len = ok total)
    (turned : iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp { s with stack := { s.stack with turn } }
      { set with tcp := { set.tcp with host } } ⟨head.len, total, unit.requested⟩ = ok (.Sent, s', set'))
    (quiet : ipCallsWriting ask = [])
    (crossed : crossCalls { s.stack with turn } (tcpWriter tcp host s.stack.last_now) ⟨head.len, total, unit.requested⟩
      (tx.Stack.emit_local_tcp_into lm.mem im.mem PTcp { s.stack with turn } host ⟨head.len, total, unit.requested⟩)
      (iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp { s with stack := { s.stack with turn } }
        { set with tcp := { set.tcp with host } } ⟨head.len, total, unit.requested⟩) = ok cross) :
    CrossedTurn (socketUpper tcp udp) s ((tcpTakes PTcp).LayerInst.prepare set.tcp.host s.stack.last_now)
      (fun host => (tcpTakes PTcp).LayerInst.emit host s.stack.last_now) (fun host => { set with tcp := { set.tcp with host } })
      (ask ++ cross) s' set' := by
  cases TurnBackTcp.of_run turned with
  | sent _ _ emitted delivered rest placed =>
    obtain ⟨_, emit, reach, _, octets, stands⟩ := placed
    cases emitted with
    | wrote _ _ wrote wraps written stood given =>
      replace given : localRoom _ _ _ (tcpWriter tcp host s.stack.last_now) = _ := given
      simp only [crossCalls, turned, emit, reach, octets, stands, given, bind_ok, uncurry_apply_pair] at crossed
      cases Library.ok_inj crossed
      exact .mk offered header home sum wrote stood wraps written delivered rest (by rw [ipCallsWriting_append, quiet]; rfl)

private theorem udp_sent {host} {turn : layer.Turn} (offered : (udpTakes PUdp).LayerInst.prepare set.udp.udp s.stack.last_now = ok
    (some unit, host))
    (header : fictionet_layer_ip.Ip.header_inside (ipMem im) s.stack.ip unit.requested = ok (.Now head))
    (home : tx.Stack.turns_back lm.mem im.mem s.stack unit.requested.destination = ok true) (sum : head.len + unit.len = ok total)
    (turned : iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp { s with stack := { s.stack with turn } }
      { set with udp := { set.udp with udp := host } } ⟨head.len, total, unit.requested⟩ = ok (.Sent, s', set'))
    (quiet : ipCallsWriting ask = [])
    (crossed : crossCalls { s.stack with turn } (udpWriter udp host s.stack.last_now) ⟨head.len, total, unit.requested⟩
      (tx.Stack.emit_local_udp_into lm.mem im.mem PUdp { s.stack with turn } host ⟨head.len, total, unit.requested⟩)
      (iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp { s with stack := { s.stack with turn } }
        { set with udp := { set.udp with udp := host } } ⟨head.len, total, unit.requested⟩) = ok cross) :
    CrossedTurn (socketUpper tcp udp) s ((udpTakes PUdp).LayerInst.prepare set.udp.udp s.stack.last_now)
      (fun host => (udpTakes PUdp).LayerInst.emit host s.stack.last_now)
          (fun host => { set with udp := { set.udp with udp := host } })
      (ask ++ cross) s' set' := by
  cases TurnBackUdp.of_run turned with
  | sent _ _ emitted delivered rest placed =>
    obtain ⟨_, emit, reach, _, octets, stands⟩ := placed
    cases emitted with
    | wrote _ _ wrote wraps written stood given =>
      replace given : localRoom _ _ _ (udpWriter udp host s.stack.last_now) = _ := given
      simp only [crossCalls, turned, emit, reach, octets, stands, given, bind_ok, uncurry_apply_pair] at crossed
      cases Library.ok_inj crossed
      exact .mk offered header home sum wrote stood wraps written delivered rest (by rw [ipCallsWriting_append, quiet]; rfl)

/-- A segment that TCP's step sent to the host itself. -/
theorem TcpTurned.sent (step : TcpTurned isIp tcp udp s set .Sent s' set')
    (listed : tcpStepCalls driver tcp udp isIp now s dev set = ok calls) :
    CrossedTurn (socketUpper tcp udp) s ((tcpTakes PTcp).LayerInst.prepare set.tcp.host s.stack.last_now)
      (fun host => (tcpTakes PTcp).LayerInst.emit host s.stack.last_now) (fun host => { set with tcp := { set.tcp with host } })
      calls s' set' := by
  obtain ⟨planned, turned⟩ := step
  unfold tcpStepCalls at listed
  obtain ⟨⟨_, _⟩, _, listed⟩ := Library.bind_ok_inv listed
  obtain ⟨ask, asked, listed⟩ := Library.bind_ok_inv listed
  cases isIp <;> dsimp only at planned <;>
    simp only [Bool.false_eq_true, ↓reduceIte, planned, bind_ok, uncurry_apply_pair] at listed <;>
    obtain ⟨cross, crossed, listed⟩ := Library.bind_ok_inv listed <;> cases Library.ok_inj listed
  · cases PrepareTcpEth.of_run planned with
    | inside offered found size => cases found with
      | stays header home => exact tcp_sent offered header home size turned (read_ask_quiet asked) crossed
  · cases PrepareTcpIp.of_run planned with
    | inside offered found size => cases found with
      | stays header home => exact tcp_sent offered header home size turned (read_ask_quiet asked) crossed

/-- A datagram that UDP's step sent to the host itself. -/
theorem UdpTurned.sent (step : UdpTurned isIp tcp udp s set .Sent s' set')
    (listed : udpStepCalls driver tcp udp isIp now s dev set = ok calls) :
    CrossedTurn (socketUpper tcp udp) s ((udpTakes PUdp).LayerInst.prepare set.udp.udp s.stack.last_now)
      (fun host => (udpTakes PUdp).LayerInst.emit host s.stack.last_now)
          (fun host => { set with udp := { set.udp with udp := host } })
      calls s' set' := by
  obtain ⟨planned, turned⟩ := step
  unfold udpStepCalls at listed
  obtain ⟨⟨_, _⟩, _, listed⟩ := Library.bind_ok_inv listed
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at listed planned <;>
    obtain ⟨ask, asked, listed⟩ := Library.bind_ok_inv listed <;>
    simp only [planned, bind_ok, uncurry_apply_pair] at listed <;>
    obtain ⟨cross, crossed, listed⟩ := Library.bind_ok_inv listed <;> cases Library.ok_inj listed
  · cases PrepareUdpEth.of_run planned with
    | inside offered found size => cases found with
      | stays header home => exact udp_sent offered header home size turned (header_ask_quiet asked) crossed
  · cases PrepareUdpIp.of_run planned with
    | inside offered found size => cases found with
      | stays header home => exact udp_sent offered header home size turned (read_ask_quiet asked) crossed

#print axioms TcpTurned.sent
#print axioms UdpTurned.sent

end StackGlue.Poll
