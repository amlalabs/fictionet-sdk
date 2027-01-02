import FictionetStack.Groups.tx_Stack_emit_udp_eth
import Library
import FictionetStack.Groups.iface_egress_InterfaceOf_send_udp_eth
import StackProofs.Acceptance.OnMemory

/-! # `send_udp_eth`: a planned UDP datagram goes to an Ethernet device -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory} {D TM UM TE B G C O UE U P Rows Addr : Type}

/-- The device lends no buffer of the planned frame size and nothing is sent (`refused`),
or the datagram is written into the buffer and the device sends it (`sent`). -/
inductive SendUdpEth (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : stackOn! lm im)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (plan : tx.EthPlan)
    (now : fictionet_core.Time) (dev : D) :
    Bool → stackOn! lm im → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → D → Prop
  | refused {back}
      (lent : iface.egress.lent driver dev now plan.frame_len = ok (none, back)) :
      SendUdpEth driver tcp udp s set plan now dev false s set (back none)
  | sent {back buffer s' host written dev'}
      (lent : iface.egress.lent driver dev now plan.frame_len = ok (some buffer, back))
      (emitted : tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s set.udp.udp plan buffer =
        ok (s', host, written))
      (sends : driver.send (back (some written)) = ok dev') :
      SendUdpEth driver tcp udp s set plan now dev true { s' with sent := true }
        { set with udp := { set.udp with udp := host } } dev'

variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {s s' : stackOn! lm im}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {plan : tx.EthPlan}
  {now : fictionet_core.Time} {dev dev' : D} {sent : Bool}

/-- The case that ran. -/
theorem SendUdpEth.of_run
    (run : iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s set plan now dev = ok (sent, s', set', dev')) :
    SendUdpEth driver tcp udp s set plan now dev sent s' set' dev' := by
  unfold iface.egress.InterfaceOf.send_udp_eth at run
  obtain ⟨⟨loan, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases loan with
  | none => cases Library.ok_inj run; exact .refused lent
  | some buffer =>
    obtain ⟨⟨_, _, _⟩, emitted, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, sends, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; exact .sent lent emitted sends

/-- Each case is what the call answers. -/
theorem SendUdpEth.run (case_ : SendUdpEth driver tcp udp s set plan now dev sent s' set' dev') :
    iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s set plan now dev = ok (sent, s', set', dev') := by
  unfold iface.egress.InterfaceOf.send_udp_eth
  cases case_ with
  | refused lent => simp only [lent, bind_ok, uncurry_apply_pair]
  | sent lent emitted sends => simp only [lent, emitted, sends, bind_ok, uncurry_apply_pair]

/-- A change of the stack that goes through the datagram's emission goes through the send. -/
theorem send_udp_eth_change (change : stackOn! lm im → stackOn! lm im)
    (marks : ∀ next, change { next with sent := true } = { change next with sent := true })
    (emits : ∀ buffer, tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst (change s) set.udp.udp plan buffer =
      (tx.Stack.emit_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s set.udp.udp plan buffer >>= fun r =>
        ok (change r.1, r.2))) :
    iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp (change s) set plan now dev =
      (iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s set plan now dev >>= fun r =>
        ok (r.1, change r.2.1, r.2.2)) := by
  unfold iface.egress.InterfaceOf.send_udp_eth
  simp only [emits, bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun ⟨loan, back⟩ => ?_)
  cases loan with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some buffer =>
    simp only [uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun ⟨_, _, _⟩ => ?_)
    simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, marks]

end StackEffect.Tx
