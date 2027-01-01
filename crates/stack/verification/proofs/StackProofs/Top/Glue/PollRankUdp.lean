import StackProofs.Effect.Iface.TurnBack
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step
import Library
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp

/-! # A step of UDP with nothing to send -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

/-- A step of UDP that has nothing to send leaves the stack as it was, and UDP as `prepare` left it. -/
theorem udp_step_nothing_keeps_stack
    {IS_IP : Bool} {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time}
    {dev dev' : D} {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    (step : iface.egress.InterfaceOf.udp_step IS_IP lm.mem im.mem driver tcp udp s ts dev set = ok (.Nothing, s', dev', set')) :
    s'.stack = s.stack ∧ fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = ok (none, set'.udp.udp) := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases IS_IP with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpIp.of_run prepares with
    | idle offered => cases Library.ok_inj rest; exact ⟨rfl, offered⟩
    | emit _ _ _ =>
      obtain ⟨⟨sent, _, _, _⟩, _, rest⟩ := Library.bind_ok_inv rest
      cases sent <;> cases Library.ok_inj rest
    | inside _ _ _ =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Iface.TurnBackUdp.of_run turned <;> cases Library.ok_inj rest
    | later _ _ _ _ | never _ _ _ => cases Library.ok_inj rest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpEth.of_run prepares with
    | idle offered => cases Library.ok_inj rest; exact ⟨rfl, offered⟩
    | emit _ _ _ _ _ =>
      obtain ⟨⟨sent, _, _, _⟩, _, rest⟩ := Library.bind_ok_inv rest
      cases sent <;> cases Library.ok_inj rest
    | inside _ _ _ =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Iface.TurnBackUdp.of_run turned <;> cases Library.ok_inj rest
    | later _ _ _ _ | never _ _ _ | refused _ _ _ _ _ | unresolved _ _ _ _ => cases Library.ok_inj rest

#print axioms udp_step_nothing_keeps_stack

end StackGlue.Poll
