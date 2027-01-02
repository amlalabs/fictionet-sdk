import StackProofs.Effect.Iface.TurnBack
import StackProofs.Top.Glue.LowerDrain
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step
import Library
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp

/-! # A step of UDP that gave nothing -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

/-- A step of UDP that gave nothing leaves the stack and the device as they were, and UDP as `prepare` left it. UDP had no
datagram, or one for the host itself while IP is pressed. -/
theorem udp_step_nothing_inv {isIp : Bool} {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses} {s s' : ifaceOn! lm im} {ts : fictionet_core.Time}
    {dev dev' : D} {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set = ok (.Nothing, s', dev', set')) :
    s' = s ∧ dev' = dev ∧ ∃ offered host,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
        udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = ok (offered, host) ∧
      set' = { set with udp := { set.udp with udp := host } } ∧ (offered = none ∨ Pressed s.stack) := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    have ran := by first
      | exact StackEffect.Tx.PrepareUdpIp.of_run prepares
      | exact StackEffect.Tx.PrepareUdpEth.of_run prepares
    cases ran with
    | idle offered => cases Library.ok_inj rest; exact ⟨rfl, rfl, _, _, offered, rfl, .inl rfl⟩
    | emit =>
      obtain ⟨⟨sent, _, _, _⟩, _, rest⟩ := Library.bind_ok_inv rest
      cases sent <;> cases Library.ok_inj rest
    | inside offered =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases Library.ok_inj rest
      cases StackEffect.Iface.TurnBackUdp.of_run turned with
      | waits pressed => exact ⟨rfl, rfl, _, _, offered, rfl, .inr (pressed_ran.mp pressed)⟩
    | _ => cases Library.ok_inj rest

#print axioms udp_step_nothing_inv

end StackGlue.Poll
