import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.PollUdpStepDecision

/-! # What a transport leaves of IP and Link when the device takes no frame

It asked Link for the station of the next hop, on Ethernet, and nothing more. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type} {isIp : Bool} {driver : device.Device D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {s s' : ifaceOn! lm im} {now : fictionet_core.Time} {dev dev' : D}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

/-- The clock and IP stay, and Link does, or it chose a station. -/
def OnlyHopAsked (before after : stackOn! lm im) : Prop :=
  after.last_now = before.last_now ∧ after.ip = before.ip ∧ (after.link = before.link ∨
    ∃ rq mac, fictionet_layer_link.Link.send_to lm.mem before.link rq = ok (.Now mac, after.link))

theorem tcp_step_full_link
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (.Full, s', dev', set')) :
    OnlyHopAsked s.stack s'.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareTcpIp.of_run prepares with
    | emit =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendTcpIp.of_run send with
      | refused => cases Library.ok_inj rest; exact ⟨rfl, rfl, .inl rfl⟩
      | sent => cases Library.ok_inj rest
    | inside =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases Library.ok_inj rest
      cases StackEffect.Iface.TurnBackTcp.of_run turned
      exact ⟨rfl, rfl, .inl rfl⟩
    | idle | later | never => cases Library.ok_inj rest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareTcpEth.of_run prepares with
    | emit _ _ hop =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendTcpEth.of_run send with
      | refused => cases Library.ok_inj rest; exact ⟨rfl, rfl, .inr ⟨_, _, hop⟩⟩
      | sent => cases Library.ok_inj rest
    | inside =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases Library.ok_inj rest
      cases StackEffect.Iface.TurnBackTcp.of_run turned
      exact ⟨rfl, rfl, .inl rfl⟩
    | idle | later | never | refused | unresolved => cases Library.ok_inj rest

theorem udp_step_full_link
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (.Full, s', dev', set')) :
    OnlyHopAsked s.stack s'.stack := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpIp.of_run prepares with
    | emit =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendUdpIp.of_run send with
      | refused => cases Library.ok_inj rest; exact ⟨rfl, rfl, .inl rfl⟩
      | sent => cases Library.ok_inj rest
    | inside =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases Library.ok_inj rest
      cases StackEffect.Iface.TurnBackUdp.of_run turned
      exact ⟨rfl, rfl, .inl rfl⟩
    | idle | later | never => cases Library.ok_inj rest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨_, _, _⟩, prepares, rest⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at rest
    cases StackEffect.Tx.PrepareUdpEth.of_run prepares with
    | emit _ header hop =>
      obtain ⟨⟨_, _, _, _⟩, send, rest⟩ := Library.bind_ok_inv rest
      cases StackEffect.Tx.SendUdpEth.of_run send with
      | refused => cases Library.ok_inj rest; exact ⟨rfl, udp_ip_header_keeps_state header, .inr ⟨_, _, hop⟩⟩
      | sent => cases Library.ok_inj rest
    | inside =>
      obtain ⟨⟨_, _, _⟩, turned, rest⟩ := Library.bind_ok_inv rest
      cases Library.ok_inj rest
      cases StackEffect.Iface.TurnBackUdp.of_run turned
      exact ⟨rfl, rfl, .inl rfl⟩
    | idle | later | never | refused | unresolved => cases Library.ok_inj rest

end StackGlue.Poll
