import StackProofs.Effect.Iface.Stayed
import StackProofs.Top.Glue.PollReportMarksFrame
import StackProofs.Top.Glue.PollUdpTcpFrame
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendUdpEth

/-! # A transport's step to the link clears no mark -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A step of TCP leaves the marks and the entries, but for a packet that stays inside the host. -/
theorem tcp_step_kept {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    SocketsKept set set' ∨ went = .Sent ∧ StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨-, -, rfl⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
      · exact .inr ⟨rfl, by first
          | exact .of_prepare_ip prepared turned
          | exact .of_prepare_eth prepared turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have first : SocketsKept set set1 := by
        first
        | cases StackEffect.Tx.SendTcpIp.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
        | cases StackEffect.Tx.SendTcpEth.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
      split at step <;> (cases Library.ok_inj step; exact .inl first)

/-- A step of UDP leaves the marks and the entries, but for a packet that stays inside the host. -/
theorem udp_step_kept {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    SocketsKept set set' ∨ went = .Sent ∧ StackEffect.Iface.UdpStayed tcp udp s set .Sent s' set' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨plan, _, _⟩, prepared, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      rcases (StackEffect.Iface.TurnBackUdp.of_run turned).counts with ⟨-, -, rfl⟩ | ⟨⟨rfl, -⟩, -⟩
      · exact .inl ⟨⟨id, id, id⟩, rfl, rfl⟩
      · exact .inr ⟨rfl, by first
          | exact .of_prepare_ip prepared turned
          | exact .of_prepare_eth prepared turned⟩
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have first : SocketsKept set set1 := by
        first
        | cases StackEffect.Tx.SendUdpIp.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
        | cases StackEffect.Tx.SendUdpEth.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
      split at step <;> (cases Library.ok_inj step; exact .inl first)

end StackGlue.Poll
