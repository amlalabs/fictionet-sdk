import StackProofs.Top.Glue.PollTcpAfterIdleRetry
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Effect.Iface.TurnBack
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareUdpEth

/-! What a `udp_step` that found nothing to send did (`udp_step_nothing_inv`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare)
open StackGlue (udpLayer)
open Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-! ## A UDP step that found nothing -/

private theorem prepare_udp_ip_none_inv {s s1 : stackOn! lm im}
    {u u1 : fictionet_layer_udp.Udp UM U P Rows Addr}
    (h : tx.Stack.prepare_udp_ip lm.mem im.mem Udp s u = ok (.None, s1, u1)) :
    s1 = s ∧ (udpLayer Udp).prepare u s.last_now = ok (none, u1) := by
  cases StackEffect.Tx.PrepareUdpIp.of_run h with
  | idle offered => exact ⟨rfl, offered⟩

private theorem prepare_udp_eth_none_inv {s s1 : stackOn! lm im}
    {u u1 : fictionet_layer_udp.Udp UM U P Rows Addr}
    (h : tx.Stack.prepare_udp_eth lm.mem im.mem Udp s u = ok (.None, s1, u1)) :
    s1 = s ∧ (udpLayer Udp).prepare u s.last_now = ok (none, u1) := by
  cases StackEffect.Tx.PrepareUdpEth.of_run h with
  | idle offered => exact ⟨rfl, offered⟩

/-- Whenever `udp_step` returns `Went.Nothing` (bare IP or Ethernet), the
interface state and device are unchanged and the socket set records the exact
idle `Udp.prepare` writeback. -/
theorem udp_step_nothing_inv {isIp : Bool}
    {s s1 : ifaceOn! lm im} {dev dev1 : D} {set set1 : Sockets}
    (ran : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set =
      ok (.Nothing, s1, dev1, set1)) :
    s1 = s ∧ dev1 = dev ∧
    ∃ idleUdp,
      (udpLayer Udp).prepare set.udp.udp s.stack.last_now = ok (none, idleUdp) ∧
      set1 = { set with udp := { set.udp with udp := idleUdp } } := by
  unfold iface.egress.InterfaceOf.udp_step at ran
  cases isIp with
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨uis, st, u⟩, hPrep, hRest⟩ := Library.bind_ok_inv ran
    cases uis with
    | None =>
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨_, rfl, rfl, rfl⟩ := hRest
      obtain ⟨rfl, hIdle⟩ := prepare_udp_ip_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, u, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Emit plan =>
      obtain ⟨⟨b, _, _, _⟩, _, hRest⟩ := Library.bind_ok_inv hRest
      cases b <;> cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, hRest⟩ := Library.bind_ok_inv hRest
      cases Library.ok_inj hRest
      cases StackEffect.Iface.TurnBackUdp.of_run turned
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨⟨ues, st, u⟩, hPrep, hRest⟩ := Library.bind_ok_inv ran
    cases ues with
    | None =>
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨_, rfl, rfl, rfl⟩ := hRest
      obtain ⟨rfl, hIdle⟩ := prepare_udp_eth_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, u, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Emit plan =>
      obtain ⟨⟨b, _, _, _⟩, _, hRest⟩ := Library.bind_ok_inv hRest
      cases b <;> cases (Prod.mk.inj (Library.ok_inj hRest)).1
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, hRest⟩ := Library.bind_ok_inv hRest
      cases Library.ok_inj hRest
      cases StackEffect.Iface.TurnBackUdp.of_run turned

end StackGlue.Poll
