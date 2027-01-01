import StackProofs.Top.Glue.PollTcpTurnLiveOutcome
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollTcpAfterIdleRetry
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Effect.Iface.TurnBack
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! What a `tcp_step` that sent nothing did (`tcp_step_nothing_inv`), over any API of the joined layers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (chainPrepare)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-! ## Section 1: Idle `tcp_step` inversion -/

private theorem prepare_tcp_ip_none_inv
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (h : tx.Stack.prepare_tcp_ip lm.mem im.mem Tcp st t = ok (.None, st', t')) :
    st' = st ∧ (tcpLayer Tcp).prepare t st.last_now = ok (none, t') := by
  cases StackEffect.Tx.PrepareTcpIp.of_run h with
  | idle offered => exact ⟨rfl, offered⟩

private theorem prepare_tcp_eth_none_inv
    {st st' : stackOn! lm im} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (h : tx.Stack.prepare_tcp_eth lm.mem im.mem Tcp st t = ok (.None, st', t')) :
    st' = st ∧ (tcpLayer Tcp).prepare t st.last_now = ok (none, t') := by
  cases StackEffect.Tx.PrepareTcpEth.of_run h with
  | idle hPrep => exact ⟨rfl, hPrep⟩

/-- Whenever `InterfaceOf.tcp_step` returns `Went.Nothing` (bare IP or
Ethernet), the interface state and device are unchanged and the socket set
records the exact idle `Tcp.prepare` writeback. -/
theorem tcp_step_nothing_inv {isIp : Bool}
    {s s1 : ifaceOn! lm im} {dev dev1 : D} {set set1 : Sockets}
    (ran : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set =
      ok (.Nothing, s1, dev1, set1)) :
    s1 = s ∧ dev1 = dev ∧
    ∃ idleTcp,
      (tcpLayer Tcp).prepare set.tcp.host s.stack.last_now = ok (none, idleTcp) ∧
      set1 = { set with tcp := { set.tcp with host := idleTcp } } := by
  unfold iface.egress.InterfaceOf.tcp_step at ran
  cases isIp with
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨tis, st1, t1⟩, hPrep, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases tis with
    | None =>
      simp only [ok.injEq, Prod.mk.injEq] at ran; obtain ⟨-, rfl, rfl, rfl⟩ := ran
      obtain ⟨rfl, hIdle⟩ := prepare_tcp_ip_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, t1, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj ran)).1
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨no, -⟩ | ⟨⟨no, -⟩, -⟩ <;> cases no
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran <;> cases (Prod.mk.inj (Library.ok_inj ran)).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨⟨tes, st1, t1⟩, hPrep, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases tes with
    | None =>
      simp only [ok.injEq, Prod.mk.injEq] at ran; obtain ⟨-, rfl, rfl, rfl⟩ := ran
      obtain ⟨rfl, hIdle⟩ := prepare_tcp_eth_none_inv hPrep
      exact ⟨by cases s; rfl, rfl, t1, hIdle, rfl⟩
    | Retry => cases (Prod.mk.inj (Library.ok_inj ran)).1
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      rcases (StackEffect.Iface.TurnBackTcp.of_run turned).counts with ⟨no, -⟩ | ⟨⟨no, -⟩, -⟩ <;> cases no
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran <;> cases (Prod.mk.inj (Library.ok_inj ran)).1

/-! ## Section 3: Unified quiet-pair closure and `TcpTurnRun` lifting helpers -/

#print axioms tcp_step_nothing_inv
end StackGlue.Poll
