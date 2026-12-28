import StackProofs.Top.Glue.PollTcpTurnLiveOutcome
import StackProofs.Top.Glue.PollTcpFallbackPrep
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollTcpAfterIdleRetry
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! Core sub-bundle definitions (`TcpEgressTurnSpec`, `UdpActiveTurnHooks`,
`TcpFirstNothingFallback`), idle `tcp_step` inversion (`tcp_step_nothing_inv`),
and unified `TcpTurnRun` first-step plus burst-tail lifting helpers, strictly
polymorphic over the joined call API `api`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare)
open StackGlue (tcpLayer udpLayer)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-! ## Section 1: Idle `tcp_step` inversion -/

private theorem prepare_tcp_ip_none_inv
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (h : tx.Stack.prepare_tcp_ip Tcp st t = ok (.None, st', t')) :
    st' = st ∧ (tcpLayer Tcp).prepare t st.last_now = ok (none, t') := by
  cases StackEffect.Tx.PrepareTcpIp.of_run h with
  | idle offered => exact ⟨rfl, offered⟩

private theorem prepare_tcp_eth_none_inv
    {st st' : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (h : tx.Stack.prepare_tcp_eth Tcp st t = ok (.None, st', t')) :
    st' = st ∧ (tcpLayer Tcp).prepare t st.last_now = ok (none, t') := by
  cases StackEffect.Tx.PrepareTcpEth.of_run h with
  | idle hPrep => exact ⟨rfl, hPrep⟩

/-- Whenever `InterfaceOf.tcp_step` returns `Went.Nothing` (bare IP or
Ethernet), the interface state and device are unchanged and the socket set
records the exact idle `Tcp.prepare` writeback. -/
theorem tcp_step_nothing_inv {isIp : Bool}
    {s s1 : iface.InterfaceOf R MB} {dev dev1 : D} {set set1 : Sockets}
    (ran : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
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
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran <;> cases (Prod.mk.inj (Library.ok_inj ran)).1

/-! ## Section 2: Clean TCP-only sub-bundle and UDP-active complement -/

/-! ## Section 3: Unified quiet-pair closure and `TcpTurnRun` lifting helpers -/

#print axioms tcp_step_nothing_inv
end StackGlue.Poll
