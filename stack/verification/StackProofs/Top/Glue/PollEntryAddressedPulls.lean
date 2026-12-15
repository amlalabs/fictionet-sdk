import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollEntryPrefixPullRuns

/-! Replay the prefix report drains at their actual transport addresses.
An empty TCP report does not run an unrequested UDP pull. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem tcp_pull_run_steps
    {tick : U64} {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (run : TcpPullRun Tcp tick t t') :
    ∃ reports, TcpPullSteps Tcp tick t reports t' := by
  induction run with
  | stop read => exact ⟨[.Nothing], .cons read (.nil _)⟩
  | step _ read _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .cons read rest⟩

/-- From the reached lower state, replay the actual prefix TCP drain and
the UDP drain only when the socket set executed it. -/
theorem pull_transports_addressed_reaches
    {initial : Layers} {s : iface.InterfaceOf R MB} {before after : Socks}
    {control : Control} {deviceMtu : U32}
    (prior : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial (joinedView s before control))
    (run : sockets.upper.SocketSet.pull_transports tcp udp before s.stack.last_now = ok after) :
    PollReach tcp udp (openPollApi tcp udp deviceMtu) initial (joinedView s after control) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨pulled, drained⟩, tcpPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, steps⟩ := tcp_pull_run_steps (tcp_pull_reports_to_run tcp tcpPull).1
  obtain ⟨tcpOut, reported, run⟩ := Library.bind_ok_inv run
  have host : tcpOut.host = drained.host := by
    cases pulled <;> (cases Library.ok_inj reported; rfl)
  let middle := joinedView s { before with tcp := tcpOut } control
  have calls : PollReach tcp udp (openPollApi tcp udp deviceMtu) (joinedView s before control) middle := by
    rw [← host] at steps
    exact (tcp_report_pulls_reach_joined
      (udpApi := UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      (deviceMtu := deviceMtu) steps).withIdleLower
  have reached := prior.append calls
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    simp only [↓reduceIte, ok.injEq] at run
    subst after
    exact reached
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨udpOut, udpPull, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨udpSteps, _⟩ := udp_pull_all_to_run udp udpPull
    have calls : PollReach tcp udp (openPollApi tcp udp deviceMtu) middle
        { middle with upper := { middle.upper with second := udpOut.udp } } :=
      (udp_report_pulls_reach_joined
        (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu) udpSteps).withIdleLower
    exact reached.append calls

#print axioms pull_transports_addressed_reaches

end StackGlue.Poll
