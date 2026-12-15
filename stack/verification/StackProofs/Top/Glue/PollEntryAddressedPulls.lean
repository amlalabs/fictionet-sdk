import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollEntryPrefixPullRuns

/-! Replay the prefix report drains at their actual transport addresses.
An empty TCP report does not run an unrequested UDP pull. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls
open StackDriven.Prepare (networkTakes)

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

/-- The actual final idle link read advances the lower chain without
performing a transport report pull. -/
theorem idle_link_pull_reaches {initial joined : Layers} {deviceMtu : U32}
    {tick : U64} {next : StackDriven.LinkState}
    (prior : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined)
    (pull : StackEffect.linkPull joined.lower.lower tick = ok (.Nothing, next)) :
    PollReach tcp udp (openPollApi tcp udp deviceMtu) initial
      { joined with lower := { joined.lower with lower := next } } := by
  have lower : (networkTakes R MB).pull joined.lower tick =
      ok (.Nothing, { joined.lower with lower := next }) := by
    rcases joined with ⟨⟨link, ip, pending⟩, upper, outer⟩
    exact network_pull_nothing_of_link_pull (ip := ip) (inner := pending) pull
  exact Reach.call (now := tick) (q := .inr (.pull tick)) (x := .inr true)
    prior ⟨_, lower⟩ (chainIdleApi.call_idle_pull lower)

/-- The open poll API discharges both idle and ordinary report replay.
The failure callback remains the replay of its actual native drain. -/
theorem prefixReplay_with_addressed_pulls {initial : Layers} {deviceMtu : U32}
    (failed : FailedV6ReportHook (R := R) (MB := MB) tcp udp (openPollApi tcp udp deviceMtu) initial) :
    PrefixReplay tcp udp (openPollApi tcp udp deviceMtu) initial where
  reportFailedV6 := failed
  idleLink := idle_link_pull_reaches
  transportReports := pull_transports_addressed_reaches

#print axioms pull_transports_addressed_reaches
#print axioms idle_link_pull_reaches
#print axioms prefixReplay_with_addressed_pulls

end StackGlue.Poll
