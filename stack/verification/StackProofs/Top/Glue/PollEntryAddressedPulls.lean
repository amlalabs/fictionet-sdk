import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollEntryUdpCalls
import StackProofs.Top.Glue.PollEntryMaintenance
import StackProofs.Top.Glue.PollTcpReportRows

/-! Replay the prefix report drains at their actual transport addresses.
An empty TCP report does not run an unrequested UDP pull. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes ipTakes linkTakes linkTold ipLearns)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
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
      (deviceMtu := deviceMtu) steps).withScheduleCalls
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
        (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu) udpSteps).withScheduleCalls
    exact reached.append calls

private theorem tcp_report_steps_by_rows
    (law : RowsLawful TcpRows)
    {tick : U64} {before after : fictionet_layer_tcp.Tcp TM B G C O} {reports : List _}
    (steps : TcpPullSteps Tcp tick before reports after) :
    ∀ {other : C}, RowsAgree TcpRows before.rows other →
      ∃ written, TcpPullSteps Tcp tick { before with rows := other } reports { after with rows := written } ∧
        RowsAgree TcpRows after.rows written := by
  induction steps with
  | nil =>
    intro other same
    exact ⟨other, .nil _, same⟩
  | cons read _ ih =>
    intro other same
    obtain ⟨written, pull, agreed⟩ := tcp_pull_rows law same read
    obtain ⟨last, rest, kept⟩ := ih agreed
    exact ⟨last, .cons pull rest, kept⟩

/-- Replay the same TCP reports from the two row views, including the last
empty read, and run the UDP drain only when the native pull did. -/
theorem pull_transports_addressed_reaches_by_rows
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {before after : Socks}
    {control : Control} {deviceMtu : U32}
    (rows : RowsLawful TcpRows)
    (prior : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (run : sockets.upper.SocketSet.pull_transports tcp udp before s.stack.last_now = ok after) :
    ∃ final, PollReach tcp udp (openPollApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows s after control final := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨pulled, drained⟩, tcpPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, steps⟩ := tcp_pull_run_steps (tcp_pull_reports_to_run tcp tcpPull).1
  obtain ⟨tcpOut, reported, run⟩ := Library.bind_ok_inv run
  have sameHost : tcpOut.host = drained.host := by
    cases pulled <;> (cases Library.ok_inj reported; rfl)
  rw [← sameHost] at steps
  obtain ⟨written, reads, agreed⟩ := tcp_report_steps_by_rows rows steps related.1
  have joinedTcp : joined.upper.first = { before.tcp.host with rows := joined.upper.first.rows } :=
    congrArg (fun j : Layers => j.upper.first) related.2
  rw [← joinedTcp] at reads
  let middle : Layers := { joined with upper := { joined.upper with first := { tcpOut.host with rows := written } } }
  have calls : PollReach tcp udp (openPollApi tcp udp deviceMtu) joined middle :=
    (tcp_report_pulls_reach_joined
      (udpApi := UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp)) reads).withScheduleCalls
  have middleRel : RelatedByRows TcpRows s { before with tcp := tcpOut } control middle := by
    refine ⟨agreed, ?_⟩
    dsimp only [middle]
    rw [related.2]
    rfl
  have reached := prior.append calls
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    simp only [↓reduceIte, ok.injEq] at run
    subst after
    exact ⟨middle, reached, middleRel⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨udpOut, udpPull, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨udpSteps, _⟩ := udp_pull_all_to_run udp udpPull
    have sameUdp : middle.upper.second = before.udp.udp :=
      congrArg (fun j : Layers => j.upper.second) middleRel.2
    rw [← sameUdp] at udpSteps
    have more : PollReach tcp udp (openPollApi tcp udp deviceMtu) middle
        { middle with upper := { middle.upper with second := udpOut.udp } } :=
      (udp_report_pulls_reach_joined
        (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu) udpSteps).withScheduleCalls
    refine ⟨_, reached.append more, agreed, ?_⟩
    conv_lhs => rw [middleRel.2]
    rfl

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
    prior ⟨_, lower⟩ (chainScheduleApi.call_idle_pull lower)

/-- The link report hands the resolution failure to both transports.
UDP drains the resulting send errors before either transport is unblocked. -/
theorem failed_v6_report_reaches {initial : Layers} {deviceMtu : U32}
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    FailedV6ReportHook (R := R) (MB := MB) tcp udp (openPollApi tcp udp deviceMtu) initial := by
  intro l0 l1 i0 i1 i2 s middle after control turn now hop rec
    _ _ _ prior pull delivered read _ _ _ callback resume
  let before : Layers := ⟨⟨l0, i0, control.networkPending⟩,
    socketPair s turn control.holder, control.transportPending⟩
  let lower : Network R MB := ⟨l1, i2, control.networkPending⟩
  have netPull : (networkTakes R MB).pull before.lower now =
      ok (.Taken, ⟨l1, i1, control.networkPending⟩) :=
    chain_pull_up_done (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes linkTold
      (ipLearns R MB) pull (deliver_link_up_notice_true_to_arrive delivered) rfl
  have netRead : (networkTakes R MB).LayerInst.take_failed_v6
      ⟨l1, i1, control.networkPending⟩ = ok (some hop, lower) :=
    chain_take_failed_v6 (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes linkTold
      (ipLearns R MB) read
  obtain ⟨pair, failed, reports⟩ := socket_failure_then_udp_calls
    (tcp := tcp) (udp := udp)
    (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
    entries turn control.holder lower control.transportPending callback
  have notified : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial
      ⟨lower, pair, control.transportPending⟩ :=
    Reach.call (now := now) (q := .inr (.failedPull now)) (x := .inr true)
      (show PollReach tcp udp (openPollApi tcp udp deviceMtu) initial before from prior)
      ⟨_, hop, _, netPull, netRead⟩ (chainScheduleApi.call_failed_pull netPull netRead failed)
  have drained := notified.append reports.withScheduleCalls
  have unblocked := (pair_unblocked_socket_eq tcp udp turn control.holder resume).1
  exact Reach.call (now := now) (q := .inr .unblock) (x := .inr true)
    drained trivial (chainScheduleApi.call_unblock unblocked)

/-- Replay the native link and transport drains from the UDP entry storage law. -/
theorem prefixReplay_with_addressed_pulls {initial : Layers} {deviceMtu : U32}
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) :
    PrefixReplay tcp udp (openPollApi tcp udp deviceMtu) initial where
  reportFailedV6 := failed_v6_report_reaches entries
  idleLink := idle_link_pull_reaches
  transportReports := pull_transports_addressed_reaches

/-- The concrete poll alphabet supplies the entry replay. Only the three
configuration operations require separate bridge receipts. -/
theorem PrefixLive.of_open_poll_operations {initial : Layers} {deviceMtu : U32}
    (tcpRows : Machines.Storage.RowsLawful
      (Tcp).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (udpRows : Machines.Storage.RowsLawful (Udp).fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (operations : PrefixOperations tcp udp (openPollApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollApi tcp udp deviceMtu) initial))) :
    PrefixConfigBridge tcp udp (openPollApi tcp udp deviceMtu) initial
      (PrefixLive tcp udp (PollReach tcp udp (openPollApi tcp udp deviceMtu) initial)) :=
  PrefixLive.of_operations tcpRows udpRows entries
    (prefixReplay_with_addressed_pulls entries) operations

#print axioms pull_transports_addressed_reaches
#print axioms pull_transports_addressed_reaches_by_rows
#print axioms idle_link_pull_reaches
#print axioms failed_v6_report_reaches
#print axioms prefixReplay_with_addressed_pulls
#print axioms PrefixLive.of_open_poll_operations

end StackGlue.Poll
