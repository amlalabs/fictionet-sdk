import StackProofs.Top.Glue.PollNativeTransportClockCache
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! Native poll-clock IPv6 route-cache freshness across the full egress
scheduler (`tcp_turn`, `udp_turn`, `turn`, `egressRound`, `UntilRun`,
`UntilBlockedRun`, `ResumeRun`, `egress_for_queues`, `egress_loop`, and
`finish_frame_cycle`). Every reached transport header read site is recorded at
the poll clock, while a `Full` opening lower drain has zero transport header
reads (`reads = []`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-! ## Section 1: Transport turns (`tcp_turn`, `udp_turn`, `turn`) -/

/-- Every finite `TcpTurnRun` preserves `last_now` and `IpPollClockReady`,
recording every reached native header read site at `s.stack.last_now`. -/
theorem tcp_turn_run_header_sites_and_fresh
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp ts udpMay s dev set sent s' dev' set' finalSent went)
    (ready : IpPollClockReady s.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.stack.last_now) ∧
      s'.stack.last_now = s.stack.last_now ∧
      IpPollClockReady s'.stack := by
  induction run with
  | stop _ step =>
    obtain ⟨reads, hReads, _, hNow, hReady⟩ :=
      tcp_step_header_sites_and_clock_fresh isIp driver tcp udp step ready
    exact ⟨reads, hReads, hNow, hReady⟩
  | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    obtain ⟨reads, hReads, _, hNow, hReady⟩ :=
      tcp_step_header_sites_and_clock_fresh isIp driver tcp udp step ready
    exact ⟨reads, hReads, hNow, hReady⟩
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    obtain ⟨r1, hR1, _, hNow1, hReady1⟩ :=
      tcp_step_header_sites_and_clock_fresh isIp driver tcp udp step ready
    obtain ⟨r2, hR2, hNow2, hReady2⟩ := ih hReady1
    refine ⟨r1 ++ r2, ?_, hNow2.trans hNow1, hReady2⟩
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hR1 r h1
    · exact (hR2 r h2).trans hNow1

/-- `InterfaceOf.tcp_turn` preserves `last_now` and `IpPollClockReady`,
recording every reached native header read site at `s.stack.last_now`. -/
theorem tcp_turn_header_sites_and_fresh
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {udpMay changed marked : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (turn : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s ts dev set udpMay changed =
      ok (went, s', dev', set', marked))
    (ready : IpPollClockReady s.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.stack.last_now) ∧
      s'.stack.last_now = s.stack.last_now ∧
      IpPollClockReady s'.stack := by
  unfold iface.egress.InterfaceOf.tcp_turn at turn
  obtain ⟨⟨s1, dev1, set1, sent1, w1⟩, hloop, turn⟩ := Library.bind_ok_inv turn
  simp only [uncurry_apply_pair] at turn
  have hEq : s' = s1 := by
    cases w1 <;> (
      obtain ⟨_, _, turn⟩ := Library.bind_ok_inv turn
      simp only [ok.injEq, Prod.mk.injEq] at turn
      exact turn.2.1.symm)
  subst hEq
  exact tcp_turn_run_header_sites_and_fresh
    (tcp_turn_loop_to_run isIp driver tcp udp ts udpMay set s dev false _ hloop) ready

/-- Every finite `UdpTurnRun` preserves `last_now` and `IpPollClockReady`,
recording every reached native header read site at `s.stack.last_now`. -/
theorem udp_turn_run_header_sites_and_fresh
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp ts tcpDue s dev set sent s' dev' set' finalSent went)
    (ready : IpPollClockReady s.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.stack.last_now) ∧
      s'.stack.last_now = s.stack.last_now ∧
      IpPollClockReady s'.stack := by
  induction run with
  | stop _ step =>
    obtain ⟨reads, hReads, _, hNow, hReady⟩ :=
      udp_step_header_sites_and_clock_fresh isIp driver tcp udp step ready
    exact ⟨reads, hReads, hNow, hReady⟩
  | sentYield step _ =>
    obtain ⟨reads, hReads, _, hNow, hReady⟩ :=
      udp_step_header_sites_and_clock_fresh isIp driver tcp udp step ready
    exact ⟨reads, hReads, hNow, hReady⟩
  | sentMore step _ _ ih =>
    obtain ⟨r1, hR1, _, hNow1, hReady1⟩ :=
      udp_step_header_sites_and_clock_fresh isIp driver tcp udp step ready
    obtain ⟨r2, hR2, hNow2, hReady2⟩ := ih hReady1
    refine ⟨r1 ++ r2, ?_, hNow2.trans hNow1, hReady2⟩
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hR1 r h1
    · exact (hR2 r h2).trans hNow1

/-- `InterfaceOf.udp_turn` preserves `last_now` and `IpPollClockReady`,
recording every reached native header read site at `s.stack.last_now`. -/
theorem udp_turn_header_sites_and_fresh
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {tcpDue changed marked : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (turn : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s ts dev set tcpDue changed =
      ok (went, s', dev', set', marked))
    (ready : IpPollClockReady s.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.stack.last_now) ∧
      s'.stack.last_now = s.stack.last_now ∧
      IpPollClockReady s'.stack := by
  unfold iface.egress.InterfaceOf.udp_turn at turn
  obtain ⟨⟨s1, dev1, set1, sent1, w1⟩, hloop, turn⟩ := Library.bind_ok_inv turn
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at turn
  obtain ⟨-, rfl, -, -, -⟩ := turn
  exact udp_turn_run_header_sites_and_fresh
    (udp_turn_loop_to_run isIp driver tcp udp ts tcpDue set s dev false _ hloop) ready

/-- `InterfaceOf.turn` (both TCP-first and UDP-first orderings, including
`.Nothing` fallthrough to the second transport) records every reached native
header read site at `s.stack.last_now` and preserves `last_now` and
`IpPollClockReady`. -/
theorem turn_header_sites_and_fresh
    {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {pair : Bool × Bool} {changed marked : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set pair changed =
      ok (went, s', dev', set', marked))
    (ready : IpPollClockReady s.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.stack.last_now) ∧
      s'.stack.last_now = s.stack.last_now ∧
      IpPollClockReady s'.stack := by
  rcases pair with ⟨tcpDue, udpMay⟩
  unfold iface.egress.InterfaceOf.turn at turn
  obtain ⟨tcpFirst, _, turn⟩ := Library.bind_ok_inv turn
  cases tcpFirst with
  | true =>
    simp only [↓reduceIte] at turn
    obtain ⟨⟨s1, dev1, set1, ch1, first⟩, hFirst, turn⟩ := Library.bind_ok_inv turn
    simp only [uncurry_apply_pair] at turn
    have h1 : ∃ r1 : List (NativeHeaderReadSite R MB),
        (∀ r ∈ r1, r.pollClock = s.stack.last_now) ∧
        s1.stack.last_now = s.stack.last_now ∧ IpPollClockReady s1.stack := by
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, s2, _, _, _⟩, ht, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -, -, -, -⟩ := hFirst
        exact tcp_turn_header_sites_and_fresh ht ready
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -, -, -, -⟩ := hFirst
        exact ⟨[], by simp, rfl, ready⟩
    obtain ⟨r1, hR1, hNow1, hReady1⟩ := h1
    cases first with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at turn
      obtain ⟨-, rfl, -, -, -⟩ := turn
      exact ⟨r1, hR1, hNow1, hReady1⟩
    | Nothing =>
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at turn
        obtain ⟨r2, hR2, hNow2, hReady2⟩ := udp_turn_header_sites_and_fresh turn hReady1
        refine ⟨r1 ++ r2, ?_, hNow2.trans hNow1, hReady2⟩
        intro r hr
        rcases List.mem_append.mp hr with hA | hB
        · exact hR1 r hA
        · exact (hR2 r hB).trans hNow1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at turn
        obtain ⟨-, rfl, -, -, -⟩ := turn
        exact ⟨r1, hR1, hNow1, hReady1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at turn
    obtain ⟨⟨s1, dev1, set1, ch1, first⟩, hFirst, turn⟩ := Library.bind_ok_inv turn
    simp only [uncurry_apply_pair] at turn
    have h1 : ∃ r1 : List (NativeHeaderReadSite R MB),
        (∀ r ∈ r1, r.pollClock = s.stack.last_now) ∧
        s1.stack.last_now = s.stack.last_now ∧ IpPollClockReady s1.stack := by
      cases udpMay with
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, s2, _, _, _⟩, hu, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -, -, -, -⟩ := hFirst
        exact udp_turn_header_sites_and_fresh hu ready
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -, -, -, -⟩ := hFirst
        exact ⟨[], by simp, rfl, ready⟩
    obtain ⟨r1, hR1, hNow1, hReady1⟩ := h1
    cases first with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at turn
      obtain ⟨-, rfl, -, -, -⟩ := turn
      exact ⟨r1, hR1, hNow1, hReady1⟩
    | Nothing =>
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at turn
        obtain ⟨r2, hR2, hNow2, hReady2⟩ := tcp_turn_header_sites_and_fresh turn hReady1
        refine ⟨r1 ++ r2, ?_, hNow2.trans hNow1, hReady2⟩
        intro r hr
        rcases List.mem_append.mp hr with hA | hB
        · exact hR1 r hA
        · exact (hR2 r hB).trans hNow1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at turn
        obtain ⟨-, rfl, -, -, -⟩ := turn
        exact ⟨r1, hR1, hNow1, hReady1⟩

/-! ## Section 2: Egress rounds, `UntilRun`, and `UntilBlockedRun` -/

/-- A single `egressRound` (both `.next` and `.stop`, including the `.Retry`
lower step and renewed lower drain) records every reached native header read
site at `s.ifaceState.stack.last_now`, preserves `last_now`, `LowerStackReady`,
and `< U64.max`, and renews `IpPollClockReady` on every `.next` continuation
(and on `.stop` when the phase resumes). -/
theorem egress_round_header_sites_and_fresh
    {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {changed : Bool}
    {adv : EgressAdvance (EgressState R MB D TM UM TE UE B G C O U P Rows Addr)}
    (round : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv)
    (ready : IpPollClockReady s.ifaceState.stack) :
    match adv with
    | .next out _ =>
      ∃ reads : List (NativeHeaderReadSite R MB),
        (∀ r ∈ reads, r.pollClock = s.ifaceState.stack.last_now) ∧
        out.ifaceState.stack.last_now = s.ifaceState.stack.last_now ∧
        IpPollClockReady out.ifaceState.stack
    | .stop out _ ended =>
      ∃ reads : List (NativeHeaderReadSite R MB),
        (∀ r ∈ reads, r.pollClock = s.ifaceState.stack.last_now) ∧
        out.ifaceState.stack.last_now = s.ifaceState.stack.last_now ∧
        LowerStackReady out.ifaceState.stack ∧
        out.ifaceState.stack.last_now.val < U64.max ∧
        (ended.resumes = true → IpPollClockReady out.ifaceState.stack) := by
  unfold egressRound egressRoundBody at round
  obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨due, _, round⟩ := Library.bind_ok_inv round
  obtain ⟨⟨udpState, waits⟩, _, round⟩ := Library.bind_ok_inv round
  simp only [uncurry_apply_pair] at round
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at round
    obtain ⟨⟨went, s1, dev1, set1, ch1⟩, hTurn, round⟩ := Library.bind_ok_inv round
    simp only [uncurry_apply_pair] at round
    obtain ⟨reads, hReads, hNow1, hReady1⟩ := turn_header_sites_and_fresh hTurn ready
    cases went with
    | Sent =>
      cases Library.ok_inj round
      exact ⟨reads, hReads, hNow1, hReady1⟩
    | Nothing =>
      obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
      cases Library.ok_inj round
      exact ⟨reads, hReads, hNow1, hReady1.lowerReady, hReady1.clockBound, fun _ => hReady1⟩
    | Full =>
      cases Library.ok_inj round
      exact ⟨reads, hReads, hNow1, hReady1.lowerReady, hReady1.clockBound, fun hc => (by cases hc)⟩
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, hLow, round⟩ := Library.bind_ok_inv round
      simp only [uncurry_apply_pair] at round
      cases lower with
      | Retry =>
        exact (lower_step_not_retry driver now _ _ _ _ hLow).elim
      | Nothing =>
        cases Library.ok_inj round
        obtain ⟨hNow2, hReady2⟩ :=
          IpPollClockReady.of_lower_step_nothing hLow hReady1.lowerReady hReady1.clockBound
        exact ⟨reads, hReads, hNow2.trans hNow1, hReady2.lowerReady, hReady2.clockBound,
          fun _ => hReady2⟩
      | Full =>
        obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
        cases Library.ok_inj round
        obtain ⟨hLower2, hNow2⟩ := lower_step_keeps_ready hLow hReady1.lowerReady
        exact ⟨reads, hReads, hNow2.trans hNow1, hLower2,
          by rw [hNow2]; exact hReady1.clockBound, fun hc => (by cases hc)⟩
      | Sent =>
        obtain ⟨hLower2, hNow2⟩ := lower_step_keeps_ready hLow hReady1.lowerReady
        have hBound2 : st2.last_now.val < U64.max := by rw [hNow2]; exact hReady1.clockBound
        obtain ⟨⟨continues, s3, dev3, ch3⟩, hDrain, round⟩ := Library.bind_ok_inv round
        simp only [uncurry_apply_pair] at round
        obtain ⟨_, _, round⟩ := Library.bind_ok_inv round
        cases continues with
        | false =>
          cases Library.ok_inj round
          obtain ⟨hLower3, hNow3⟩ := lower_drain_keeps_ready (lower_drain_to_run hDrain) hLower2
          exact ⟨reads, hReads, hNow3.trans (hNow2.trans hNow1), hLower3,
            by rw [hNow3]; exact hBound2, fun hc => (by cases hc)⟩
        | true =>
          cases Library.ok_inj round
          obtain ⟨hNow3, hReady3⟩ := IpPollClockReady.of_lower_drain_true hDrain hLower2 hBound2
          exact ⟨reads, hReads, hNow3.trans (hNow2.trans hNow1), hReady3⟩
  · simp only [enabled, Bool.false_eq_true, ↓reduceIte] at round
    cases Library.ok_inj round
    exact ⟨[], by simp, rfl, ready.lowerReady, ready.clockBound, fun _ => ready⟩

/-- Every finite `UntilRun` of `egressRound` starting from `IpPollClockReady`
records every reached native header read site at `s.ifaceState.stack.last_now`
and preserves `last_now`, `LowerStackReady`, and `< U64.max`. -/
theorem until_run_header_sites_and_fresh
    {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp)
      s before out changed ended)
    (ready : IpPollClockReady s.ifaceState.stack) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = s.ifaceState.stack.last_now) ∧
      out.ifaceState.stack.last_now = s.ifaceState.stack.last_now ∧
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.stack.last_now.val < U64.max ∧
      (ended.resumes = true → IpPollClockReady out.ifaceState.stack) := by
  induction run with
  | stop done =>
    exact egress_round_header_sites_and_fresh done ready
  | next advanced _ ih =>
    obtain ⟨r1, hR1, hNow1, hReady1⟩ := egress_round_header_sites_and_fresh advanced ready
    obtain ⟨r2, hR2, hNow2, hLower2, hBound2, hRes2⟩ := ih hReady1
    refine ⟨r1 ++ r2, ?_, hNow2.trans hNow1, hLower2, hBound2, hRes2⟩
    intro r hr
    rcases List.mem_append.mp hr with hA | hB
    · exact hR1 r hA
    · exact (hR2 r hB).trans hNow1

/-- A `Full` opening lower drain in `UntilBlockedRun`, and the end of the overdue
reassemblies after it, perform zero transport header reads (`reads = []`) and
preserve `LowerStackReady`, `last_now`, and `< U64.max`. -/
theorem until_blocked_full_no_header_reads
    {driver : device.Device D} {now : time.Instant}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {stack : Stack R MB} {ip : StackEffect.StackIp R MB} {dev : D} {before changed : Bool}
    (lower : LowerDrain driver now start.ifaceState.stack start.dev before stack dev false changed)
    (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) stack.ip stack.last_now = ok ip)
    (ready : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    let reads : List (NativeHeaderReadSite R MB) := []
    reads = [] ∧
    stack.last_now = start.ifaceState.stack.last_now ∧
    LowerStackReady { stack with ip } ∧
    stack.last_now.val < U64.max := by
  obtain ⟨hLower, hNow⟩ := lower_drain_keeps_ready lower ready
  exact ⟨rfl, hNow, hLower.expire ended, by rw [hNow]; exact clockBound⟩

/-- Every `UntilBlockedRun` starting from `LowerStackReady` + `< U64.max`
(with no prior cache-freshness assumption!) either ends immediately on a `Full`
lower drain with `reads = []` or drains to `IpPollClockReady` and records every
reached native header read site at `start.ifaceState.stack.last_now`. -/
theorem until_blocked_run_header_sites_and_fresh
    {isIp udpEmpty tcpIdle : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (ready : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = start.ifaceState.stack.last_now) ∧
      out.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.stack.last_now.val < U64.max := by
  refine run.keeps (fun run => ?_) fun _ kept => kept
  cases run with
  | full lower ended =>
    obtain ⟨_, hNow, hLower, hBound⟩ := until_blocked_full_no_header_reads lower ended ready clockBound
    exact ⟨[], by simp, hNow, hLower, hBound⟩
  | ready lower turns =>
    obtain ⟨hNow1, hReady1⟩ :=
      IpPollClockReady.of_lower_drain_run_true lower ready clockBound rfl
    obtain ⟨reads, hReads, hNow2, hLower2, hBound2, _⟩ :=
      until_run_header_sites_and_fresh turns hReady1
    refine ⟨reads, ?_, hNow2.trans hNow1, hLower2, hBound2⟩
    intro r hr
    exact (hReads r hr).trans hNow1

/-! ## Section 3: Resume loop, `egress_for_queues`, `egress_loop`, `finish_frame_cycle` -/

/-- Every `ResumeRun` records every reached native header read site at
`start.ifaceState.stack.last_now` and preserves `LowerStackReady`, `last_now`,
and `< U64.max`. -/
theorem resume_run_header_sites_and_fresh
    {isIp : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start finish : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    (run : ResumeRun driver now tcp udp isIp start finish)
    (ready : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = start.ifaceState.stack.last_now) ∧
      finish.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      LowerStackReady finish.ifaceState.stack ∧
      finish.ifaceState.stack.last_now.val < U64.max := by
  induction run with
  | stop pulled phase =>
    obtain ⟨pulledReady, sameNow, _⟩ := pull_phase_keeps_ready tcp udp pulled ready
    obtain ⟨reads, at_, now_, rest⟩ :=
      until_blocked_run_header_sites_and_fresh phase pulledReady (sameNow ▸ clockBound)
    exact ⟨reads, fun r hr => (at_ r hr).trans sameNow, now_.trans sameNow, rest⟩
  | again pulled phase _ ih =>
    obtain ⟨pulledReady, sameNow, _⟩ := pull_phase_keeps_ready tcp udp pulled ready
    obtain ⟨first, at_, now_, midReady, midBound⟩ :=
      until_blocked_run_header_sites_and_fresh phase pulledReady (sameNow ▸ clockBound)
    obtain ⟨second, later, now', rest⟩ := ih midReady midBound
    have same := now_.trans sameNow
    refine ⟨first ++ second, fun r hr => ?_, now'.trans same, rest⟩
    exact (List.mem_append.mp hr).elim (fun h => (at_ r h).trans sameNow) fun h => (later r h).trans same

/-- Every `EgressLoopRun` records every reached native header read site at
`start.ifaceState.stack.last_now` and preserves `LowerStackReady`, `last_now`,
and `< U64.max`, with no prior cache-freshness assumption. -/
theorem egress_loop_run_header_sites_and_fresh
    {isIp udpEmpty : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (ready : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = start.ifaceState.stack.last_now) ∧
      out.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.stack.last_now.val < U64.max := by
  obtain ⟨tcpIdle, mid, resume, _, phase, rest⟩ := run
  obtain ⟨r1, hR1, hNow1, hLower1, hBound1⟩ :=
    until_blocked_run_header_sites_and_fresh phase ready clockBound
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    subst rest
    exact ⟨r1, hR1, hNow1, hLower1, hBound1⟩
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨r2, hR2, hNow2, hLower2, hBound2⟩ :=
      resume_run_header_sites_and_fresh rest hLower1 hBound1
    refine ⟨r1 ++ r2, ?_, hNow2.trans hNow1, hLower2, hBound2⟩
    intro r hr
    rcases List.mem_append.mp hr with hA | hB
    · exact hR1 r hA
    · exact (hR2 r hB).trans hNow1

/-- `InterfaceOf.egress_loop` records every reached native header read site at
`start.ifaceState.stack.last_now` and preserves `LowerStackReady`, `last_now`,
and `< U64.max`. -/
theorem egress_loop_header_sites_and_fresh
    {isIp udpEmpty : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {before changed : Bool}
    (loop : iface.egress.InterfaceOf.egress_loop isIp driver tcp udp
      start.ifaceState now start.dev start.sockets before udpEmpty = ok (changed, out.toTuple))
    (ready : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = start.ifaceState.stack.last_now) ∧
      out.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.stack.last_now.val < U64.max :=
  egress_loop_run_header_sites_and_fresh (egress_loop_iff.mp loop) ready clockBound

/-- `InterfaceOf.finish_frame_cycle` records every reached native header read
site at `start.ifaceState.stack.last_now` and preserves `LowerStackReady`,
`last_now`, and `< U64.max`. -/
theorem finish_frame_cycle_header_sites_and_fresh
    {isIp udpEmpty : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {received : Bool} {answer : iface.PollResult}
    (fin : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple))
    (ready : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = start.ifaceState.stack.last_now) ∧
      out.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.stack.last_now.val < U64.max := by
  obtain ⟨mid, _, _, loop, _, _, hIface, _⟩ := finish_frame_cycle_iff.mp fin
  obtain ⟨reads, hReads, hNow, hLower, hBound⟩ :=
    egress_loop_run_header_sites_and_fresh loop ready clockBound
  rw [hIface] at hNow hLower hBound
  exact ⟨reads, hReads, hNow, hLower, hBound⟩

#print axioms tcp_turn_run_header_sites_and_fresh
#print axioms tcp_turn_header_sites_and_fresh
#print axioms udp_turn_run_header_sites_and_fresh
#print axioms udp_turn_header_sites_and_fresh
#print axioms turn_header_sites_and_fresh
#print axioms egress_round_header_sites_and_fresh
#print axioms until_run_header_sites_and_fresh
#print axioms until_blocked_full_no_header_reads
#print axioms until_blocked_run_header_sites_and_fresh
#print axioms resume_run_header_sites_and_fresh
#print axioms egress_loop_run_header_sites_and_fresh
#print axioms egress_loop_header_sites_and_fresh
#print axioms finish_frame_cycle_header_sites_and_fresh

end StackGlue.Poll
