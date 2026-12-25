import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! Pure native `LowerStackReady` preservation across full egress turns, rounds
(including `.Retry` followed by lower steps and `LowerDrain`), `UntilRun`,
`UntilBlockedRun`, `ResumeRun`, `EgressLoopRun`, and full public
`InterfaceOf.poll` (composing the constructor boundary
`stack_new_lowerStackReady` / `iface_new_lowerStackReady` and the full
pre-egress prefix `poll_before_egress_keeps_ready`).

This module establishes the three pure native readiness legs (`link_due`,
`link.now ≤ last_now`, `ip.host.now ≤ last_now`) unconditionally, with no
`PollReach` claim on `.Retry` intermediates, no device transmit-grant laws,
and no `LayerStatesLive` obligations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-! ## Section 1: TCP and UDP turns -/

/-- Every `TcpTurnRun` preserves `LowerStackReady`, `now`, and `stack.last_now`
unconditionally. -/
theorem tcp_turn_run_keeps_ready {isIp udpMay : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp ts udpMay s dev set sent s' dev' set' finalSent went)
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    exact tcp_step_keeps_ready isIp driver tcp udp step hr
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    obtain ⟨hr1, hn1, hl1⟩ := tcp_step_keeps_ready isIp driver tcp udp step hr
    obtain ⟨hr2, hn2, hl2⟩ := ih hr1
    exact ⟨hr2, hn2.trans hn1, hl2.trans hl1⟩

/-- Every returned `InterfaceOf.tcp_turn` preserves `LowerStackReady`, `now`,
and `stack.last_now` unconditionally. -/
theorem tcp_turn_keeps_ready {isIp : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s ts dev set udpMay changed =
      ok (went, s', dev', set', marked))
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  obtain ⟨_, _, _, hRun, _⟩ := tcp_turn_to_run hTurn
  exact tcp_turn_run_keeps_ready hRun hr

/-- Every `UdpTurnRun` preserves `LowerStackReady`, `now`, and `stack.last_now`
unconditionally. -/
theorem udp_turn_run_keeps_ready {isIp tcpDue : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp ts tcpDue s dev set sent s' dev' set' finalSent went)
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step | sentYield step _ =>
    exact udp_step_keeps_ready isIp driver tcp udp step hr
  | sentMore step _ _ ih =>
    obtain ⟨hr1, hn1, hl1⟩ := udp_step_keeps_ready isIp driver tcp udp step hr
    obtain ⟨hr2, hn2, hl2⟩ := ih hr1
    exact ⟨hr2, hn2.trans hn1, hl2.trans hl1⟩

/-- Every returned `InterfaceOf.udp_turn` preserves `LowerStackReady`, `now`,
and `stack.last_now` unconditionally. -/
theorem udp_turn_keeps_ready {isIp : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {tcpDue changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s ts dev set tcpDue changed =
      ok (went, s', dev', set', marked))
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  obtain ⟨_, hRun, _⟩ := udp_turn_to_run hTurn
  exact udp_turn_run_keeps_ready hRun hr

/-! ## Section 2: `InterfaceOf.turn`, `egressRound`, and `EgressLoopRun` -/

/-- Every returned `InterfaceOf.turn` preserves `LowerStackReady`, `now`, and
`stack.last_now` unconditionally. -/
theorem turn_keeps_ready {isIp : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked))
    (hr : LowerStackReady s.stack) :
    LowerStackReady s'.stack ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.turn at hTurn
  obtain ⟨firstTcp, _, hTurn⟩ := Library.bind_ok_inv hTurn
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : LowerStackReady s1.stack ∧ s1.now = s.now ∧ s1.stack.last_now = s.stack.last_now := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst; exact ⟨hr, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, s2, _, _, _⟩, hTcp, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst
        exact tcp_turn_keeps_ready hTcp hr
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hTurn; obtain ⟨-, rfl, -⟩ := hTurn; exact h1
    | Nothing =>
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTurn
        obtain ⟨-, rfl, -⟩ := hTurn; exact h1
      | true =>
        simp only [↓reduceIte] at hTurn
        obtain ⟨h2, hn2, hl2⟩ := udp_turn_keeps_ready hTurn h1.1
        exact ⟨h2, hn2.trans h1.2.1, hl2.trans h1.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : LowerStackReady s1.stack ∧ s1.now = s.now ∧ s1.stack.last_now = s.stack.last_now := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst; exact ⟨hr, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, s2, _, _, _⟩, hUdp, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst
        exact udp_turn_keeps_ready hUdp hr
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hTurn; obtain ⟨-, rfl, -⟩ := hTurn; exact h1
    | Nothing =>
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTurn
        obtain ⟨-, rfl, -⟩ := hTurn; exact h1
      | true =>
        simp only [↓reduceIte] at hTurn
        obtain ⟨h2, hn2, hl2⟩ := tcp_turn_keeps_ready hTurn h1.1
        exact ⟨h2, hn2.trans h1.2.1, hl2.trans h1.2.2⟩

/-- Every returned `egressRound` (including the `.Retry` branch into its lower
step and `LowerDrain`) preserves `LowerStackReady`, `now`, and `stack.last_now`
unconditionally. -/
theorem egress_round_keeps_ready {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : State} {changed : Bool} {adv : EgressAdvance State}
    (hRound : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv)
    (hr : LowerStackReady s.ifaceState.stack) :
    match adv with
    | .next out _ =>
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.now = s.ifaceState.now ∧
      out.ifaceState.stack.last_now = s.ifaceState.stack.last_now
    | .stop out _ _ =>
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.now = s.ifaceState.now ∧
      out.ifaceState.stack.last_now = s.ifaceState.stack.last_now := by
  unfold egressRound egressRoundBody at hRound
  obtain ⟨_, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨due, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨⟨_, waits⟩, _, hRound⟩ := Library.bind_ok_inv hRound
  simp only [Std.uncurry_apply_pair] at hRound
  by_cases hAct : (due || waits) = true
  · rw [ite_eq_left hAct] at hRound
    obtain ⟨⟨went, iface1, dev1, ss1, marked1⟩, hTurn, hRound⟩ := Library.bind_ok_inv hRound
    simp only [Std.uncurry_apply_pair] at hRound
    obtain ⟨h1, hn1, hl1⟩ := turn_keeps_ready hTurn hr
    cases went with
    | Sent | Full =>
      cases Library.ok_inj hRound; exact ⟨h1, hn1, hl1⟩
    | Nothing =>
      obtain ⟨_, _, hRound⟩ := Library.bind_ok_inv hRound
      cases Library.ok_inj hRound; exact ⟨h1, hn1, hl1⟩
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, hLow, hRound⟩ := Library.bind_ok_inv hRound
      simp only [Std.uncurry_apply_pair] at hRound
      obtain ⟨hr2, hl2⟩ := lower_step_keeps_ready hLow h1
      have h2 : LowerStackReady ({ iface1 with stack := st2 } : iface.InterfaceOf R MB).stack ∧
          ({ iface1 with stack := st2 } : iface.InterfaceOf R MB).now = s.ifaceState.now ∧
          ({ iface1 with stack := st2 } : iface.InterfaceOf R MB).stack.last_now = s.ifaceState.stack.last_now :=
        ⟨hr2, hn1, hl2.trans hl1⟩
      cases lower with
      | Retry | Nothing =>
        cases Library.ok_inj hRound; exact h2
      | Full =>
        obtain ⟨_, pulled, hRound⟩ := Library.bind_ok_inv hRound
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          (cases Library.ok_inj hRound; exact h2)
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, hDrain, hRound⟩ := Library.bind_ok_inv hRound
        simp only [Std.uncurry_apply_pair] at hRound
        have hDrainRun := lower_drain_to_run hDrain
        have hFrame : { ({ iface1 with stack := st2 } : iface.InterfaceOf R MB) with
            stack := iface3.stack } = iface3 := by
          have same := Library.ok_inj ((lower_drain_of_run hDrainRun).symm.trans hDrain)
          exact congrArg (fun r => r.2.1) same
        obtain ⟨hr3, hl3⟩ := lower_drain_keeps_ready hDrainRun h2.1
        have h3 : LowerStackReady iface3.stack ∧ iface3.now = s.ifaceState.now ∧
            iface3.stack.last_now = s.ifaceState.stack.last_now := by
          rw [← hFrame]
          exact ⟨hr3, h2.2.1, hl3.trans h2.2.2⟩
        obtain ⟨_, pulled, hRound⟩ := Library.bind_ok_inv hRound
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          cases continues <;> (cases Library.ok_inj hRound; exact h3)
  · rw [ite_eq_right hAct] at hRound
    cases Library.ok_inj hRound; exact ⟨hr, rfl, rfl⟩

/-- Every `UntilRun` preserves `LowerStackReady`, `now`, and `stack.last_now`
unconditionally. -/
theorem until_run_keeps_ready {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool} {ended : EgressEnd}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended)
    (hr : LowerStackReady start.ifaceState.stack) :
    LowerStackReady out.ifaceState.stack ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  induction run with
  | stop ran => exact egress_round_keeps_ready ran hr
  | next ran _ ih =>
    obtain ⟨h1, hn1, hl1⟩ := egress_round_keeps_ready ran hr
    obtain ⟨h2, hn2, hl2⟩ := ih h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

/-- IP's clock is not after the call time of a ready stack at a public instant. -/
theorem LowerStackReady.ip_call_clock {s : Stack R MB} (ready : LowerStackReady s)
    (atMost : s.last_now ≤ facade.MAX_INSTANT_MS) : s.ip.host.now.val ≤ Machines.callTime s.last_now := by
  have most : s.last_now.val ≤ facade.MAX_INSTANT_MS.val := atMost
  have maxEq : facade.MAX_INSTANT_MS.val = 9223372036854775 := by unfold facade.MAX_INSTANT_MS; decide
  have wide : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have own : s.ip.host.now.val ≤ s.last_now.val := ready.ipClock
  unfold Machines.callTime
  omega

theorem boundedReady_expires :
    StackReadyExpires (R := R) (MB := MB)
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) :=
  fun ready ended => ⟨ready.1.ip_call_clock ready.2, ready.1.expire ended, ready.2⟩

/-- Every `UntilBlockedRun` preserves `LowerStackReady`, `now`, and
`stack.last_now` unconditionally. -/
theorem until_blocked_keeps_ready {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (hr : LowerStackReady start.ifaceState.stack) :
    LowerStackReady out.ifaceState.stack ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  refine run.keeps (fun run => ?_) fun _ kept => kept
  cases run with
  | full lower ended =>
    obtain ⟨hr1, hl1⟩ := lower_drain_keeps_ready lower hr
    exact ⟨hr1.expire ended, rfl, hl1⟩
  | ready lower turns =>
    obtain ⟨hr1, hl1⟩ := lower_drain_keeps_ready lower hr
    obtain ⟨hr2, hn2, hl2⟩ := until_run_keeps_ready turns hr1
    exact ⟨hr2, hn2, hl2.trans hl1⟩

/-- Every `ResumeRun` preserves `LowerStackReady`, `now`, and `stack.last_now`
unconditionally. -/
theorem resume_run_keeps_ready {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    (hr : LowerStackReady start.ifaceState.stack) :
    LowerStackReady out.ifaceState.stack ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  induction run with
  | @stop st _ ready _ _ phase =>
    have h := until_blocked_keeps_ready
      (egress_phase_to_run (start := { st with sockets := ready }) phase) hr
    exact h
  | @again st _ _ ready _ _ phase _ ih =>
    obtain ⟨h1, hn1, hl1⟩ := until_blocked_keeps_ready
      (egress_phase_to_run (start := { st with sockets := ready }) phase) hr
    obtain ⟨h2, hn2, hl2⟩ := ih h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

/-- Every returned `EgressLoopRun` preserves `LowerStackReady`, `now`, and
`stack.last_now` unconditionally. -/
theorem egress_loop_keeps_ready {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (hr : LowerStackReady start.ifaceState.stack) :
    LowerStackReady out.ifaceState.stack ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  obtain ⟨_, _, resume, _, blocking, tail⟩ := run
  obtain ⟨h1, hn1, hl1⟩ := until_blocked_keeps_ready blocking hr
  cases resume with
  | false =>
    cases tail; exact ⟨h1, hn1, hl1⟩
  | true =>
    obtain ⟨h2, hn2, hl2⟩ := resume_run_keeps_ready tail h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

/-! ## Section 3: Explicit initial readiness bridge and full public poll -/

/-- Exact initial native readiness bridge beyond `PollIfaceInvariants`:
`PollIfaceInvariants` carries `linkDue`, so adding the two native clock bounds
`link.now ≤ last_now` and `ip.host.now ≤ last_now` (discharged at construction
by `stack_new_lowerStackReady` / `iface_new_lowerStackReady` and preserved
across every poll by `poll_keeps_lowerStackReady`) yields full
`LowerStackReady`. -/
theorem lowerStackReady_of_pollIfaceInvariants {s : iface.InterfaceOf R MB}
    (hInv : PollIfaceInvariants s)
    (hLinkClock : s.stack.link.now.val ≤ s.stack.last_now.val)
    (hIpClock : s.stack.ip.host.now.val ≤ s.stack.last_now.val) :
    LowerStackReady s.stack :=
  ⟨hInv.linkDue, hLinkClock, hIpClock⟩

/-- Full public `InterfaceOf.poll` preserves `LowerStackReady` unconditionally
across all pre-egress branches (including `routes_due`/`Stack.configure`,
`sync_sockets_slow`, and `acquisition_poll`) and the full egress loop, while
monotonically advancing `stack.last_now`. -/
theorem poll_keeps_lowerStackReady
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (hPoll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple))
    (hr : LowerStackReady start.ifaceState.stack) :
    LowerStackReady out.ifaceState.stack ∧
    start.ifaceState.stack.last_now.val ≤ out.ifaceState.stack.last_now.val := by
  obtain ⟨input, mid, _, _, hPre, hEgress, _, _, hIfaceEq, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).mp hPoll
  obtain ⟨hr1, hle1⟩ := poll_before_egress_keeps_ready driver tcp udp hPre hr
  obtain ⟨hr2, _, hl2⟩ := egress_loop_keeps_ready hEgress hr1
  rw [← hIfaceEq]
  exact ⟨hr2, by rw [hl2]; exact hle1⟩

end StackGlue.Poll
