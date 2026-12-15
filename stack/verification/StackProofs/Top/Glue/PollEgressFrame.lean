import StackProofs.Top.Glue.PollEgressFrameSteps
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! Unconditional preservation of `PollIfaceInvariants` (`lastNowLeMax`,
`clockMicros`, `linkDue`), `ifaceState.now`, and `ifaceState.stack.last_now`
across `InterfaceOf.turn` and `EgressLoopRun`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

private theorem lower_drain_keeps_due {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked)
    (hd : StackDueOk s) :
    out.last_now = s.last_now ∧ StackDueOk out := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_keeps_due step hd
  | sent step _ ih =>
    obtain ⟨hn1, hd1⟩ := lower_step_keeps_due step hd
    obtain ⟨hn2, hd2⟩ := ih hd1
    exact ⟨hn2.trans hn1, hd2⟩

private theorem tcp_turn_run_keeps_iface_invariants {isIp udpMay : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp ts udpMay s dev set sent s' dev' set' finalSent went)
    (hInv : PollIfaceInvariants s) :
    PollIfaceInvariants s' ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    exact tcp_step_keeps_iface_invariants isIp driver tcp udp step hInv
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    obtain ⟨h1, hn1, hl1⟩ := tcp_step_keeps_iface_invariants isIp driver tcp udp step hInv
    obtain ⟨h2, hn2, hl2⟩ := ih h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

private theorem udp_turn_run_keeps_iface_invariants {isIp tcpDue : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp ts tcpDue s dev set sent s' dev' set' finalSent went)
    (hInv : PollIfaceInvariants s) :
    PollIfaceInvariants s' ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  induction run with
  | stop _ step | sentYield step _ =>
    exact udp_step_keeps_iface_invariants isIp driver tcp udp step hInv
  | sentMore step _ _ ih =>
    obtain ⟨h1, hn1, hl1⟩ := udp_step_keeps_iface_invariants isIp driver tcp udp step hInv
    obtain ⟨h2, hn2, hl2⟩ := ih h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

/-- Every returned `InterfaceOf.turn` preserves `PollIfaceInvariants`, `now`,
and `stack.last_now` unconditionally. -/
theorem turn_keeps_iface_invariants {isIp : Bool}
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ts : time.Instant} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked))
    (hInv : PollIfaceInvariants s) :
    PollIfaceInvariants s' ∧ s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now := by
  unfold iface.egress.InterfaceOf.turn at hTurn
  obtain ⟨firstTcp, _, hTurn⟩ := Library.bind_ok_inv hTurn
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : PollIfaceInvariants s1 ∧ s1.now = s.now ∧ s1.stack.last_now = s.stack.last_now := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst; exact ⟨hInv, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, s2, _, _, _⟩, hTcp, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst
        obtain ⟨_, _, _, hRun, _⟩ := tcp_turn_to_run hTcp
        exact tcp_turn_run_keeps_iface_invariants hRun hInv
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
        obtain ⟨_, hRun, _⟩ := udp_turn_to_run hTurn
        obtain ⟨h2, hn2, hl2⟩ := udp_turn_run_keeps_iface_invariants hRun h1.1
        exact ⟨h2, hn2.trans h1.2.1, hl2.trans h1.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : PollIfaceInvariants s1 ∧ s1.now = s.now ∧ s1.stack.last_now = s.stack.last_now := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst; exact ⟨hInv, rfl, rfl⟩
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨_, s2, _, _, _⟩, hUdp, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, -⟩ := hFirst
        obtain ⟨_, hRun, _⟩ := udp_turn_to_run hUdp
        exact udp_turn_run_keeps_iface_invariants hRun hInv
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
        obtain ⟨_, _, _, hRun, _⟩ := tcp_turn_to_run hTurn
        obtain ⟨h2, hn2, hl2⟩ := tcp_turn_run_keeps_iface_invariants hRun h1.1
        exact ⟨h2, hn2.trans h1.2.1, hl2.trans h1.2.2⟩

private theorem egress_round_keeps_iface_invariants {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : State} {changed : Bool} {adv : EgressAdvance State}
    (hRound : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv)
    (hInv : PollIfaceInvariants s.ifaceState) :
    match adv with
    | .next out _ =>
      PollIfaceInvariants out.ifaceState ∧
      out.ifaceState.now = s.ifaceState.now ∧
      out.ifaceState.stack.last_now = s.ifaceState.stack.last_now
    | .stop out _ _ =>
      PollIfaceInvariants out.ifaceState ∧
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
    obtain ⟨h1, hn1, hl1⟩ := turn_keeps_iface_invariants hTurn hInv
    cases went with
    | Sent | Nothing | Full =>
      cases Library.ok_inj hRound; exact ⟨h1, hn1, hl1⟩
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, hLow, hRound⟩ := Library.bind_ok_inv hRound
      simp only [Std.uncurry_apply_pair] at hRound
      obtain ⟨hl2, hd2⟩ := lower_step_keeps_due hLow h1.linkDue
      have h2 : PollIfaceInvariants { iface1 with stack := st2 } ∧
          ({ iface1 with stack := st2 } : iface.InterfaceOf R MB).now = s.ifaceState.now ∧
          ({ iface1 with stack := st2 } : iface.InterfaceOf R MB).stack.last_now = s.ifaceState.stack.last_now :=
        ⟨⟨by dsimp only; rw [hl2]; exact h1.lastNowLeMax,
          by dsimp only; rw [hl2]; exact h1.clockMicros, hd2⟩, hn1, hl2.trans hl1⟩
      cases lower with
      | Retry | Nothing | Full =>
        cases Library.ok_inj hRound; exact h2
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, hDrain, hRound⟩ := Library.bind_ok_inv hRound
        simp only [Std.uncurry_apply_pair] at hRound
        have hDrainRun := lower_drain_to_run hDrain
        have hFrame : { ({ iface1 with stack := st2 } : iface.InterfaceOf R MB) with
            stack := iface3.stack } = iface3 := by
          have same := Library.ok_inj ((lower_drain_of_run hDrainRun).symm.trans hDrain)
          exact congrArg (fun r => r.2.1) same
        obtain ⟨hl3, hd3⟩ := lower_drain_keeps_due hDrainRun h2.1.linkDue
        have h3 : PollIfaceInvariants iface3 ∧ iface3.now = s.ifaceState.now ∧
            iface3.stack.last_now = s.ifaceState.stack.last_now := by
          rw [← hFrame]
          exact ⟨⟨by dsimp only; rw [hl3]; exact h2.1.lastNowLeMax,
            by dsimp only; rw [hl3]; exact h2.1.clockMicros, hd3⟩, h2.2.1, hl3.trans h2.2.2⟩
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRound
          cases Library.ok_inj hRound; exact h3
        | true =>
          simp only [↓reduceIte] at hRound
          obtain ⟨tcpFirst, _, hRound⟩ := Library.bind_ok_inv hRound
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hRound
            cases Library.ok_inj hRound; exact h3
          | true =>
            simp only [↓reduceIte] at hRound
            obtain ⟨_, _, hRound⟩ := Library.bind_ok_inv hRound
            obtain ⟨_, _, hRound⟩ := Library.bind_ok_inv hRound
            cases Library.ok_inj hRound; exact h3
  · rw [ite_eq_right hAct] at hRound
    cases Library.ok_inj hRound; exact ⟨hInv, rfl, rfl⟩

private theorem until_run_keeps_iface_invariants {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed resume : Bool}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed resume)
    (hInv : PollIfaceInvariants start.ifaceState) :
    PollIfaceInvariants out.ifaceState ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  induction run with
  | stop ran => exact egress_round_keeps_iface_invariants ran hInv
  | next ran _ ih =>
    obtain ⟨h1, hn1, hl1⟩ := egress_round_keeps_iface_invariants ran hInv
    obtain ⟨h2, hn2, hl2⟩ := ih h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

private theorem until_blocked_keeps_iface_invariants {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (hInv : PollIfaceInvariants start.ifaceState) :
    PollIfaceInvariants out.ifaceState ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  cases run with
  | full lower =>
    obtain ⟨hl, hd⟩ := lower_drain_keeps_due lower hInv.linkDue
    exact ⟨⟨by dsimp only; rw [hl]; exact hInv.lastNowLeMax,
      by dsimp only; rw [hl]; exact hInv.clockMicros, hd⟩, rfl, hl⟩
  | ready lower turns =>
    obtain ⟨hl1, hd1⟩ := lower_drain_keeps_due lower hInv.linkDue
    have h1 : PollIfaceInvariants { start.ifaceState with stack := _ } :=
      ⟨by dsimp only; rw [hl1]; exact hInv.lastNowLeMax,
       by dsimp only; rw [hl1]; exact hInv.clockMicros, hd1⟩
    obtain ⟨h2, hn2, hl2⟩ := until_run_keeps_iface_invariants turns h1
    exact ⟨h2, hn2, hl2.trans hl1⟩

private theorem resume_run_keeps_iface_invariants {isIp udpEmpty tcpIdle : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    (hInv : PollIfaceInvariants start.ifaceState) :
    PollIfaceInvariants out.ifaceState ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  induction run with
  | @stop st _ ready _ _ phase =>
    have hRes := until_blocked_keeps_iface_invariants
      (egress_phase_to_run (start := { st with sockets := ready }) phase) hInv
    exact hRes
  | @again st _ _ ready _ _ phase _ ih =>
    obtain ⟨h1, hn1, hl1⟩ := until_blocked_keeps_iface_invariants
      (egress_phase_to_run (start := { st with sockets := ready }) phase) hInv
    obtain ⟨h2, hn2, hl2⟩ := ih h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

/-- Every returned `EgressLoopRun` preserves `PollIfaceInvariants` (`lastNowLeMax`,
`clockMicros`, `linkDue`), `ifaceState.now`, and `ifaceState.stack.last_now`
unconditionally. -/
theorem egress_loop_keeps_iface_invariants {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (hInv : PollIfaceInvariants start.ifaceState) :
    PollIfaceInvariants out.ifaceState ∧
    out.ifaceState.now = start.ifaceState.now ∧
    out.ifaceState.stack.last_now = start.ifaceState.stack.last_now := by
  obtain ⟨_, _, resume, _, blocking, tail⟩ := run
  obtain ⟨h1, hn1, hl1⟩ := until_blocked_keeps_iface_invariants blocking hInv
  cases resume with
  | false =>
    cases tail; exact ⟨h1, hn1, hl1⟩
  | true =>
    obtain ⟨h2, hn2, hl2⟩ := resume_run_keeps_iface_invariants tail h1
    exact ⟨h2, hn2.trans hn1, hl2.trans hl1⟩

#print axioms turn_keeps_iface_invariants
#print axioms egress_loop_keeps_iface_invariants

end StackGlue.Poll
