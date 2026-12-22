import Library
import StackProofs.Top.Glue.PollEgressProgress
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst

/-! Modular composition of TCP, UDP, and lower-drain egress rank and totality
obligations into `PollEgressRank`, `EgressCalls`, and `egress_loop_of_ranked_progress`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

section RankComposition

/-- Combined transport same-clock work: sum of TCP and UDP measures. -/
def splitTransportWork
    (tcpWork : fictionet_layer_tcp.Tcp TM B G C O → Nat)
    (udpWork : fictionet_layer_udp.Udp UM U P Rows Addr → Nat)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Nat :=
  tcpWork ss.tcp.host + udpWork ss.udp.udp

/-- Returned-step rank and isolation obligations for TCP, UDP, UDP pull-all,
and lower-step clock preservation at a fixed egress clock `tick`. -/
structure TransportRankSpec
    (R MB : Usize)
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (tick : U64)
    (tcpLive : fictionet_layer_tcp.Tcp TM B G C O → Prop)
    (udpLive : fictionet_layer_udp.Udp UM U P Rows Addr → Prop)
    (tcpWork : fictionet_layer_tcp.Tcp TM B G C O → Nat)
    (udpWork : fictionet_layer_udp.Udp UM U P Rows Addr → Nat) : Prop where
  tcpTurn : ∀ (s s' : iface.InterfaceOf R MB) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (udpMay changed changed' : Bool) (went : iface.Went),
    tcpLive set.tcp.host → s.stack.last_now = tick →
    iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay changed =
      ok (went, s', dev', set', changed') →
    tcpLive set'.tcp.host ∧
    tcpWork set'.tcp.host ≤ tcpWork set.tcp.host ∧
    ((went = .Sent ∨ went = .Retry) → tcpWork set'.tcp.host < tcpWork set.tcp.host) ∧
    set'.udp = set.udp ∧ s'.stack.last_now = tick
  udpTurn : ∀ (s s' : iface.InterfaceOf R MB) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (tcpDue changed changed' : Bool) (went : iface.Went),
    udpLive set.udp.udp → s.stack.last_now = tick →
    iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue changed =
      ok (went, s', dev', set', changed') →
    udpLive set'.udp.udp ∧
    udpWork set'.udp.udp ≤ udpWork set.udp.udp ∧
    ((went = .Sent ∨ went = .Retry) → udpWork set'.udp.udp < udpWork set.udp.udp) ∧
    set'.tcp = set.tcp ∧ s'.stack.last_now = tick
  udpPullAll : ∀ us us',
    udpLive us.udp →
    sockets.udp.UdpSockets.pull_all udp us tick = ok us' →
    udpLive us'.udp ∧ udpWork us'.udp ≤ udpWork us.udp
  lowerStepClock : ∀ (stack stack' : Stack R MB) (dev dev' : D) (went : iface.Went),
    iface.egress.InterfaceOf.lower_step driver stack now dev = ok (went, stack', dev') →
    stack'.last_now = stack.last_now

/-- A finite `LowerDrain` preserves `stack.last_now` whenever `lower_step` does. -/
theorem lower_drain_keeps_last_now_of_step
    {driver : device.Device D} {now : time.Instant}
    (stepClock : ∀ (stack stack' : Stack R MB) (dev dev' : D) (went : iface.Went),
      iface.egress.InterfaceOf.lower_step driver stack now dev = ok (went, stack', dev') →
      stack'.last_now = stack.last_now)
    {s out : Stack R MB} {dev outDev : D} {before cont ch : Bool}
    (drain : LowerDrain driver now s dev before out outDev cont ch) :
    out.last_now = s.last_now := by
  induction drain with
  | idle step | retry step | blocked step => exact stepClock _ _ _ _ _ step
  | sent step _ ih => exact ih.trans (stepClock _ _ _ _ _ step)

/-- `InterfaceOf.lower_drain` preserves `stack.last_now` whenever `lower_step` does. -/
theorem lower_drain_fn_keeps_last_now_of_step
    {driver : device.Device D} {now : time.Instant}
    (stepClock : ∀ (stack stack' : Stack R MB) (dev dev' : D) (went : iface.Went),
      iface.egress.InterfaceOf.lower_step driver stack now dev = ok (went, stack', dev') →
      stack'.last_now = stack.last_now)
    {s out : iface.InterfaceOf R MB} {dev outDev : D} {before cont ch : Bool}
    (returned : iface.egress.InterfaceOf.lower_drain driver s now dev before =
      ok (cont, out, outDev, ch)) :
    out.stack.last_now = s.stack.last_now :=
  lower_drain_keeps_last_now_of_step stepClock (lower_drain_to_run returned)

/-- A completed `InterfaceOf.turn` (primary turn plus optional fallback) preserves
both transport invariants and the clock, never increases `splitTransportWork`,
and strictly decreases it on `Went.Sent` or `Went.Retry`. -/
theorem turn_work_of_split
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {tick : U64}
    {tcpLive : fictionet_layer_tcp.Tcp TM B G C O → Prop}
    {udpLive : fictionet_layer_udp.Udp UM U P Rows Addr → Prop}
    {tcpWork : fictionet_layer_tcp.Tcp TM B G C O → Nat}
    {udpWork : fictionet_layer_udp.Udp UM U P Rows Addr → Nat}
    (spec : TransportRankSpec R MB driver now tcp udp isIp tick tcpLive udpLive tcpWork udpWork)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {due waits changed changed' : Bool} {went : iface.Went}
    (hTcp : tcpLive set.tcp.host) (hUdp : udpLive set.udp.udp) (hClk : s.stack.last_now = tick)
    (ran : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (due, waits) changed =
      ok (went, s', dev', set', changed')) :
    tcpLive set'.tcp.host ∧ udpLive set'.udp.udp ∧ s'.stack.last_now = tick ∧
    splitTransportWork tcpWork udpWork set' ≤ splitTransportWork tcpWork udpWork set ∧
    ((went = .Sent ∨ went = .Retry) →
      splitTransportWork tcpWork udpWork set' < splitTransportWork tcpWork udpWork set) := by
  cases hTurn : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp s now dev set due waits changed hTurn] at ran
    obtain ⟨⟨first, s1, dev1, set1, ch1⟩, hFirst, hRest⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at hRest
    have h1 : tcpLive set1.tcp.host ∧ udpLive set1.udp.udp ∧ s1.stack.last_now = tick ∧
        tcpWork set1.tcp.host ≤ tcpWork set.tcp.host ∧
        ((first = .Sent ∨ first = .Retry) → tcpWork set1.tcp.host < tcpWork set.tcp.host) ∧
        set1.udp = set.udp := by
      cases due with
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨hT1, hLe1, hLt1, hUeq1, hClk1⟩ := spec.tcpTurn _ _ _ _ _ _ _ _ _ _ hTcp hClk hFirst
        exact ⟨hT1, hUeq1.symm ▸ hUdp, hClk1, hLe1, hLt1, hUeq1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hFirst
        exact ⟨hTcp, hUdp, hClk, Nat.le_refl _, (fun h => by rcases h with h | h <;> cases h), rfl⟩
    obtain ⟨hT1, hU1, hClk1, hLe1, hLt1, hUeq1⟩ := h1
    cases first with
    | Sent =>
      simp only [ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
      have hLt := hLt1 (Or.inl rfl)
      unfold splitTransportWork
      rw [hUeq1]
      exact ⟨hT1, hUdp, hClk1, by omega, fun _ => by omega⟩
    | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
      have hLt := hLt1 (Or.inr rfl)
      unfold splitTransportWork
      rw [hUeq1]
      exact ⟨hT1, hUdp, hClk1, by omega, fun _ => by omega⟩
    | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
      unfold splitTransportWork
      rw [hUeq1]
      exact ⟨hT1, hUdp, hClk1, by omega, fun h => by rcases h with h | h <;> cases h⟩
    | Nothing =>
      cases waits with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hRest
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
        unfold splitTransportWork
        rw [hUeq1]
        exact ⟨hT1, hUdp, hClk1, by omega, fun h => by rcases h with h | h <;> cases h⟩
      | true =>
        simp only [↓reduceIte] at hRest
        obtain ⟨hU2, hLe2, hLt2, hTeq2, hClk2⟩ := spec.udpTurn _ _ _ _ _ _ _ _ _ _ hU1 hClk1 hRest
        unfold splitTransportWork
        rw [hTeq2, ← hUeq1]
        refine ⟨hTeq2.symm ▸ hT1, hU2, hClk2, by omega, fun h => ?_⟩
        have := hLt2 h
        omega
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp s now dev set due waits changed hTurn] at ran
    obtain ⟨⟨first, s1, dev1, set1, ch1⟩, hFirst, hRest⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at hRest
    have h1 : tcpLive set1.tcp.host ∧ udpLive set1.udp.udp ∧ s1.stack.last_now = tick ∧
        udpWork set1.udp.udp ≤ udpWork set.udp.udp ∧
        ((first = .Sent ∨ first = .Retry) → udpWork set1.udp.udp < udpWork set.udp.udp) ∧
        set1.tcp = set.tcp := by
      cases waits with
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨hU1, hLe1, hLt1, hTeq1, hClk1⟩ := spec.udpTurn _ _ _ _ _ _ _ _ _ _ hUdp hClk hFirst
        exact ⟨hTeq1.symm ▸ hTcp, hU1, hClk1, hLe1, hLt1, hTeq1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hFirst
        exact ⟨hTcp, hUdp, hClk, Nat.le_refl _, (fun h => by rcases h with h | h <;> cases h), rfl⟩
    obtain ⟨hT1, hU1, hClk1, hLe1, hLt1, hTeq1⟩ := h1
    cases first with
    | Sent =>
      simp only [ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
      have hLt := hLt1 (Or.inl rfl)
      unfold splitTransportWork
      rw [hTeq1]
      exact ⟨hTcp, hU1, hClk1, by omega, fun _ => by omega⟩
    | Retry =>
      simp only [ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
      have hLt := hLt1 (Or.inr rfl)
      unfold splitTransportWork
      rw [hTeq1]
      exact ⟨hTcp, hU1, hClk1, by omega, fun _ => by omega⟩
    | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hRest
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
      unfold splitTransportWork
      rw [hTeq1]
      exact ⟨hTcp, hU1, hClk1, by omega, fun h => by rcases h with h | h <;> cases h⟩
    | Nothing =>
      cases due with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hRest
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hRest
        unfold splitTransportWork
        rw [hTeq1]
        exact ⟨hTcp, hU1, hClk1, by omega, fun h => by rcases h with h | h <;> cases h⟩
      | true =>
        simp only [↓reduceIte] at hRest
        obtain ⟨hT2, hLe2, hLt2, hUeq2, hClk2⟩ := spec.tcpTurn _ _ _ _ _ _ _ _ _ _ hT1 hClk1 hRest
        unfold splitTransportWork
        rw [hUeq2, ← hTeq1]
        refine ⟨hT2, hUeq2.symm ▸ hU1, hClk2, by omega, fun h => ?_⟩
        have := hLt2 h
        omega

/-- `pullAfterRetry` never changes TCP and never increases `splitTransportWork`. -/
theorem pull_after_retry_work_of_split
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {tick : U64}
    {tcpLive : fictionet_layer_tcp.Tcp TM B G C O → Prop}
    {udpLive : fictionet_layer_udp.Udp UM U P Rows Addr → Prop}
    {tcpWork : fictionet_layer_tcp.Tcp TM B G C O → Nat}
    {udpWork : fictionet_layer_udp.Udp UM U P Rows Addr → Nat}
    (spec : TransportRankSpec R MB driver now tcp udp isIp tick tcpLive udpLive tcpWork udpWork)
    {start : State} {ready : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (hUdp : udpLive start.sockets.udp.udp) (hClk : start.ifaceState.stack.last_now = tick)
    (pulled : pullAfterRetry udp start = ok ready) :
    ready.tcp = start.sockets.tcp ∧ udpLive ready.udp.udp ∧
    splitTransportWork tcpWork udpWork ready ≤ splitTransportWork tcpWork udpWork start.sockets := by
  unfold pullAfterRetry at pulled
  simp only [StackEffect.Tx.tcp_first_eq, StackEffect.last_now_eq] at pulled
  cases hTurn : start.ifaceState.stack.turn with
  | First =>
    simp only [hTurn, Std.bind_ok, ↓reduceIte] at pulled
    obtain ⟨us', hPull, hEq⟩ := Library.bind_ok_inv pulled
    have hSame := Library.ok_inj hEq
    subst ready
    rw [hClk] at hPull
    obtain ⟨hU', hLe⟩ := spec.udpPullAll _ _ hUdp hPull
    exact ⟨rfl, hU', by unfold splitTransportWork; dsimp only; omega⟩
  | Second =>
    simp only [hTurn, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at pulled
    subst ready
    exact ⟨rfl, hUdp, Nat.le_refl _⟩

/-- Every continuing or retry-resuming `egressRound` strictly lowers
`splitTransportWork`; a non-resuming stop never increases it. -/
theorem egress_round_work_of_split
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {tick : U64}
    {tcpLive : fictionet_layer_tcp.Tcp TM B G C O → Prop}
    {udpLive : fictionet_layer_udp.Udp UM U P Rows Addr → Prop}
    {tcpWork : fictionet_layer_tcp.Tcp TM B G C O → Nat}
    {udpWork : fictionet_layer_udp.Udp UM U P Rows Addr → Nat}
    (spec : TransportRankSpec R MB driver now tcp udp isIp tick tcpLive udpLive tcpWork udpWork)
    {start : State} {before : Bool} {adv : EgressAdvance State}
    (hTcp : tcpLive start.sockets.tcp.host) (hUdp : udpLive start.sockets.udp.udp)
    (hClk : start.ifaceState.stack.last_now = tick)
    (ran : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok adv) :
    match adv with
    | .next out _ =>
      splitTransportWork tcpWork udpWork out.sockets < splitTransportWork tcpWork udpWork start.sockets
    | .stop out _ true =>
      splitTransportWork tcpWork udpWork out.sockets < splitTransportWork tcpWork udpWork start.sockets
    | .stop out _ false =>
      splitTransportWork tcpWork udpWork out.sockets ≤ splitTransportWork tcpWork udpWork start.sockets := by
  unfold egressRound egressRoundBody at ran
  simp only [StackEffect.last_now_eq] at ran
  simp only [Std.bind_ok] at ran
  obtain ⟨due, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨udpState, waits⟩, hWait, ran⟩ := Library.bind_ok_inv ran
  have hUdpEq : udpState = start.sockets.udp := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hWait
      exact hWait.1.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hWait
      obtain ⟨_, _, hWait⟩ := Library.bind_ok_inv hWait
      simp only [ok.injEq, Prod.mk.injEq] at hWait
      exact hWait.1.symm
  subst hUdpEq
  simp only [uncurry_apply_pair] at ran
  by_cases hEn : (due || waits) = true
  · simp only [hEn, ↓reduceIte] at ran
    obtain ⟨⟨went, s1, dev1, set1, marked1⟩, hTurn, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, hU1, hClk1, hLe1, hLt1⟩ :=
      turn_work_of_split spec
        (set := { start.sockets with tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } })
        hTcp hUdp hClk hTurn
    cases went with
    | Sent =>
      have hSame := Library.ok_inj ran
      subst adv
      exact hLt1 (Or.inl rfl)
    | Nothing =>
      have hSame := Library.ok_inj ran
      subst adv
      exact hLe1
    | Full =>
      have hSame := Library.ok_inj ran
      subst adv
      exact hLe1
    | Retry =>
      have hDrop : splitTransportWork tcpWork udpWork set1 <
          splitTransportWork tcpWork udpWork start.sockets := hLt1 (Or.inr rfl)
      obtain ⟨⟨lower, stack2, dev2⟩, hLow, ran⟩ := Library.bind_ok_inv ran
      have hClk2 : stack2.last_now = tick := (spec.lowerStepClock _ _ _ _ _ hLow).trans hClk1
      cases lower with
      | Retry | Nothing =>
        have hSame := Library.ok_inj ran
        subst adv
        exact hDrop
      | Full =>
        have hSame := Library.ok_inj ran
        subst adv
        exact Nat.le_of_lt hDrop
      | Sent =>
        obtain ⟨⟨continues, s3, dev3, marked3⟩, hDrain, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        have hClk3 : s3.stack.last_now = tick :=
          (lower_drain_fn_keeps_last_now_of_step spec.lowerStepClock hDrain).trans hClk2
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran
          subst adv
          exact Nat.le_of_lt hDrop
        | true =>
          simp only [↓reduceIte] at ran
          obtain ⟨tcpFirst, _, ran⟩ := Library.bind_ok_inv ran
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran
            subst adv
            exact hDrop
          | true =>
            simp only [↓reduceIte] at ran
            obtain ⟨us', hPull, ran⟩ := Library.bind_ok_inv ran
            have hSame := Library.ok_inj ran
            subst adv
            rw [hClk3] at hPull
            obtain ⟨_, hUle⟩ := spec.udpPullAll _ _ hU1 hPull
            unfold splitTransportWork at hDrop ⊢
            dsimp only at hDrop ⊢
            omega
  · simp only [hEn, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran
    subst adv
    exact Nat.le_refl _

/-- Discharges `PollEgressRank` from `EgressCalls` and a split `TransportRankSpec`
via `poll_egress_rank_of_transport_work`. -/
theorem poll_egress_rank_of_split
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {tick : U64}
    {live : State → Prop}
    {tcpLive : fictionet_layer_tcp.Tcp TM B G C O → Prop}
    {udpLive : fictionet_layer_udp.Udp UM U P Rows Addr → Prop}
    {tcpWork : fictionet_layer_tcp.Tcp TM B G C O → Nat}
    {udpWork : fictionet_layer_udp.Udp UM U P Rows Addr → Nat}
    (calls : EgressCalls driver now tcp udp isIp udpEmpty tcpIdle live)
    (liveClock : ∀ s, live s → s.ifaceState.stack.last_now = tick)
    (liveTcp : ∀ s, live s → tcpLive s.sockets.tcp.host)
    (liveUdp : ∀ s, live s → udpLive s.sockets.udp.udp)
    (spec : TransportRankSpec R MB driver now tcp udp isIp tick tcpLive udpLive tcpWork udpWork) :
    PollEgressRank driver now tcp udp isIp udpEmpty tcpIdle live := by
  refine poll_egress_rank_of_transport_work calls (splitTransportWork tcpWork udpWork) ?_ ?_ ?_
  · intro start out before after hLive ran
    exact egress_round_work_of_split spec (liveTcp start hLive) (liveUdp start hLive)
      (liveClock start hLive) ran
  · intro start out before after hLive ran
    exact egress_round_work_of_split spec (liveTcp start hLive) (liveUdp start hLive)
      (liveClock start hLive) ran
  · intro start ready hLive pulled
    exact (pull_after_retry_work_of_split spec (liveUdp start hLive)
      (liveClock start hLive) pulled).2.2

end RankComposition

section CallsComposition

/-- One-step totality and `live` preservation obligations for assembling
`EgressCalls` from lower drain, transport turns, UDP waiting, and UDP pull-all. -/
structure SplitEgressCallsSpec
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (live : State → Prop) : Prop where
  lowerDrain : ∀ start before, live start →
    ∃ stack dev continues changed,
      LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed ∧
      live { start with ifaceState := { start.ifaceState with stack }, dev }
  lowerStep : ∀ start, live start →
    ∃ went stack dev,
      iface.egress.InterfaceOf.lower_step driver start.ifaceState.stack now start.dev =
        ok (went, stack, dev) ∧
      live { start with ifaceState := { start.ifaceState with stack }, dev }
  setTcpNow : ∀ start, live start →
    live { start with sockets := { start.sockets with
      tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } } }
  udpWaiting : ∀ start, live start →
    ∃ b, sockets.udp.UdpSockets.waiting udp start.sockets.udp = ok b
  tcpTurn : ∀ start udpMay changed, live start →
    ∃ went ifaceState dev socketSet marked,
      iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp start.ifaceState now start.dev
        start.sockets udpMay changed = ok (went, ifaceState, dev, socketSet, marked) ∧
      live ⟨ifaceState, dev, socketSet⟩
  udpTurn : ∀ start tcpDue changed, live start →
    ∃ went ifaceState dev socketSet marked,
      iface.egress.InterfaceOf.udp_turn isIp driver tcp udp start.ifaceState now start.dev
        start.sockets tcpDue changed = ok (went, ifaceState, dev, socketSet, marked) ∧
      live ⟨ifaceState, dev, socketSet⟩
  udpPullAll : ∀ start, live start →
    ∃ us, sockets.udp.UdpSockets.pull_all udp start.sockets.udp start.ifaceState.stack.last_now = ok us ∧
      live { start with sockets := { start.sockets with udp := us } }

/-- Totality and `live` preservation for `InterfaceOf.turn` from `SplitEgressCallsSpec`. -/
theorem turn_total_of_split
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {live : State → Prop}
    (spec : SplitEgressCallsSpec driver now tcp udp isIp live)
    (start : State) (due waits changed : Bool) (hLive : live start) :
    ∃ went ifaceState dev socketSet marked,
      iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
        start.sockets (due, waits) changed = ok (went, ifaceState, dev, socketSet, marked) ∧
      live ⟨ifaceState, dev, socketSet⟩ := by
  cases hTurn : start.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp start.ifaceState now start.dev start.sockets
      due waits changed hTurn]
    have hFirst : ∃ first s1 dev1 set1 ch1,
        (if due then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp
          start.ifaceState now start.dev start.sockets waits changed
         else ok (iface.Went.Nothing, start.ifaceState, start.dev, start.sockets, changed)) =
          ok (first, s1, dev1, set1, ch1) ∧ live ⟨s1, dev1, set1⟩ := by
      cases due with
      | true =>
        simp only [↓reduceIte]
        exact spec.tcpTurn start waits changed hLive
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨.Nothing, start.ifaceState, start.dev, start.sockets, changed, rfl, hLive⟩
    obtain ⟨first, s1, dev1, set1, ch1, hF, hL1⟩ := hFirst
    rw [hF, Std.bind_ok]
    cases first with
    | Sent | Retry | Full => exact ⟨_, s1, dev1, set1, ch1, rfl, hL1⟩
    | Nothing =>
      cases waits with
      | false => exact ⟨.Nothing, s1, dev1, set1, ch1, rfl, hL1⟩
      | true => exact spec.udpTurn ⟨s1, dev1, set1⟩ false ch1 hL1
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp start.ifaceState now start.dev start.sockets
      due waits changed hTurn]
    have hFirst : ∃ first s1 dev1 set1 ch1,
        (if waits then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp
          start.ifaceState now start.dev start.sockets due changed
         else ok (iface.Went.Nothing, start.ifaceState, start.dev, start.sockets, changed)) =
          ok (first, s1, dev1, set1, ch1) ∧ live ⟨s1, dev1, set1⟩ := by
      cases waits with
      | true =>
        simp only [↓reduceIte]
        exact spec.udpTurn start due changed hLive
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨.Nothing, start.ifaceState, start.dev, start.sockets, changed, rfl, hLive⟩
    obtain ⟨first, s1, dev1, set1, ch1, hF, hL1⟩ := hFirst
    rw [hF, Std.bind_ok]
    cases first with
    | Sent | Retry | Full => exact ⟨_, s1, dev1, set1, ch1, rfl, hL1⟩
    | Nothing =>
      cases due with
      | false => exact ⟨.Nothing, s1, dev1, set1, ch1, rfl, hL1⟩
      | true => exact spec.tcpTurn ⟨s1, dev1, set1⟩ false ch1 hL1

/-- Assemble `EgressCalls` from `SplitEgressCallsSpec`. -/
theorem egress_calls_of_split
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {live : State → Prop}
    (spec : SplitEgressCallsSpec driver now tcp udp isIp live) :
    EgressCalls driver now tcp udp isIp udpEmpty tcpIdle live where
  lower := spec.lowerDrain
  pull := by
    intro start hLive
    unfold pullAfterRetry
    simp only [StackEffect.Tx.tcp_first_eq, StackEffect.last_now_eq]
    cases hTurn : start.ifaceState.stack.turn with
    | First =>
      obtain ⟨us, hPull, hL⟩ := spec.udpPullAll start hLive
      refine ⟨{ start.sockets with udp := us }, ?_, hL⟩
      simp only [Std.bind_ok, ↓reduceIte, hPull]
    | Second =>
      refine ⟨start.sockets, ?_, hLive⟩
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  round := by
    intro start before hLive
    unfold egressRound egressRoundBody
    simp only [StackEffect.last_now_eq]
    simp only [Std.bind_ok]
    have hDue : ∃ due, (if tcpIdle then ok false else
        sockets.tcp.TcpSockets.egress_due tcp
          { start.sockets.tcp with now := start.ifaceState.stack.last_now }
          start.ifaceState.stack.last_now) = ok due := by
      cases tcpIdle with
      | true => exact ⟨false, rfl⟩
      | false => exact ⟨_, rfl⟩
    obtain ⟨due, hDueEq⟩ := hDue
    rw [hDueEq, Std.bind_ok]
    have hWait : ∃ waits, (if udpEmpty then ok (start.sockets.udp, false) else do
        let waiting ← if core.option.Option.is_none start.sockets.udp.udp.send_error then
          sockets.udp.UdpSockets.waiting udp start.sockets.udp
        else ok false
        ok (start.sockets.udp, waiting)) = ok (start.sockets.udp, waits) := by
      cases udpEmpty with
      | true => exact ⟨false, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hErr : core.option.Option.is_none start.sockets.udp.udp.send_error with
        | false => exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]⟩
        | true =>
          obtain ⟨b, hb⟩ := spec.udpWaiting start hLive
          exact ⟨b, by simp only [↓reduceIte, hb, Std.bind_ok]⟩
    obtain ⟨waits, hWaitEq⟩ := hWait
    rw [hWaitEq, Std.bind_ok]
    simp only [uncurry_apply_pair]
    let ready : State := { start with sockets := { start.sockets with
      tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } } }
    have hReady : live ready := spec.setTcpNow start hLive
    by_cases hEn : (due || waits) = true
    · simp only [hEn, ↓reduceIte]
      obtain ⟨went, s1, dev1, set1, marked1, hTurn, hL1⟩ :=
        turn_total_of_split spec ready due waits before hReady
      rw [hTurn, Std.bind_ok]
      simp only [uncurry_apply_pair]
      cases went with
      | Sent => exact ⟨.next ⟨s1, dev1, set1⟩ true, rfl, hL1⟩
      | Nothing => exact ⟨.stop ⟨s1, dev1, set1⟩ marked1 false, rfl, hL1⟩
      | Full => exact ⟨.stop ⟨s1, dev1, set1⟩ marked1 false, rfl, hL1⟩
      | Retry =>
        obtain ⟨lower, stack2, dev2, hLow, hL2⟩ := spec.lowerStep ⟨s1, dev1, set1⟩ hL1
        dsimp only at hLow
        rw [hLow, Std.bind_ok]
        simp only [uncurry_apply_pair]
        cases lower with
        | Retry => exact ⟨.stop ⟨{ s1 with stack := stack2 }, dev2, set1⟩ true true, rfl, hL2⟩
        | Nothing => exact ⟨.stop ⟨{ s1 with stack := stack2 }, dev2, set1⟩ true true, rfl, hL2⟩
        | Full => exact ⟨.stop ⟨{ s1 with stack := stack2 }, dev2, set1⟩ true false, rfl, hL2⟩
        | Sent =>
          obtain ⟨stack3, dev3, continues, marked3, hDrain, hL3⟩ :=
            spec.lowerDrain ⟨{ s1 with stack := stack2 }, dev2, set1⟩ true hL2
          dsimp only at hDrain
          rw [lower_drain_of_run hDrain, Std.bind_ok]
          simp only [uncurry_apply_pair]
          cases continues with
          | false =>
            exact ⟨.stop ⟨{ s1 with stack := stack3 }, dev3, set1⟩ marked3 false, rfl, hL3⟩
          | true =>
            simp only [StackEffect.Tx.tcp_first_eq]
            cases hTurn3 : stack3.turn with
            | First =>
              obtain ⟨us, hPull, hL4⟩ :=
                spec.udpPullAll ⟨{ s1 with stack := stack3 }, dev3, set1⟩ hL3
              dsimp only at hPull
              refine ⟨.next ⟨{ s1 with stack := stack3 }, dev3, { set1 with udp := us }⟩ marked3,
                ?_, hL4⟩
              simp only [↓reduceIte, Std.bind_ok, hPull]
            | Second =>
              refine ⟨.next ⟨{ s1 with stack := stack3 }, dev3, set1⟩ marked3, ?_, hL3⟩
              simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    · simp only [hEn, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.stop ready before false, rfl, hReady⟩

/-- Full egress loop termination and `live` preservation from split call and
transport rank specifications. -/
theorem egress_loop_of_split
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp udpEmpty tcpIdle : Bool} {tick : U64}
    {live : State → Prop} {start : State} (before : Bool)
    {tcpLive : fictionet_layer_tcp.Tcp TM B G C O → Prop}
    {udpLive : fictionet_layer_udp.Udp UM U P Rows Addr → Prop}
    {tcpWork : fictionet_layer_tcp.Tcp TM B G C O → Nat}
    {udpWork : fictionet_layer_udp.Udp UM U P Rows Addr → Nat}
    (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
    (initial : live start)
    (liveClock : ∀ s, live s → s.ifaceState.stack.last_now = tick)
    (liveTcp : ∀ s, live s → tcpLive s.sockets.tcp.host)
    (liveUdp : ∀ s, live s → udpLive s.sockets.udp.udp)
    (callSpec : SplitEgressCallsSpec driver now tcp udp isIp live)
    (rankSpec : TransportRankSpec R MB driver now tcp udp isIp tick tcpLive udpLive tcpWork udpWork) :
    ∃ out changed, EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed ∧ live out :=
  let calls := egress_calls_of_split (udpEmpty := udpEmpty) (tcpIdle := tcpIdle) callSpec
  egress_loop_of_ranked_progress before choice initial calls
    (poll_egress_rank_of_split calls liveClock liveTcp liveUdp rankSpec)

end CallsComposition

#print axioms lower_drain_keeps_last_now_of_step
#print axioms lower_drain_fn_keeps_last_now_of_step
#print axioms turn_work_of_split
#print axioms pull_after_retry_work_of_split
#print axioms egress_round_work_of_split
#print axioms poll_egress_rank_of_split
#print axioms turn_total_of_split
#print axioms egress_calls_of_split
#print axioms egress_loop_of_split

end StackGlue.Poll
