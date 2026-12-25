import StackProofs.Top.Glue.PollLinkDeviceFramesEgressSchedule
import StackProofs.Top.Glue.PollNativeLowerQuietCache

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

private abbrev atTransport (live : State → List PollLinkEv → Prop)
    (ready : Stack R MB → List PollLinkEv → Prop) (state : State) (history : List PollLinkEv) : Prop :=
  live state history ∧ ready state.ifaceState.stack history

/-- The native lower drain establishes the next transport turn's readiness.
The property reads the actual network stack and its reached Link history. -/
structure EgressNativeLinkDeviceTurnLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (live : State → List PollLinkEv → Prop)
    (ready : Stack R MB → List PollLinkEv → Prop) : Prop where
  clock : ∀ {start : State} {tick : U64} {history : List PollLinkEv},
    Stack.impl.last_now start.ifaceState.stack = ok tick → live start history →
    live {start with sockets := {start.sockets with tcp := {start.sockets.tcp with now := tick}}} history
  lower : EgressLowerLinkDeviceStep driver now live
  drain : ∀ {start : State} {stack : Stack R MB} {dev : D} {prior continues changed : Bool}
      {history : List PollLinkEv},
    LowerDrain driver now start.ifaceState.stack start.dev prior stack dev continues changed →
    live start history →
    EgressLinkDeviceReached driver now
      (fun state history => live state history ∧ (continues = true → ready state.ifaceState.stack history))
      start {start with ifaceState := {start.ifaceState with stack}, dev} history
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB} {history : List PollLinkEv},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    live start history → live (start.withIp ip) history
  turn : ∀ {start : State} {ifaceOut : iface.InterfaceOf R MB} {devOut : D}
      {setOut : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
      {history : List PollLinkEv},
    iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, ifaceOut, devOut, setOut, marked) →
    atTransport live ready start history →
    EgressLinkDeviceReached driver now
      (fun state history => live state history ∧ (went = .Sent → ready state.ifaceState.stack history))
      start ⟨ifaceOut, devOut, setOut⟩ history
  pull : ∀ {start : State} {after : UdpSockets} {tick : U64} {history : List PollLinkEv} {handed : Bool},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after) →
    live start history → live {start with sockets := {start.sockets with udp := after}} history
  textWaits : ∀ {history : List PollLinkEv}, TextWaitsKept tcp (live · history)
  sweep : ∀ {start : State} {set : Sockets} {swept : Bool} {history : List PollLinkEv},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    live start history → live {start with sockets := set} history

/-- The fresh IPv6 route cache is the original transport-turn condition. -/
abbrev FreshEgressNativeLinkDeviceLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (live : State → List PollLinkEv → Prop) : Prop :=
  EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp live (fun stack _ => IpLast6FreshAtPollClock stack)

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}

private theorem reached_mono {first next : State → List PollLinkEv → Prop}
    {start out : State} {history : List PollLinkEv}
    (reached : EgressLinkDeviceReached driver now first start out history)
    (project : ∀ {state h}, first state h → next state h) :
    EgressLinkDeviceReached driver now next start out history := by
  obtain ⟨added, ops, atOut, device⟩ := reached
  exact ⟨added, ops, project atOut, device⟩

private theorem reached_then {first next : State → List PollLinkEv → Prop}
    {start middle out : State} {history : List PollLinkEv}
    (before : EgressLinkDeviceReached driver now first start middle history)
    (after : ∀ h, first middle h → EgressLinkDeviceReached driver now next middle out h) :
    EgressLinkDeviceReached driver now next start out history := by
  obtain ⟨earlier, firstFrames, atMiddle, firstTrace⟩ := before
  obtain ⟨later, lastFrames, atOut, lastTrace⟩ := after _ atMiddle
  exact ⟨earlier ++ later, firstFrames ++ lastFrames,
    by simpa only [List.append_assoc] using atOut, firstTrace.append lastTrace⟩

variable {ready : Stack R MB → List PollLinkEv → Prop}
variable (laws : EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp live ready)

include laws

private theorem fresh_pull
    {start : State} {set : Sockets} {history : List PollLinkEv}
    (run : udpPulled udp start = ok set) (initial : live start history) :
    live {start with sockets := set} history := by
  obtain ⟨_, _, _, clock, pulled, rfl⟩ := udpPulled_ran run
  exact laws.pull clock pulled initial

private theorem fresh_retry_pull
    {start : State} {set : Sockets} {history : List PollLinkEv}
    (run : pullAfterRetry udp start = ok set) (initial : live start history) :
    live {start with sockets := set} history := by
  obtain ⟨_, rfl⟩ | ⟨_, run⟩ := pullAfterRetry_pulled run
  · exact initial
  · exact fresh_pull laws run initial

private theorem fresh_egress_round
    {start : State} {prior : Bool} {result : EgressAdvance State} {history : List PollLinkEv}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start prior = ok result)
    (initial : atTransport live ready start history) :
    match result with
    | .next next _ => EgressLinkDeviceReached driver now (atTransport live ready) start next history
    | .stop out _ _ => EgressLinkDeviceReached driver now live start out history := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, readClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have udpEq : udpState = start.sockets.udp := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting
      obtain ⟨_, _, waiting⟩ := Library.bind_ok_inv waiting
      simp only [ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
  subst udpState
  have clockReady := laws.clock readClock initial.1
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, iface1, dev1, sockets1, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have reached := laws.turn turned ⟨clockReady, initial.2⟩
    cases went with
    | Sent =>
      cases Library.ok_inj run
      obtain ⟨added, frames, next, device⟩ := reached
      exact ⟨added, frames, ⟨next.1, next.2 rfl⟩, device⟩
    | Full =>
      cases Library.ok_inj run
      obtain ⟨added, frames, next, device⟩ := reached
      exact ⟨added, frames, next.1, device⟩
    | Nothing =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨added, frames, next, device⟩ := reached
      exact ⟨added, frames, next.1, device⟩
    | Retry =>
      obtain ⟨⟨lower, stack2, dev2⟩, lowerRun, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have afterLower := reached_then reached fun _ turnLive =>
        laws.lower (base := iface1) lowerRun turnLive.1
      cases lower with
      | Retry | Nothing =>
        cases Library.ok_inj run
        exact afterLower
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact reached_then afterLower fun _ lowerLive =>
          EgressLinkDeviceReached.withoutFrames rfl (fresh_retry_pull laws pulled lowerLive)
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, _⟩, drained, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have nativeDrain := lower_drain_to_run drained
        have frame : {iface1 with stack := iface3.stack} = iface3 := by
          have same := Library.ok_inj ((lower_drain_of_run nativeDrain).symm.trans drained)
          exact congrArg (fun r => r.2.1) same
        have afterDrain : EgressLinkDeviceReached driver now
            (fun s lh => live s lh ∧ (continues = true → ready s.ifaceState.stack lh))
            start ⟨iface3, dev3, sockets1⟩ history := by
          rw [← frame]
          exact reached_then afterLower fun _ lowerLive => laws.drain nativeDrain lowerLive
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases continues with
        | false =>
          cases Library.ok_inj run
          exact reached_then afterDrain fun _ drainLive =>
            EgressLinkDeviceReached.withoutFrames rfl (fresh_retry_pull laws pulled drainLive.1)
        | true =>
          cases Library.ok_inj run
          exact reached_then afterDrain fun _ drainLive =>
            EgressLinkDeviceReached.withoutFrames rfl ⟨fresh_retry_pull laws pulled drainLive.1, drainLive.2 rfl⟩
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    exact EgressLinkDeviceReached.withoutFrames rfl clockReady

private theorem fresh_until_turns
    {start out : State} {before changed : Bool} {ended : EgressEnd} {history : List PollLinkEv}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) start before out changed ended)
    (initial : atTransport live ready start history) :
    EgressLinkDeviceReached driver now live start out history := by
  induction run generalizing history with
  | stop done => exact fresh_egress_round laws done initial
  | next native _ ih => exact reached_then (fresh_egress_round laws native initial) fun _ ready => ih ready

private theorem fresh_until_blocked
    {start out : State} {before changed resume : Bool} {history : List PollLinkEv}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  refine run.keeps (fun run => ?_) fun called reached => reached.then fun _ live =>
    .withoutFrames rfl (laws.textWaits called live)
  cases run with
  | full drain ended =>
    exact reached_then (laws.drain drain initial) fun _ reached =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.expire ended reached.1)
  | ready drain turns =>
    exact reached_then (laws.drain drain initial) fun _ reached => fresh_until_turns laws turns ⟨reached.1, reached.2 rfl⟩

private theorem fresh_resume
    {start out : State} {history : List PollLinkEv}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  induction run generalizing history with
  | @stop start finish set changed pulled phase =>
    exact fresh_until_blocked laws (start := {start with sockets := set}) (egress_phase_to_run phase)
      (fresh_pull laws pulled initial)
  | @again start middle finish set changed pulled phase rest ih =>
    have first := fresh_until_blocked laws (start := {start with sockets := set})
      (egress_phase_to_run phase) (fresh_pull laws pulled initial)
    exact first.then fun _ middleLive => ih middleLive

/-- Fold the exact native loop with readiness at each actual transport turn. -/
theorem egress_loop_device_reached_at_turns
    {start out : State} {prior changed : Bool} {history : List PollLinkEv}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out prior changed)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history := by
  obtain ⟨idle, middle, resume, _, phase, rest⟩ := run
  have first := fresh_until_blocked laws phase initial
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    subst rest
    exact first
  | true =>
    simp only [↓reduceIte] at rest
    exact first.then fun _ middleLive => fresh_resume laws rest middleLive

omit laws in
/-- The same actual egress loop carries the reached device/Link history.
Freshness is introduced only at a native transition that enables turns. -/
theorem egress_loop_device_reached_at_fresh_turns
    (laws : FreshEgressNativeLinkDeviceLaws driver now tcp udp isIp live)
    {start out : State} {prior changed : Bool} {history : List PollLinkEv}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out prior changed)
    (initial : live start history) :
    EgressLinkDeviceReached driver now live start out history :=
  egress_loop_device_reached_at_turns laws run initial

#print axioms egress_loop_device_reached_at_turns
#print axioms egress_loop_device_reached_at_fresh_turns

end StackGlue.Poll
