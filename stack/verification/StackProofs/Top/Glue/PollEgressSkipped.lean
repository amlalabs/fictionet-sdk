import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankComposeCore
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Effect.Stack.LastNow

/-! Native scheduler framing for a transport excluded by the queue choice. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- With TCP ineligible, both turn orders call only UDP, with no TCP
fallback and no forced UDP yield. -/
theorem turn_tcp_skipped_eq (state : State) (waits changed : Bool) :
    iface.egress.InterfaceOf.turn isIp driver tcp udp state.ifaceState now state.dev
      state.sockets (false, waits) changed =
      if waits then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp state.ifaceState
        now state.dev state.sockets false changed
      else ok (.Nothing, state.ifaceState, state.dev, state.sockets, changed) := by
  cases first : state.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp _ _ _ _ _ _ _ first]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp _ _ _ _ _ _ _ first]
    cases waits with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
    | true =>
      simp only [↓reduceIte, Bool.false_eq_true]
      refine Eq.trans ?_ (Std.bind_pure _)
      congr 1
      funext value
      rcases value with ⟨went, _, _, _, _⟩
      cases went <;> rfl

/-- With UDP ineligible, both turn orders call only TCP, with no UDP
fallback and no forced TCP yield. -/
theorem turn_udp_skipped_eq (state : State) (due changed : Bool) :
    iface.egress.InterfaceOf.turn isIp driver tcp udp state.ifaceState now state.dev
      state.sockets (due, false) changed =
      if due then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp state.ifaceState
        now state.dev state.sockets false changed
      else ok (.Nothing, state.ifaceState, state.dev, state.sockets, changed) := by
  cases first : state.ifaceState.stack.turn with
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp _ _ _ _ _ _ _ first]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp _ _ _ _ _ _ _ first]
    cases due with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
    | true =>
      simp only [↓reduceIte, Bool.false_eq_true]
      refine Eq.trans ?_ (Std.bind_pure _)
      congr 1
      funext value
      rcases value with ⟨went, _, _, _, _⟩
      cases went <;> rfl

/-- In the TCP-idle specialization the only TCP update in a round is
synchronizing the socket-set timestamp. Lower writes and the optional UDP
report drain both leave TCP's host and deadline alone. -/
theorem egress_round_keeps_skipped_tcp {udpEmpty : Bool}
    {start : State} {before : Bool} {adv : EgressAdvance State}
    (ran : egressRound isIp udpEmpty true driver now tcp udp start before = ok adv) :
    match adv with
    | .next out _ | .stop out _ _ =>
      out.sockets.tcp = { start.sockets.tcp with now := start.ifaceState.stack.last_now } := by
  unfold egressRound egressRoundBody at ran
  simp only [StackEffect.last_now_eq] at ran
  simp only [Std.bind_ok, ↓reduceIte, Bool.false_or] at ran
  obtain ⟨⟨udpState, waits⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases waits with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran
    subst adv
    rfl
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨⟨went, state, dev, sockets, marked⟩, turn, ran⟩ := Library.bind_ok_inv ran
    let ready : State := { start with sockets := { start.sockets with
      tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now }, udp := udpState } }
    rw [turn_tcp_skipped_eq (isIp := isIp) (driver := driver) (now := now) (tcp := tcp)
      (udp := udp) ready true before] at turn
    have kept := udp_turn_keeps_tcp isIp driver tcp udp turn
    cases went with
    | Sent | Nothing | Full =>
      obtain rfl := Library.ok_inj ran
      exact kept
    | Retry =>
      obtain ⟨⟨lower, stack, dev2⟩, _, ran⟩ := Library.bind_ok_inv ran
      cases lower with
      | Nothing | Retry | Full =>
        obtain rfl := Library.ok_inj ran
        exact kept
      | Sent =>
        obtain ⟨⟨continues, s3, dev3, marked3⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran
          subst adv
          exact kept
        | true =>
          simp only [↓reduceIte] at ran
          obtain ⟨tcpFirst, _, ran⟩ := Library.bind_ok_inv ran
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at ran
            subst adv
            exact kept
          | true =>
            simp only [↓reduceIte] at ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain rfl := Library.ok_inj ran
            exact kept

/-- The skipped round preserves the actual cached deadline and TCP host.
For a live same-clock successor the skipped guard therefore stays sound. -/
theorem egress_round_keeps_tcp_idle_guard {udpEmpty : Bool}
    {start : State} {before : Bool} {adv : EgressAdvance State}
    (early : start.ifaceState.stack.last_now < start.sockets.tcp.due_at)
    (ran : egressRound isIp udpEmpty true driver now tcp udp start before = ok adv)
    (clock : match adv with
      | .next out _ | .stop out _ _ => out.ifaceState.stack.last_now = start.ifaceState.stack.last_now) :
    match adv with
    | .next out _ | .stop out _ _ => out.ifaceState.stack.last_now < out.sockets.tcp.due_at := by
  have kept := egress_round_keeps_skipped_tcp ran
  cases adv <;> simpa only [clock, kept] using early

#print axioms turn_tcp_skipped_eq
#print axioms turn_udp_skipped_eq
#print axioms egress_round_keeps_skipped_tcp
#print axioms egress_round_keeps_tcp_idle_guard

end StackGlue.Poll
