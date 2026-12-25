import StackProofs.Top.Glue.PollTxTrace
import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollPublicRun

/-! Compose the per-call device traces in the order of the public poll. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The concrete egress subcalls supply their device histories, including
a denied transmit and the writeback it ran. -/
structure EgressDeviceCalls (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (R MB : Usize) (isIp : Bool) : Prop where
  turn : ∀ (s s' : iface.InterfaceOf R MB) dev dev' (set set' : Sockets) due waits changed marked went,
    iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (due, waits) changed =
      ok (went, s', dev', set', marked) →
    ∃ frames, TxDeviceTrace driver now dev frames dev'
  lower : ∀ (s s' : Stack R MB) dev dev' went,
    iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, s', dev') →
    ∃ frames, TxDeviceTrace driver now dev frames dev'

/-- The successful native lower step itself exposes every device call.
An adequate loan has the requested length, and a short loan is returned intact. -/
theorem lower_native_tx_trace
    (exactGrant : ∀ dev len buf back, driver.transmit dev now len = ok (some buf, back) →
      len ≤ buf.len → buf.len = len)
    {s s' : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, s', dev')) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  unfold iface.egress.InterfaceOf.lower_step at returned
  obtain ⟨⟨plan, stack⟩, _, returned⟩ := Library.bind_ok_inv returned
  cases plan with
  | none =>
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩
  | some plan =>
    change iface.egress.InterfaceOf.lower_send driver stack now dev plan = _ at returned
    unfold iface.egress.InterfaceOf.lower_send at returned
    obtain ⟨len, _, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨⟨_, _⟩, lent, returned⟩ := Library.bind_ok_inv returned
    cases transmit_receipt_of_lent lent with
    | denied transmit unavailable =>
      cases Library.ok_inj returned
      exact ⟨[], .denied transmit unavailable (.nil _)⟩
    | granted transmit enough =>
      obtain ⟨⟨_, bytes⟩, _, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      exact ⟨_, .sent transmit (exactGrant _ _ _ _ transmit enough) sent (.nil _)⟩

#print axioms lower_native_tx_trace

/-- A device may refuse or return a short buffer. Every adequate loan
must have the requested length, as in the public Device contract. -/
def ExactTxGrant (driver : device.Device D) (now : time.Instant) : Prop :=
  ∀ dev len buf back, driver.transmit dev now len = ok (some buf, back) →
    len ≤ buf.len → buf.len = len

private theorem transport_send_tx_trace {A : Type}
    (exactGrant : ExactTxGrant driver now)
    {dev dev' : D} {len : Usize} {s s' : Stack R MB} {ss ss' : Sockets} {sent : Bool}
    (emit : Slice U8 → Result (Stack R MB × A × Slice U8))
    (write : A → Sockets)
    (returned : (do
      let (loan, back) ← iface.egress.lent driver dev now len
      match loan with
      | none => ok (false, s, ss, back none)
      | some buf =>
        let (next, host, bytes) ← emit buf
        let transmitted ← driver.send (back (some bytes))
        ok (true, next, write host, transmitted)) = ok (sent, s', ss', dev')) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  obtain ⟨⟨_, _⟩, lent, returned⟩ := Library.bind_ok_inv returned
  cases transmit_receipt_of_lent lent with
  | denied transmit unavailable =>
    cases Library.ok_inj returned
    exact ⟨[], .denied transmit unavailable (.nil _)⟩
  | granted transmit enough =>
    obtain ⟨⟨_, _, _⟩, _, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    exact ⟨_, .sent transmit (exactGrant _ _ _ _ transmit enough) sent (.nil _)⟩

private theorem tcp_native_step_tx_trace (exactGrant : ExactTxGrant driver now)
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp state now dev ss =
      ok (went, state', dev', ss')) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  unfold iface.egress.InterfaceOf.tcp_step at returned
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨plan, s, host⟩, _, returned⟩ := Library.bind_ok_inv returned
    cases plan with
    | None | Retry =>
      cases Library.ok_inj returned
      exact ⟨[], .nil _⟩
    | Emit plan =>
      obtain ⟨⟨sent, s', set, device⟩, send, returned⟩ := Library.bind_ok_inv returned
      have observed := transport_send_tx_trace exactGrant
        (tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst s host plan)
        (fun host' => { ss with tcp := { ss.tcp with host := host' } }) send
      cases sent <;> cases Library.ok_inj returned <;> exact observed
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, s, host⟩, _, returned⟩ := Library.bind_ok_inv returned
    cases plan with
    | None | Retry =>
      cases Library.ok_inj returned
      exact ⟨[], .nil _⟩
    | Emit plan =>
      obtain ⟨⟨sent, s', set, device⟩, send, returned⟩ := Library.bind_ok_inv returned
      have observed := transport_send_tx_trace exactGrant
        (tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst s host plan)
        (fun host' => { ss with tcp := { ss.tcp with host := host' } }) send
      cases sent <;> cases Library.ok_inj returned <;> exact observed

private theorem udp_native_step_tx_trace (exactGrant : ExactTxGrant driver now)
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp state now dev ss =
      ok (went, state', dev', ss')) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨⟨plan, s, host⟩, _, returned⟩ := Library.bind_ok_inv returned
    cases plan with
    | None | Retry =>
      cases Library.ok_inj returned
      exact ⟨[], .nil _⟩
    | Emit plan =>
      obtain ⟨⟨sent, s', set, device⟩, send, returned⟩ := Library.bind_ok_inv returned
      have observed := transport_send_tx_trace exactGrant
        (tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst s host plan)
        (fun host' => { ss with udp := { ss.udp with udp := host' } }) send
      cases sent <;> cases Library.ok_inj returned <;> exact observed
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, s, host⟩, _, returned⟩ := Library.bind_ok_inv returned
    cases plan with
    | None | Retry =>
      cases Library.ok_inj returned
      exact ⟨[], .nil _⟩
    | Emit plan =>
      obtain ⟨⟨sent, s', set, device⟩, send, returned⟩ := Library.bind_ok_inv returned
      have observed := transport_send_tx_trace exactGrant
        (tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst s host plan)
        (fun host' => { ss with udp := { ss.udp with udp := host' } }) send
      cases sent <;> cases Library.ok_inj returned <;> exact observed

private theorem tcp_native_run_tx_trace (exactGrant : ExactTxGrant driver now)
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {udpMay before after : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay state dev ss before state' dev' ss' after went) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  induction run with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    exact tcp_native_step_tx_trace exactGrant (isIp := isIp) step
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    obtain ⟨first, sent⟩ := tcp_native_step_tx_trace exactGrant (isIp := isIp) step
    obtain ⟨rest, tail⟩ := ih
    exact ⟨first ++ rest, sent.append tail⟩

private theorem udp_native_run_tx_trace (exactGrant : ExactTxGrant driver now)
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {tcpDue before after : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue state dev ss before state' dev' ss' after went) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  induction run with
  | stop _ step | sentYield step _ => exact udp_native_step_tx_trace exactGrant (isIp := isIp) step
  | sentMore step _ _ ih =>
    obtain ⟨first, sent⟩ := udp_native_step_tx_trace exactGrant (isIp := isIp) step
    obtain ⟨rest, tail⟩ := ih
    exact ⟨first ++ rest, sent.append tail⟩

private theorem tcp_native_leg_tx_trace (exactGrant : ExactTxGrant driver now)
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {eligible udpMay before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp state now
      dev ss udpMay before else ok (.Nothing, state, dev, ss, before)) =
        ok (went, state', dev', ss', after)) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩
  | true =>
    obtain ⟨_, _, _, run, _, _, _⟩ := tcp_turn_to_run returned
    exact tcp_native_run_tx_trace exactGrant run

private theorem udp_native_leg_tx_trace (exactGrant : ExactTxGrant driver now)
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {eligible tcpDue before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp state now
      dev ss tcpDue before else ok (.Nothing, state, dev, ss, before)) =
        ok (went, state', dev', ss', after)) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩
  | true =>
    obtain ⟨_, run, _⟩ := udp_turn_to_run returned
    exact udp_native_run_tx_trace exactGrant run

/-- The native transport turn's observations, including the first leg when
it returns Nothing after a send and the second leg follows. -/
theorem transport_turn_native_tx_trace (exactGrant : ExactTxGrant driver now)
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {tcpDue udpMay before after : Bool} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp state now dev ss (tcpDue, udpMay) before =
      ok (went, state', dev', ss', after)) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  cases turn : state.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    obtain ⟨⟨first, s, d, set, marked⟩, ran, rest⟩ := Library.bind_ok_inv returned
    obtain ⟨frames, observed⟩ := tcp_native_leg_tx_trace exactGrant ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact ⟨frames, observed⟩
    | Nothing =>
      obtain ⟨next, more⟩ := udp_native_leg_tx_trace exactGrant (tcpDue := false) rest
      exact ⟨frames ++ next, observed.append more⟩
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    obtain ⟨⟨first, s, d, set, marked⟩, ran, rest⟩ := Library.bind_ok_inv returned
    obtain ⟨frames, observed⟩ := udp_native_leg_tx_trace exactGrant ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact ⟨frames, observed⟩
    | Nothing =>
      obtain ⟨next, more⟩ := tcp_native_leg_tx_trace exactGrant (udpMay := false) rest
      exact ⟨frames ++ next, observed.append more⟩

theorem egress_device_calls_of_exact_grants (exactGrant : ExactTxGrant driver now) :
    EgressDeviceCalls driver now tcp udp R MB isIp where
  turn := fun _ _ _ _ _ _ _ _ _ _ _ ran => transport_turn_native_tx_trace exactGrant ran
  lower := fun _ _ _ _ _ ran => lower_native_tx_trace exactGrant ran

#print axioms egress_device_calls_of_exact_grants

private theorem lower_drain_tx_trace (calls : EgressDeviceCalls driver now tcp udp R MB isIp)
    {s out : Stack R MB} {dev dev' : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out dev' continues marked) :
    ∃ frames, TxDeviceTrace driver now dev frames dev' := by
  induction run with
  | idle ran | blocked ran | retry ran => exact calls.lower _ _ _ _ _ ran
  | sent ran _ ih =>
    obtain ⟨first, sent⟩ := calls.lower _ _ _ _ _ ran
    obtain ⟨tail, drained⟩ := ih
    exact ⟨first ++ tail, sent.append drained⟩

private def advanceDevice : EgressAdvance State → D
  | .next out _ | .stop out _ _ => out.dev

private theorem egress_round_tx_trace (calls : EgressDeviceCalls driver now tcp udp R MB isIp)
    {start : State} {changed : Bool} {advance : EgressAdvance State}
    (returned : egressRound isIp udpEmpty tcpIdle driver now tcp udp start changed = ok advance) :
    ∃ frames, TxDeviceTrace driver now start.dev frames (advanceDevice advance) := by
  unfold egressRound egressRoundBody at returned
  obtain ⟨tick, _, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨due, _, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨udpState, waits⟩, _, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at returned
    obtain ⟨⟨went, state, nextDev, set, marked⟩, turn, returned⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨frames, turned⟩ := calls.turn _ _ _ _ _ _ _ _ _ _ _ turn
    cases went with
    | Sent | Full =>
      cases Library.ok_inj returned
      exact ⟨frames, turned⟩
    | Nothing =>
      obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      exact ⟨frames, turned⟩
    | Retry =>
      obtain ⟨⟨lower, stack, lowerDev⟩, step, returned⟩ := Library.bind_ok_inv returned
      simp only [uncurry_apply_pair] at returned
      obtain ⟨more, lowered⟩ := calls.lower _ _ _ _ _ step
      cases lower with
      | Nothing | Retry =>
        cases Library.ok_inj returned
        exact ⟨frames ++ more, turned.append lowered⟩
      | Full =>
        obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          (cases Library.ok_inj returned; exact ⟨frames ++ more, turned.append lowered⟩)
      | Sent =>
        obtain ⟨⟨continues, drainedState, drainedDev, marked⟩, drain, returned⟩ := Library.bind_ok_inv returned
        simp only [uncurry_apply_pair] at returned
        obtain ⟨last, drained⟩ := lower_drain_tx_trace calls (lower_drain_to_run drain)
        have allFrames := (turned.append lowered).append drained
        obtain ⟨_, pulled, returned⟩ := Library.bind_ok_inv returned
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
          cases continues <;> (cases Library.ok_inj returned; exact ⟨_, allFrames⟩)
  · simp only [enabled] at returned
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩

private theorem blocking_tx_trace (calls : EgressDeviceCalls driver now tcp udp R MB isIp)
    {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    ∃ frames, TxDeviceTrace driver now start.dev frames out.dev := by
  refine run.keeps (Holds := fun s => ∃ frames, TxDeviceTrace driver now start.dev frames s.dev) (fun run => ?_)
    fun _ kept => kept
  cases run with
  | full drain => exact lower_drain_tx_trace calls drain
  | ready drain turns =>
    obtain ⟨first, lower⟩ := lower_drain_tx_trace calls drain
    have transport : ∀ {entry finish : State} {marked after : Bool} {ended : EgressEnd},
        UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) entry marked finish after ended →
        ∃ frames, TxDeviceTrace driver now entry.dev frames finish.dev := by
      intro entry finish marked after ended run
      induction run with
      | stop ran => exact egress_round_tx_trace calls ran
      | next ran _ ih =>
        obtain ⟨first, observed⟩ := egress_round_tx_trace calls ran
        obtain ⟨rest, tail⟩ := ih
        exact ⟨first ++ rest, observed.append tail⟩
    obtain ⟨tail, observed⟩ := transport turns
    exact ⟨first ++ tail, lower.append observed⟩

private theorem resume_tx_trace (calls : EgressDeviceCalls driver now tcp udp R MB isIp)
    {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out) :
    ∃ frames, TxDeviceTrace driver now start.dev frames out.dev := by
  induction run with
  | @stop start finish ready changed pulled phase =>
    have observed := blocking_tx_trace calls (start := { start with sockets := ready })
      (egress_phase_to_run (start := { start with sockets := ready }) phase)
    exact observed
  | @again start mid finish ready changed pulled phase _ ih =>
    obtain ⟨first, observed⟩ := blocking_tx_trace calls
      (egress_phase_to_run (start := { start with sockets := ready }) phase)
    obtain ⟨rest, tail⟩ := ih
    exact ⟨first ++ rest, observed.append tail⟩

/-- Drain, transport turns, retry drains, and resumes observe exactly the
same device and buffers in order. Pulls only update the socket set. -/
theorem egress_loop_tx_trace (calls : EgressDeviceCalls driver now tcp udp R MB isIp)
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    ∃ frames, TxDeviceTrace driver now start.dev frames out.dev := by
  obtain ⟨idle, mid, resume, _, blocking, tail⟩ := run
  obtain ⟨first, observed⟩ := blocking_tx_trace calls blocking
  cases resume with
  | false =>
    cases tail
    exact ⟨first, observed⟩
  | true =>
    obtain ⟨rest, resumed⟩ := resume_tx_trace calls tail
    exact ⟨first ++ rest, observed.append resumed⟩

/-- The two actual device histories of a public poll, joined at the device
returned by receive and threaded through to the public socket sweep. -/
theorem public_poll_device_trace {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (calls : ∀ now isIp, EgressDeviceCalls driver now tcp udp R MB isIp)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ input rx tx,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧ TxDeviceTrace driver input.now input.state.dev tx out.dev := by
  obtain ⟨input, mid, changed, swept, prepared, egress, _, _, _, device⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, received, flag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨tx, transmitted⟩ := egress_loop_tx_trace (calls input.now input.isIp) egress
  exact ⟨input, rx, tx, prepared, received, flag, by simpa only [device] using transmitted⟩

/-- A returned public poll has the complete ordered device history under
the public exact-grant rule for its effective timestamps. -/
theorem public_poll_native_device_trace {start out : State} {timestamp : time.Instant}
    {answer : iface.PollResult} (exactGrant : ∀ now, ExactTxGrant driver now)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ input rx tx,
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
      input.received = !rx.isEmpty ∧ TxDeviceTrace driver input.now input.state.dev tx out.dev :=
  public_poll_device_trace (fun now _ => egress_device_calls_of_exact_grants (exactGrant now)) returned

#print axioms public_poll_native_device_trace

#print axioms egress_loop_tx_trace
#print axioms public_poll_device_trace

end StackGlue.Poll
