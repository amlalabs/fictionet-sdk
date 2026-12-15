import StackProofs.Top.Glue.PollDeviceGrantEmit
import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Top.Glue.PollMultiPoll

/-! # Used-extent TX grant traces directly from native public polls

Defines `GrantFrameOp`, `TxGrantTrace`, `GrantPollStepTrace`, and
`GrantPollSequenceTraces`, recording for every transmitted frame:
- the actual full granted buffer (`len ≤ grantBuf.len`),
- the exact used extent (`len`),
- the exact `len`-byte emitted wire octets (`emitted`), and
- the exact full native writeback (`writtenBuf = grantWriteback grantBuf emitted`)
  passed to `Device.send`,
alongside every denied `transmit` call (`none` or short buffer) and its
untouched writeback.

Derives `TxGrantTrace`, `GrantPollStepTrace`, and `GrantPollSequenceTraces`
directly from every returned native `lower_step`, `turn`, `EgressLoopRun`,
`InterfaceOf.poll`, and `PollSequence` with zero `ExactTxGrant` premise, and
proves exact bidirectional bridges with `TxDeviceTrace` / `PollStepTrace` /
`PollSequenceTraces` under `ExactTxGrant`. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section GrantTraces

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Observable record of one transmitted frame at any native-supported grant
length (`len ≤ grantBuf.len`): input device, requested length, actual full
granted buffer, exact `len`-byte emitted wire octets, exact full buffer written
back to the device (`grantWriteback grantBuf emitted`), and post-send device. -/
structure GrantFrameOp (D : Type) where
  devIn : D
  len : Usize
  grantBuf : Slice U8
  emitted : Slice U8
  writtenBuf : Slice U8
  devOut : D

/-- Project an exact-length `GrantFrameOp` to the legacy `FrameOp`. -/
def GrantFrameOp.toFrameOp (op : GrantFrameOp D) : FrameOp D :=
  ⟨op.devIn, op.len, op.grantBuf, op.writtenBuf, op.devOut⟩

/-- Embed a legacy exact-grant `FrameOp` into `GrantFrameOp`. -/
def FrameOp.toGrantFrameOp (op : FrameOp D) : GrantFrameOp D :=
  ⟨op.devIn, op.len, op.grantBuf, op.bytes, op.bytes, op.devOut⟩

/-- Ordered TX device history for any native-supported grant length
(`len ≤ buf.len`), including every denied call (`none` or short buffer) and its
exact untouched writeback, plus every sent frame's exact used extent and native
writeback passed to `driver.send`. -/
inductive TxGrantTrace (driver : device.Device D) (now : time.Instant) :
    D → List (GrantFrameOp D) → D → Prop
  | nil (dev : D) : TxGrantTrace driver now dev [] dev
  | denied {dev done : D} {len : Usize} {raw : Option (Slice U8)}
      {back : Option (Slice U8) → D} {frames : List (GrantFrameOp D)}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len)
      (rest : TxGrantTrace driver now (back raw) frames done) :
      TxGrantTrace driver now dev frames done
  | sent {dev done sent : D} {len : Usize} {buf emitted written : Slice U8}
      {back : Option (Slice U8) → D} {frames : List (GrantFrameOp D)}
      (transmit : driver.transmit dev now len = ok (some buf, back))
      (enough : len ≤ buf.len)
      (emittedLen : emitted.len = len)
      (writeback : written = grantWriteback buf emitted)
      (send : driver.send (back (some written)) = ok sent)
      (rest : TxGrantTrace driver now sent frames done) :
      TxGrantTrace driver now dev (⟨dev, len, buf, emitted, written, sent⟩ :: frames) done

theorem TxGrantTrace.append {driver : device.Device D} {now : time.Instant}
    {dev mid out : D} {frames rest : List (GrantFrameOp D)}
    (first : TxGrantTrace driver now dev frames mid)
    (next : TxGrantTrace driver now mid rest out) :
    TxGrantTrace driver now dev (frames ++ rest) out := by
  induction first with
  | nil => exact next
  | denied transmit unavailable _ ih => exact .denied transmit unavailable (ih next)
  | sent transmit enough emittedLen writeback send _ ih =>
    exact .sent transmit enough emittedLen writeback send (ih next)

/-- Under `ExactTxGrant`, every `TxGrantTrace` collapses cleanly to
`TxDeviceTrace`, with `grantBuf.len = len` and `writtenBuf = emitted`. -/
theorem TxGrantTrace.toTxDeviceTrace {driver : device.Device D} {now : time.Instant}
    {dev out : D} {frames : List (GrantFrameOp D)}
    (exactGrant : ExactTxGrant driver now)
    (trace : TxGrantTrace driver now dev frames out) :
    TxDeviceTrace driver now dev (frames.map GrantFrameOp.toFrameOp) out ∧
      ∀ op ∈ frames, op.grantBuf.len = op.len ∧ op.writtenBuf = op.emitted := by
  induction trace with
  | nil => exact ⟨.nil _, fun _ h => by cases h⟩
  | denied transmit unavailable _ ih =>
    exact ⟨.denied transmit unavailable ih.1, ih.2⟩
  | sent transmit enough emittedLen writeback send _ ih =>
    have hExact := exactGrant _ _ _ _ transmit enough
    have hSameLen : _ := congrArg UScalar.val (emittedLen.trans hExact.symm)
    have hWritten : _ := writeback.trans (grantWriteback_eq_self hSameLen)
    refine ⟨.sent transmit hExact send ih.1, ?_⟩
    intro op hMem
    cases hMem with
    | head => exact ⟨hExact, hWritten⟩
    | tail _ hTail => exact ih.2 op hTail

/-- Every `TxDeviceTrace` whose emitted frames have exact length embeds into
`TxGrantTrace`. -/
theorem TxDeviceTrace.toTxGrantTrace {driver : device.Device D} {now : time.Instant}
    {dev out : D} {frames : List (FrameOp D)}
    (trace : TxDeviceTrace driver now dev frames out)
    (exactBytes : ∀ op ∈ frames, op.bytes.len = op.len) :
    TxGrantTrace driver now dev (frames.map FrameOp.toGrantFrameOp) out := by
  induction trace with
  | nil => exact .nil _
  | denied transmit unavailable _ ih => exact .denied transmit unavailable (ih exactBytes)
  | sent transmit exactLen send _ ih =>
    have hBytesLen : _ := exactBytes _ (List.Mem.head _)
    have hSame : _ := congrArg UScalar.val (hBytesLen.trans exactLen.symm)
    exact .sent transmit (le_of_eq exactLen.symm) hBytesLen
      (grantWriteback_eq_self hSame).symm send
      (ih (fun op hMem => exactBytes op (List.Mem.tail _ hMem)))

/-- Per-poll ordered RX and used-extent TX device observations for one
completed `InterfaceOf.poll` call. -/
def GrantPollStepTrace
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
    (timestamp : time.Instant) : Prop :=
  ∃ (input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr)
    (rx : List (Slice U8)) (tx : List (GrantFrameOp D)),
    pollBeforeEgress driver tcp udp start timestamp = ok input ∧
    RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
    input.received = !rx.isEmpty ∧
    TxGrantTrace driver input.now input.state.dev tx out.dev

/-- Under `ExactTxGrant`, `GrantPollStepTrace` recovers `PollStepTrace`. -/
theorem GrantPollStepTrace.toPollStepTrace
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant}
    (exactGrant : ∀ ts, ExactTxGrant driver ts)
    (trace : GrantPollStepTrace driver tcp udp start out timestamp) :
    PollStepTrace driver tcp udp start out timestamp := by
  obtain ⟨input, rx, tx, hPrep, hRx, hFlag, hTx⟩ := trace
  exact ⟨input, rx, tx.map GrantFrameOp.toFrameOp, hPrep, hRx, hFlag,
    (hTx.toTxDeviceTrace (exactGrant input.now)).1⟩

/-- Complete per-poll ordered RX and used-extent TX device traces paired with a
`PollSequence`. -/
inductive GrantPollSequenceTraces
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    EgressState R MB D TM UM TE UE B G C O U P Rows Addr →
    List (time.Instant × iface.PollResult) →
    EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop where
  | nil (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) :
      GrantPollSequenceTraces driver tcp udp s [] s
  | cons {s mid out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {ts : time.Instant} {ans : iface.PollResult}
      {rest : List (time.Instant × iface.PollResult)}
      (trace : GrantPollStepTrace driver tcp udp s mid ts)
      (tail : GrantPollSequenceTraces driver tcp udp mid rest out) :
      GrantPollSequenceTraces driver tcp udp s ((ts, ans) :: rest) out

/-- Under `ExactTxGrant`, `GrantPollSequenceTraces` recovers `PollSequenceTraces`. -/
theorem GrantPollSequenceTraces.toPollSequenceTraces
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {calls : List (time.Instant × iface.PollResult)}
    (exactGrant : ∀ ts, ExactTxGrant driver ts)
    (traces : GrantPollSequenceTraces driver tcp udp start calls out) :
    PollSequenceTraces driver tcp udp start calls out := by
  induction traces with
  | nil s => exact .nil s
  | cons trace _ ih => exact .cons (trace.toPollStepTrace exactGrant) ih

end GrantTraces

/-! ## Section 2: Direct native TX grant traces with zero `ExactTxGrant` -/

section NativeGrantTrace

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Every returned `InterfaceOf.lower_step` exposes its exact `TxGrantTrace`
with zero `ExactTxGrant` premise. -/
theorem lower_native_tx_grant_trace
    {s s' : Stack R MB} {dev dev' : D} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, s', dev')) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  unfold iface.egress.InterfaceOf.lower_step at returned
  obtain ⟨⟨plan, stack⟩, _, returned⟩ := Library.bind_ok_inv returned
  cases plan with
  | none =>
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩
  | some plan =>
    change iface.egress.InterfaceOf.lower_send driver stack now dev plan = _ at returned
    unfold iface.egress.InterfaceOf.lower_send at returned
    obtain ⟨len, hLen, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨⟨_, _⟩, lent, returned⟩ := Library.bind_ok_inv returned
    cases transmit_receipt_of_lent lent with
    | denied transmit unavailable =>
      cases Library.ok_inj returned
      exact ⟨[], .denied transmit unavailable (.nil _)⟩
    | granted transmit enough =>
      obtain ⟨⟨_, bytes⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
      cases Library.ok_inj returned
      obtain ⟨emitted, hEmittedLen, _, hWb⟩ := emit_lower_prefix_local hLen enough hEmit
      exact ⟨_, .sent transmit enough hEmittedLen hWb sent (.nil _)⟩

private theorem transport_send_tx_grant_trace {A : Type}
    {dev dev' : D} {len : Usize} {s s' : Stack R MB} {ss ss' : Sockets} {sent : Bool}
    (emit : Slice U8 → Result (Stack R MB × A × Slice U8))
    (write : A → Sockets)
    (prefixLocal : ∀ {buf : Slice U8} {s1 : Stack R MB} {a : A} {bytes : Slice U8}
      (h : len ≤ buf.len), emit buf = ok (s1, a, bytes) →
      ∃ emitted, emitted.len = len ∧
        emit (grantUsedPrefix buf len h) = ok (s1, a, emitted) ∧
        bytes = grantWriteback buf emitted)
    (returned : (do
      let (loan, back) ← iface.egress.lent driver dev now len
      match loan with
      | none => ok (false, s, ss, back none)
      | some buf =>
        let (next, host, bytes) ← emit buf
        let transmitted ← driver.send (back (some bytes))
        ok (true, next, write host, transmitted)) = ok (sent, s', ss', dev')) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  obtain ⟨⟨_, _⟩, lent, returned⟩ := Library.bind_ok_inv returned
  cases transmit_receipt_of_lent lent with
  | denied transmit unavailable =>
    cases Library.ok_inj returned
    exact ⟨[], .denied transmit unavailable (.nil _)⟩
  | granted transmit enough =>
    obtain ⟨⟨_, _, bytes⟩, hEmit, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    obtain ⟨emitted, hEmittedLen, _, hWb⟩ := prefixLocal enough hEmit
    exact ⟨_, .sent transmit enough hEmittedLen hWb sent (.nil _)⟩

private theorem tcp_native_step_tx_grant_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp state now dev ss =
      ok (went, state', dev', ss')) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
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
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      have obs := transport_send_tx_grant_trace
        (tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst s host plan)
        (fun host' => { ss with tcp := { ss.tcp with host := host' } })
        (fun h e => emit_tcp_eth_prefix_local h e) send
      cases sent <;> cases Library.ok_inj returned <;> exact obs
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, s, host⟩, _, returned⟩ := Library.bind_ok_inv returned
    cases plan with
    | None | Retry =>
      cases Library.ok_inj returned
      exact ⟨[], .nil _⟩
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      have obs := transport_send_tx_grant_trace
        (tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst s host plan)
        (fun host' => { ss with tcp := { ss.tcp with host := host' } })
        (fun h e => emit_tcp_ip_prefix_local h e) send
      cases sent <;> cases Library.ok_inj returned <;> exact obs

private theorem udp_native_step_tx_grant_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp state now dev ss =
      ok (went, state', dev', ss')) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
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
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      have obs := transport_send_tx_grant_trace
        (tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst s host plan)
        (fun host' => { ss with udp := { ss.udp with udp := host' } })
        (fun h e => emit_udp_eth_prefix_local h e) send
      cases sent <;> cases Library.ok_inj returned <;> exact obs
  | true =>
    simp only [↓reduceIte] at returned
    obtain ⟨⟨plan, s, host⟩, _, returned⟩ := Library.bind_ok_inv returned
    cases plan with
    | None | Retry =>
      cases Library.ok_inj returned
      exact ⟨[], .nil _⟩
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, returned⟩ := Library.bind_ok_inv returned
      have obs := transport_send_tx_grant_trace
        (tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst s host plan)
        (fun host' => { ss with udp := { ss.udp with udp := host' } })
        (fun h e => emit_udp_ip_prefix_local h e) send
      cases sent <;> cases Library.ok_inj returned <;> exact obs

private theorem tcp_native_run_tx_grant_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {udpMay before after : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay state dev ss before state' dev' ss' after went) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  induction run with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    exact tcp_native_step_tx_grant_trace (isIp := isIp) step
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    obtain ⟨first, sent⟩ := tcp_native_step_tx_grant_trace (isIp := isIp) step
    obtain ⟨rest, tail⟩ := ih
    exact ⟨first ++ rest, sent.append tail⟩

private theorem udp_native_run_tx_grant_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {tcpDue before after : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue state dev ss before state' dev' ss' after went) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  induction run with
  | stop _ step | sentYield step _ => exact udp_native_step_tx_grant_trace (isIp := isIp) step
  | sentMore step _ _ ih =>
    obtain ⟨first, sent⟩ := udp_native_step_tx_grant_trace (isIp := isIp) step
    obtain ⟨rest, tail⟩ := ih
    exact ⟨first ++ rest, sent.append tail⟩

private theorem tcp_native_leg_tx_grant_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {eligible udpMay before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp state now
      dev ss udpMay before else ok (.Nothing, state, dev, ss, before)) =
        ok (went, state', dev', ss', after)) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩
  | true =>
    obtain ⟨_, _, _, run, _, _, _⟩ := tcp_turn_to_run returned
    exact tcp_native_run_tx_grant_trace run

private theorem udp_native_leg_tx_grant_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {eligible tcpDue before after : Bool} {went : iface.Went}
    (returned : (if eligible then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp state now
      dev ss tcpDue before else ok (.Nothing, state, dev, ss, before)) =
        ok (went, state', dev', ss', after)) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  cases eligible with
  | false =>
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩
  | true =>
    obtain ⟨_, run, _⟩ := udp_turn_to_run returned
    exact udp_native_run_tx_grant_trace run

/-- Every returned transport turn exposes its exact `TxGrantTrace` with zero
`ExactTxGrant` premise. -/
theorem transport_turn_native_tx_grant_trace
    {state state' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Sockets}
    {tcpDue udpMay before after : Bool} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp state now dev ss (tcpDue, udpMay) before =
      ok (went, state', dev', ss', after)) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  cases turn : state.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    obtain ⟨frames, observed⟩ := tcp_native_leg_tx_grant_trace ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact ⟨frames, observed⟩
    | Nothing =>
      obtain ⟨next, more⟩ := udp_native_leg_tx_grant_trace (tcpDue := false) rest
      exact ⟨frames ++ next, observed.append more⟩
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at returned
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    obtain ⟨frames, observed⟩ := udp_native_leg_tx_grant_trace ran
    cases first with
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact ⟨frames, observed⟩
    | Nothing =>
      obtain ⟨next, more⟩ := tcp_native_leg_tx_grant_trace (udpMay := false) rest
      exact ⟨frames ++ next, observed.append more⟩

private theorem lower_drain_tx_grant_trace
    {s out : Stack R MB} {dev dev' : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out dev' continues marked) :
    ∃ frames, TxGrantTrace driver now dev frames dev' := by
  induction run with
  | idle ran | blocked ran | retry ran => exact lower_native_tx_grant_trace ran
  | sent ran _ ih =>
    obtain ⟨first, sent⟩ := lower_native_tx_grant_trace ran
    obtain ⟨tail, drained⟩ := ih
    exact ⟨first ++ tail, sent.append drained⟩

private def advanceDeviceGrant : EgressAdvance State → D
  | .next out _ | .stop out _ _ => out.dev

private theorem egress_round_tx_grant_trace
    {start : State} {changed : Bool} {advance : EgressAdvance State}
    (returned : egressRound isIp udpEmpty tcpIdle driver now tcp udp start changed = ok advance) :
    ∃ frames, TxGrantTrace driver now start.dev frames (advanceDeviceGrant advance) := by
  unfold egressRound egressRoundBody at returned
  obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨due, _, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨_, waits⟩, _, returned⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at returned
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at returned
    obtain ⟨⟨went, _, _, _, _⟩, turn, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨frames, turned⟩ := transport_turn_native_tx_grant_trace turn
    cases went with
    | Nothing | Sent | Full =>
      cases Library.ok_inj returned
      exact ⟨frames, turned⟩
    | Retry =>
      obtain ⟨⟨lower, _, _⟩, step, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨more, lowered⟩ := lower_native_tx_grant_trace step
      cases lower with
      | Nothing | Retry | Full =>
        cases Library.ok_inj returned
        exact ⟨frames ++ more, turned.append lowered⟩
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, returned⟩ := Library.bind_ok_inv returned
        obtain ⟨last, drained⟩ := lower_drain_tx_grant_trace (lower_drain_to_run drain)
        have allFrames := (turned.append lowered).append drained
        cases continues with
        | false =>
          cases Library.ok_inj returned
          exact ⟨_, allFrames⟩
        | true =>
          obtain ⟨tcpFirst, _, returned⟩ := Library.bind_ok_inv returned
          cases tcpFirst with
          | false =>
            cases Library.ok_inj returned
            exact ⟨_, allFrames⟩
          | true =>
            obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
            obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
            cases Library.ok_inj returned
            exact ⟨_, allFrames⟩
  · simp only [enabled] at returned
    cases Library.ok_inj returned
    exact ⟨[], .nil _⟩

private theorem blocking_tx_grant_trace
    {start out : State} {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    ∃ frames, TxGrantTrace driver now start.dev frames out.dev := by
  cases run with
  | full drain => exact lower_drain_tx_grant_trace drain
  | ready drain turns =>
    obtain ⟨first, lower⟩ := lower_drain_tx_grant_trace drain
    have transport : ∀ {entry finish : State} {marked after again : Bool},
        UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) entry marked finish after again →
        ∃ frames, TxGrantTrace driver now entry.dev frames finish.dev := by
      intro entry finish marked after again run
      induction run with
      | stop ran => exact egress_round_tx_grant_trace ran
      | next ran _ ih =>
        obtain ⟨first, observed⟩ := egress_round_tx_grant_trace ran
        obtain ⟨rest, tail⟩ := ih
        exact ⟨first ++ rest, observed.append tail⟩
    obtain ⟨tail, observed⟩ := transport turns
    exact ⟨first ++ tail, lower.append observed⟩

private theorem resume_tx_grant_trace
    {start out : State} (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle start out) :
    ∃ frames, TxGrantTrace driver now start.dev frames out.dev := by
  induction run with
  | @stop start finish ready changed pulled phase =>
    exact blocking_tx_grant_trace (start := { start with sockets := ready })
      (egress_phase_to_run (start := { start with sockets := ready }) phase)
  | @again start mid finish ready changed pulled phase _ ih =>
    obtain ⟨first, observed⟩ := blocking_tx_grant_trace
      (egress_phase_to_run (start := { start with sockets := ready }) phase)
    obtain ⟨rest, tail⟩ := ih
    exact ⟨first ++ rest, observed.append tail⟩

/-- Every completed `EgressLoopRun` exposes its exact `TxGrantTrace` with zero
`ExactTxGrant` premise. -/
theorem egress_loop_tx_grant_trace
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    ∃ frames, TxGrantTrace driver now start.dev frames out.dev := by
  obtain ⟨_, _, resume, _, blocking, tail⟩ := run
  obtain ⟨first, observed⟩ := blocking_tx_grant_trace blocking
  cases resume with
  | false =>
    cases tail
    exact ⟨first, observed⟩
  | true =>
    obtain ⟨rest, resumed⟩ := resume_tx_grant_trace tail
    exact ⟨first ++ rest, observed.append resumed⟩

/-- Every returned public `InterfaceOf.poll` exposes its complete ordered RX
and used-extent TX device traces with zero `ExactTxGrant` premise. -/
theorem public_poll_grant_device_trace {start out : State} {timestamp : time.Instant}
    {answer : iface.PollResult}
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    GrantPollStepTrace driver tcp udp start out timestamp := by
  obtain ⟨input, _, _, _, prepared, egress, _, _, _, device⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, received, flag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨tx, transmitted⟩ := egress_loop_tx_grant_trace egress
  exact ⟨input, rx, tx, prepared, received, flag, by simpa only [device] using transmitted⟩

/-- Every completed `PollSequence` exposes its complete per-poll ordered RX and
used-extent TX device traces with zero `ExactTxGrant` premise. -/
theorem pollSequence_grant_traces {start out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (seq : PollSequence driver tcp udp start calls out) :
    GrantPollSequenceTraces driver tcp udp start calls out := by
  induction seq with
  | nil s => exact .nil s
  | cons step _ ih => exact .cons (public_poll_grant_device_trace step) ih

end NativeGrantTrace

#print axioms TxGrantTrace.append
#print axioms TxGrantTrace.toTxDeviceTrace
#print axioms TxDeviceTrace.toTxGrantTrace
#print axioms GrantPollStepTrace.toPollStepTrace
#print axioms GrantPollSequenceTraces.toPollSequenceTraces
#print axioms lower_native_tx_grant_trace
#print axioms transport_turn_native_tx_grant_trace
#print axioms egress_loop_tx_grant_trace
#print axioms public_poll_grant_device_trace
#print axioms pollSequence_grant_traces

end StackGlue.Poll
