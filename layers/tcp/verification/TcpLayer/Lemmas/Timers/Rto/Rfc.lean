import TcpLayer.Lemmas.Timers.Tick.Rfc
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Retransmit
import TcpProtoSpec.SendStream

/-! # Phase 4 RTO R2-close & backoff-burst RFC proofs (`TcpLayerTopTimersRtoRfc`)

Pure-RFC + `RowMatchesInc` bridge for `output.Conn.retransmit_timeout`:
* `sndState_wnd_isSome_of_synAcked`: pure-RFC proof that `synAcked = true → wnd.isSome = true`.
* `thresholds_of_row`: matches the three-expiry R1 policy and the native elapsed R2 settings.
* `reached_of_row`: matches the elapsed component of `Endpoint.reached` to
  `since < FAR ∧ ms ≤ now - since` for all `now : U64`.
* `r2_timeout_close_rfc`: proves `CloseOk ... .timeout` and `TimerCloseCond ... .r2Timeout`
  on Branch 3 (R2 close).
* `rto_backoff_burst_rfc`: composes `TcpLayerTopTimersAuxRfc` over the 1–5 step RTO backoff
  burst (`[.timerExpired] ++ opt[.congestion] ++ opt[.cwndReduced] ++ opt[.negativeAdvice] ++ opt[.reportR1]`)
  to preserve `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `ValidTraceUntimed`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux validTraceUntimed_snoc_cwndReduced)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRtoRfc

variable {Message : Type}

/-- The actual arming decision reads the physical send range and the retained
handoff marker before choosing a new logical origin for the matched record. -/
theorem first_deferred_origin_of_row {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (issUna : row.send.iss.val ≤ row.send.una.val)
    (plan : output.Plan) (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true)
    (origin : row.send.una = row.send.max → row.retrans.first_handoff = .None →
      deferredRtoOrigin inc.agreed (entries inc.log) = none) :
    earliestOutstanding inc.agreed inc.proto = none ∧
      deferredRtoOrigin inc.agreed (entries inc.log) = none := by
  obtain ⟨same, unused⟩ := TcpLayerTopTimersChosen.canArmDeferredFirst_origin row plan ready
  have bounded : row.send.max.val - row.send.una.val ≤ 1073741826 := by rw [same]; simp
  have unaMax : row.send.una.val ≤ row.send.max.val := by rw [same]
  have wire := earliestOutstanding_of_row matched four issUna unaMax bounded
  have noFlight : ¬ row.send.una.val < row.send.max.val := by rw [same]; exact Nat.lt_irrefl _
  exact ⟨wire.trans (ite_eq_right noFlight), origin same unused⟩

/-- An actual first-segment handoff starts the same retry stall in the row and
the endpoint log. Recording the handoff contributes no timer expiry. -/
theorem arm_deferred_first_trace_count {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row armed : conn.Conn B E) (plan : output.Plan) (now : U64)
    (a : Agreed) (tr : List (Entry Message))
    (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true)
    (run : output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed)
    (noFlight : earliestOutstanding a (proj tr) = none)
    (noDeferred : deferredRtoOrigin a tr = none) :
    let position := UInt32.ofNat plan.seq.val
    let syn := decide (armed.incarnation.send.una = armed.incarnation.send.iss)
    let after := tr ++ [.lowerDeferred now.val position syn]
    earliestRtoPosition a after = some (UInt32.ofNat armed.incarnation.send.una.val) ∧
      ordinaryRtoStallSince a after position = some armed.incarnation.retrans.retry_since.val ∧
      armed.incarnation.retrans.retransmissions.val =
        min (retransmissionTimeouts a after position) U8.max ∧
      proj after = proj tr := by
  obtain ⟨same, _, clock, count, _⟩ :=
    TcpLayerTopTimersChosen.arm_deferred_first_count_readback bR bM eR eM row armed plan now ready run
  dsimp only
  refine ⟨?_, ?_, ?_, proj_snoc_lowerDeferred _ _ _ _⟩
  · rw [earliestRtoPosition_snoc_lowerDeferred _ _ _ _ _ noFlight noDeferred]
    rw [same]
  · rw [ordinaryRtoStallSince_snoc_lowerDeferred _ _ _ _ _ noFlight noDeferred, clock]
  · rw [retransmissionTimeouts_snoc_lowerDeferred _ _ _ _ _ noFlight noDeferred, count]
    rfl

/-- The selected first handoff writes the armed row and records its retry
origin in the endpoint history. The ordinary lower callback accompanies it. -/
theorem deferred_chosen_first_trace {M B E Rw Ow Secret : Type}
    (mem : memory.Memory M B E Rw Ow)
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M B E Rw Ow) (now : U64) (at_ : Usize) (row armed : conn.Conn B E) (n : Usize)
    (selected : s.prepared = Prepared.Row at_)
    (rowCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (inRange : at_.val < n.val)
    (oldRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row s.built.plan = true)
    (arm : output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan
      (TcpLayerStepClock.effNow s now) = ok armed)
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Msg)) (reopened : Bool)
    (valid : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (done : NoPendingEndpointObligations cfg a tr reopened)
    (times : ∀ entry ∈ tr, entry.time ≤ (TcpLayerStepClock.effNow s now).val)
    (noFlight : earliestOutstanding a (proj tr) = none)
    (noDeferred : deferredRtoOrigin a tr = none) :
    let tick := TcpLayerStepClock.effNow s now
    let position := UInt32.ofNat s.built.plan.seq.val
    let syn := decide (row.incarnation.send.una = row.incarnation.send.iss)
    let history := tr ++ [.lowerDeferred tick.val position syn]
    let event := TcpLayerTopTimersChosen.firstDeferredEvent at_ row s.built.plan tick
    ∃ next marked, Tcp.deferred_chosen mem s now = ok next ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row next.rows at_ = ok (some marked) ∧
      toHostLog ([.deferred tick.val (slotRecordId at_ row), event] : List (CallsEv Msg)) =
        [.conn (slotRecordId at_ row)
          ⟨some (endsToPair row.ends), none, .entry (.lowerDeferred tick.val position syn)⟩] ∧
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a history reopened ∧
      NoPendingEndpointObligations cfg a history reopened ∧
      earliestRtoPosition a history = some (UInt32.ofNat marked.incarnation.send.una.val) ∧
      ordinaryRtoStallSince a history position = some marked.incarnation.retrans.retry_since.val ∧
      marked.incarnation.retrans.retransmissions.val =
        min (retransmissionTimeouts a history position) U8.max := by
  let tick := TcpLayerStepClock.effNow s now
  have sameSend := (TcpLayerTopTimersChosen.arm_deferred_first_send_frame
    _ _ _ _ row armed s.built.plan tick arm).1
  obtain ⟨rows, turn, run, _, _, reads⟩ := TcpLayerTopTimersChosen.deferred_chosen_row
    mem laws s now at_ row armed n selected rowCount inRange oldRow arm
  obtain ⟨position, clock, count, _⟩ := arm_deferred_first_trace_count
    _ _ _ _ row armed s.built.plan tick a tr ready arm noFlight noDeferred
  rw [sameSend] at position
  have onlySyn : decide (armed.incarnation.send.una = armed.incarnation.send.iss) =
      decide (row.incarnation.send.una = row.incarnation.send.iss) := by rw [sameSend]
  simp only [onlySyn] at position clock count
  obtain ⟨trace, pending⟩ :=
    TcpLayerTopTimersAuxRfc.endpointTraceUntimed_and_noPending_snoc_firstDeferred
      cfgOf secret net tolPpm cfg a tr reopened tick.val _ _ valid done times noFlight noDeferred
  refine ⟨_, TcpLayerTopTimersChosen.deferRow armed, run, ?_, ?_, trace, pending,
    ?_, clock, count⟩
  · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows at_ = _
    simpa using reads at_
  · exact (TcpLayerTopTimersChosen.first_deferred_event_readback at_ row s.built.plan tick).1
  · simpa only [TcpLayerTopTimersChosen.deferRow, sameSend] using position

#print axioms deferred_chosen_first_trace

/-- A first wired segment starts its native retry history without an expiry. -/
theorem first_wire_retry_readback {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (inactive : earliestRtoPosition a tr ≠ some (UInt32.ofNat row.send.una.val))
    (noDeferred : deferredRtoOrigin a tr = none)
    (noStall : stalledSince a tr (UInt32.ofNat row.send.una.val) = none)
    (stream : streamSend a (proj tr) x.seg = true)
    (occupies : TcpProtoSpec.occupies x.seg (UInt32.ofNat row.send.una.val) = true)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row.send.una.val))
    (clock : row.retrans.retry_since.val = x.t) (count : row.retrans.retransmissions = 0#u8) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row.send.una.val) =
        some row.retrans.retry_since.val ∧
      row.retrans.retransmissions.val = min
        (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row.send.una.val)) U8.max := by
  constructor
  · rw [ordinaryRtoStallSince, deferredRtoOrigin_snoc_sent, noDeferred]
    simp only [Option.filter_none, Option.map_none, Option.none_or, clock]
    unfold stalledSince at noStall ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [noStall]
    simp [stream, occupies]
  · rw [retransmissionTimeouts_snoc_first_deferred_send a tr _ x m oldest,
      retransmissionTimeouts_of_no_position a tr _ inactive, count]
    rfl

/-- The first wire send after deferral carries the armed clock and count. -/
theorem first_deferred_retry_readback {B E : Type} (waiting sent : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore) (origin : DeferredSend)
    (deferred : deferredRtoOrigin a tr = some origin)
    (position : origin.seq = UInt32.ofNat waiting.send.una.val)
    (sendUna : sent.send.una = waiting.send.una)
    (clockKept : sent.retrans.retry_since = waiting.retrans.retry_since)
    (countKept : sent.retrans.retransmissions = waiting.retrans.retransmissions)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat sent.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat waiting.send.una.val) =
      some waiting.retrans.retry_since.val)
    (count : waiting.retrans.retransmissions.val = min
      (retransmissionTimeouts a tr (UInt32.ofNat waiting.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val) =
        some sent.retrans.retry_since.val ∧
      sent.retrans.retransmissions.val = min
        (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val)) U8.max := by
  constructor
  · rw [sendUna, clockKept]
    unfold ordinaryRtoStallSince at clock ⊢
    rw [deferredRtoOrigin_snoc_sent]
    simpa [deferred, position] using clock
  · rw [retransmissionTimeouts_snoc_first_deferred_send a tr _ x m oldest, sendUna, countKept]
    exact count

/-- A control send that retains the native armed retry fields keeps the
retry history at the same outstanding position. -/
theorem armed_retry_readback_after_send {B E : Type} (row sent : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (sendUna : sent.send.una = row.send.una)
    (clockKept : sent.retrans.retry_since = row.retrans.retry_since)
    (countKept : sent.retrans.retransmissions = row.retrans.retransmissions)
    (oldest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat sent.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val) =
      some sent.retrans.retry_since.val ∧
      sent.retrans.retransmissions.val = min
        (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat sent.send.una.val)) U8.max := by
  constructor
  · rw [sendUna, clockKept]
    unfold ordinaryRtoStallSince at clock ⊢
    rw [deferredRtoOrigin_snoc_sent]
    cases deferred : (deferredRtoOrigin a tr).filter
        (fun origin => origin.seq == UInt32.ofNat row.send.una.val) with
    | none =>
      simp [deferred] at clock ⊢
      unfold stalledSince at clock ⊢
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
        List.foldl_cons, List.foldl_nil, clock]
      dsimp only
      split <;> rfl
    | some origin => simpa [deferred] using clock
  · rw [retransmissionTimeouts_snoc_first_deferred_send a tr _ x m oldest, sendUna, countKept]
    exact count

/-- A receive cannot create a lower-layer handoff. An ACK that drains
the outstanding wire range also ends an older handoff for that range. -/
theorem deferredOrigin_after_idle_receive (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore)
    (before : deferredRtoOrigin a tr = none ∨
      (earliestOutstanding a (proj tr)).isSome = true)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  conv_lhs =>
    unfold deferredRtoOrigin
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  dsimp only
  rcases before with missing | wire
  · unfold deferredRtoOrigin at missing
    rw [missing]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  · cases prior : earliestOutstanding a (proj tr) with
    | none => simp [prior] at wire
    | some y =>
      have different : ((none : Option UInt32) != some y) = true := rfl
      simp only [prior, after, Option.isSome_some, Bool.true_and, different, ↓reduceIte]

/-- Exact history producer for the idle ECN branch when the prior receive
either had no handoff to carry or acknowledged the last outstanding range. -/
theorem earliestRetry_after_idle_receive (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore)
    (before : deferredRtoOrigin a tr = none ∨
      (earliestOutstanding a (proj tr)).isSome = true)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none) :
    earliestRtoPosition a (tr ++ [.received x m]) = none := by
  simp only [earliestRtoPosition, after, deferredOrigin_after_idle_receive a tr x m before after]
  rfl

#print axioms earliestRetry_after_idle_receive

/-- A receive that leaves the send window open and has no wire flight
keeps the pending lower handoff, its original retry clock and its count. -/
theorem deferred_retry_after_open_window_receive (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (origin : DeferredSend)
    (waiting : deferredRtoOrigin a tr = some origin)
    (before : earliestOutstanding a (proj tr) = none)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none)
    (openBefore : zeroWindowRegime a (proj tr) = false)
    (openAfter : zeroWindowRegime a (proj (tr ++ [.received x m])) = false) :
    let history := tr ++ [.received x m]
    deferredRtoOrigin a history = some origin ∧
    earliestRtoPosition a history = some origin.seq ∧
    ordinaryRtoStallSince a history origin.seq = some origin.time ∧
    retransmissionTimeouts a history origin.seq = retransmissionTimeouts a tr origin.seq := by
  dsimp only
  have retains : deferredRtoOrigin a (tr ++ [.received x m]) = some origin := by
    unfold deferredRtoOrigin at waiting ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
      waiting]
    dsimp only
    simp [before, openBefore, openAfter]
  have position : earliestRtoPosition a (tr ++ [.received x m]) = some origin.seq := by
    simp [earliestRtoPosition, after, retains]
  refine ⟨retains, position, ?_, ?_⟩
  · simp [ordinaryRtoStallSince, retains]
  · simp [retransmissionTimeouts_snoc_received, position, openBefore, openAfter]

#print axioms deferred_retry_after_open_window_receive

/-- A processed zero-window boundary ACK with no wire flight renews the
waiting handoff at the same position and clears its timeout count. -/
theorem deferred_retry_after_window_ack (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (origin : DeferredSend)
    (waiting : deferredRtoOrigin a tr = some origin)
    (before : earliestOutstanding a (proj tr) = none)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none)
    (ack : x.seg.header.flags.ack = true) (processed : x.d.action = .process)
    (boundary : (zeroWindowRegime a (proj tr) ||
      zeroWindowRegime a (proj (tr ++ [.received x m]))) = true) :
    let history := tr ++ [.received x m]
    deferredRtoOrigin a history = some { origin with time := x.t, probe := none } ∧
    earliestRtoPosition a history = some origin.seq ∧
    ordinaryRtoStallSince a history origin.seq = some x.t ∧
    retransmissionTimeouts a history origin.seq = 0 := by
  dsimp only
  have renewed : deferredRtoOrigin a (tr ++ [.received x m]) =
      some { origin with time := x.t, probe := none } := by
    unfold deferredRtoOrigin at waiting ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil, waiting]
    dsimp only
    simp [before, ack, processed, boundary]
  have position : earliestRtoPosition a (tr ++ [.received x m]) = some origin.seq := by
    simp [earliestRtoPosition, after, renewed]
  refine ⟨renewed, position, ?_, ?_⟩
  · simp [ordinaryRtoStallSince, renewed]
  · simp [retransmissionTimeouts_snoc_received, position, ack, processed, boundary]

#print axioms deferred_retry_after_window_ack

private theorem deferredOrigin_after_same_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (noReset : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = false)
    (sameWire : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [sameWire, noReset]

/-- An ignored receive retains the deferred origin, including its absence
before the first handoff. -/
theorem deferredOrigin_after_nonprocess_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (action : x.d.action ≠ .process)
    (send : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr :=
  deferredOrigin_after_same_receive a tr x m (by simp [action])
    (by unfold earliestOutstanding; rw [send])

/-- Plain observations do not change the deferred origin. -/
theorem deferredOrigin_after_plain_entry {M : Type}
    (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (plain : match e with
      | .lowerDeferred .. | .wire (.closed ..) | .received .. => False
      | _ => True) :
    deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  cases e <;> try (first | exact False.elim plain | rfl)
  case wire event =>
    cases event <;> first | exact False.elim plain | rfl

private theorem syn_retry_history_after_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) (y : UInt32)
    (noReset : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = false)
    (sameUna : (sndState a (proj (tr ++ [.received x m]))).una = (sndState a (proj tr)).una)
    (sameWire : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    let history := tr ++ [.received x m]
    earliestRtoPosition a history = some y ∧
      ordinaryRtoStallSince a history y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a history y = retransmissionTimeouts a tr y := by
  dsimp only
  have origin := deferredOrigin_after_same_receive a tr x m noReset sameWire
  have kept : earliestRtoPosition a (tr ++ [.received x m]) = some y := by
    simpa only [earliestRtoPosition, sameWire, origin] using selected
  refine ⟨kept, ?_, ?_⟩
  · unfold ordinaryRtoStallSince
    rw [origin]
    cases physical : earliestOutstanding a (proj tr) with
    | none =>
      cases stored : deferredRtoOrigin a tr with
      | none => simp [earliestRtoPosition, physical, stored] at selected
      | some deferred =>
        have position : deferred.seq = y := by
          simpa [earliestRtoPosition, physical, stored] using selected
        simp [Option.filter_some, position]
    | some first =>
      have position : first = y := by simpa [earliestRtoPosition, physical] using selected
      subst first
      have afterWire : earliestOutstanding a (proj (tr ++ [.received x m])) = some y :=
        sameWire.trans physical
      have outstanding := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding afterWire
      have clocks : stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
        unfold stalledSince
        rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [outstanding, sameUna]
        simp [noReset]
      rw [clocks]
  · rw [retransmissionTimeouts_snoc_received, kept]
    simp [noReset]

/-- Receiving a segment that leaves the SYN unacknowledged at the same send
position keeps the ordinary retry clock and count, even before first emission. -/
theorem syn_retry_history_after_nonadvancing_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) (y : UInt32)
    (unacked : (sndState a (proj tr)).synAcked = false)
    (unackedAfter : (sndState a (proj (tr ++ [.received x m]))).synAcked = false)
    (sameUna : (sndState a (proj (tr ++ [.received x m]))).una = (sndState a (proj tr)).una)
    (sameWire : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    let history := tr ++ [.received x m]
    earliestRtoPosition a history = some y ∧
      ordinaryRtoStallSince a history y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a history y = retransmissionTimeouts a tr y := by
  have openBefore : zeroWindowRegime a (proj tr) = false := by
    simp [zeroWindowRegime, unacked]
  have openAfter : zeroWindowRegime a (proj (tr ++ [.received x m])) = false := by
    simp [zeroWindowRegime, unackedAfter]
  exact syn_retry_history_after_receive a tr x m y (by simp [openBefore, openAfter])
    sameUna sameWire selected

/-- An ignored receive preserves the ordinary retry history when the sender is unchanged. -/
theorem syn_retry_history_after_nonprocess_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) (y : UInt32)
    (action : x.d.action ≠ .process)
    (send : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    let history := tr ++ [.received x m]
    earliestRtoPosition a history = some y ∧
      ordinaryRtoStallSince a history y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a history y = retransmissionTimeouts a tr y :=
  syn_retry_history_after_receive a tr x m y (by simp [action])
    (congrArg (·.una) send) (by unfold earliestOutstanding; rw [send]) selected

/-- Qualifying timeout evidence advances the saturated native count once. -/
theorem due_retransmission_count (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) (count : U8)
    (holdest : earliestRtoPosition a tr = some y)
    (qualified : rtoCounts a tr y = true)
    (hcount : count.val = min (retransmissionTimeouts a tr y) U8.max) :
    (core.num.U8.saturating_add count 1#u8).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired t]) y) U8.max := by
  rw [core.num.U8.saturating_add_val_eq, hcount, retransmissionTimeouts_snoc_timeout,
    holdest]
  simp only [bne_self_eq_false, qualified, Bool.false_eq_true, ↓reduceIte]
  have hone : (1#u8).val = 1 := rfl
  rw [hone]
  simp only [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
  omega

/-- A selected timeout on the retained first handoff counts even with no
physical flight. The open window selects the ordinary clock on both sides. -/
theorem deferred_retry_count_after_expiry {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (window : row.send.window ≠ 0#u64) (openWindow : zeroWindowRegime a (proj tr) = false)
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    (rtoExpiryCount row).val = min (retransmissionTimeouts a (tr ++ [.timerExpired t])
      (UInt32.ofNat row.send.una.val)) U8.max := by
  have actual : rtoExpiryCount row = core.num.U8.saturating_add row.retrans.retransmissions 1#u8 := by
    apply rtoExpiryCount_of_eligible
    · simpa [window] using finite
    · intro answered
      exact window answered.2.1
  have qualified : rtoCounts a tr (UInt32.ofNat row.send.una.val) = true := by
    simp [rtoCounts, rtoStallSince, openWindow, clock]
  rw [actual]
  exact due_retransmission_count a tr _ t _ position qualified count

#print axioms deferred_retry_count_after_expiry

/-- Saturation does not change whether the native count has reached R1. -/
theorem reached_r1_of_native_count (a : Agreed) (tr : List (Entry Message))
    (y : UInt32) (t : Nat) (count : U8)
    (hcount : count.val = min (retransmissionTimeouts a tr y) U8.max) :
    reached a tr y t (.timeouts 3) = decide (3 ≤ count.val) := by
  change decide (3 ≤ retransmissionTimeouts a tr y) = _
  rw [hcount]
  apply decide_eq_decide.mpr
  have hmax : 3 ≤ (U8.max : Nat) := by
    rw [U8.max_eq]
    decide
  omega

/-! ## 1. Pure-RFC helper: `synAcked = true → wnd.isSome = true` -/

private theorem sndStep_synAcked_imp_wnd (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : st.synAcked = true → st.wnd.isSome = true) :
    (sndStep a st pe).synAcked = true → (sndStep a st pe).wnd.isSome = true := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h
      | some _ => exact h
  | received r =>
    dsimp only
    by_cases h1 : r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome
    · simp only [h1, ↓reduceIte]
      intro hsa
      by_cases hold : st.synAcked = true
      · split_ifs
        · rfl
        · exact h hold
      · have hold_f : st.synAcked = false := Bool.eq_false_iff.mpr hold
        simp only [hold_f, Bool.false_or, Bool.and_eq_true] at hsa
        have hlt : lt32 st.una r.seg.header.ack = true := hsa.2.1
        have hle2 : le32 r.seg.header.ack st.nxt = true := hsa.2.2
        have hle1 : le32 st.una r.seg.header.ack = true := by
          unfold le32; simp [hlt]
        simp [hle1, hle2, hold_f, hlt]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

private theorem sndStep_effWnd_le_wnd (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : ∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) :
    ∀ w, (sndStep a st pe).wnd = some w → (sndStep a st pe).effWnd ≤ w.2.2 := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h
      | some _ => exact h
  | received r =>
    dsimp only
    by_cases h1 : r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome
    · simp only [h1, ↓reduceIte]
      split_ifs
      · intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · intro w hw
        exact (Nat.sub_le _ _).trans (h w hw)
      · exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp only [h2, ↓reduceIte]
        intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

/-- The effective window `(sndState a p).effWnd` never exceeds the adopted raw window `w.2.2`
in `(sndState a p).wnd = some w`. -/
theorem sndState_effWnd_le_wnd (a : Agreed) (p : List Event) :
    ∀ w, (sndState a p).wnd = some w → (sndState a p).effWnd ≤ w.2.2 := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      (∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) →
      ∀ w, (xs.foldl (sndStep a) st).wnd = some w → (xs.foldl (sndStep a) st).effWnd ≤ w.2.2 := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe) (sndStep_effWnd_le_wnd a st pe hst)
  unfold sndState
  exact hfold (withPrefix p) SndState.init (fun _ hw => by cases hw)

/-- An adopted zero window is also zero in the native send row. -/
theorem send_window_zero_of_peerAckWindow_zero {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg} {base : UInt32}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (live : row.state ≠ .TimeWait) (issued : row.send.iss.val < row.send.max.val)
    (zero : peerAckWindow inc.agreed inc.proto = some (base, 0)) :
    row.send.window = 0#u64 := by
  unfold peerAckWindow at zero
  cases window : (sndState inc.agreed inc.proto).wnd with
  | none => rw [window] at zero; cases zero
  | some w =>
    rw [window, Option.map_some, Option.some.injEq, Prod.mk.injEq] at zero
    obtain ⟨_, _, effective⟩ := (matched.snd_sync four issued).2.2.2.2.2.1 live
      w.1 w.2.1 w.2.2 window
    have bounded := sndState_effWnd_le_wnd inc.agreed inc.proto w window
    apply UScalar.eq_of_val_eq
    change row.send.window.val = 0
    omega

#print axioms sndState_effWnd_le_wnd
#print axioms send_window_zero_of_peerAckWindow_zero

theorem sndState_wnd_isSome_of_synAcked (a : Agreed) (p : List Event)
    (h : (sndState a p).synAcked = true) :
    (sndState a p).wnd.isSome = true := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      (st.synAcked = true → st.wnd.isSome = true) →
      (xs.foldl (sndStep a) st).synAcked = true → (xs.foldl (sndStep a) st).wnd.isSome = true := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe) (sndStep_synAcked_imp_wnd a st pe hst)
  unfold sndState at h ⊢
  exact hfold (withPrefix p) SndState.init (fun h0 => by cases h0) h

/-- Before our SYN is acknowledged, SND.UNA is our ISS (or nothing is sent
yet and no window is known), and the adopted width is the literal SND.WND:
`sndStep` adopts every window before its first SND.UNA advance. -/
def PreSyn (st : SndState) : Prop :=
  st.synAcked = false →
    (st.iss = none ∧ st.wnd = none) ∨
      (st.iss = some st.una ∧ ∀ w, st.wnd = some w → st.effWnd = w.2.2)

theorem sndStep_preSyn (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : PreSyn st) : PreSyn (sndStep a st pe) := by
  obtain ⟨pre, e⟩ := pe
  intro hs
  cases e with
  | sent t =>
    unfold sndStep at hs ⊢
    dsimp only at hs ⊢
    by_cases hc : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
    · simp only [hc, ↓reduceIte] at hs ⊢; exact h hs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      cases hi : st.iss with
      | none =>
        simp only [hi] at hs ⊢
        by_cases hsy : t.seg.isSyn = true
        · simp only [hsy, ↓reduceIte] at hs ⊢
          rcases h hs with ⟨-, hw⟩ | ⟨hi', -⟩
          · right; exact ⟨by simp, fun w hw' => by rw [hw] at hw'; cases hw'⟩
          · rw [hi] at hi'; cases hi'
        · simp only [hsy, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          rcases h hs with ⟨-, hw⟩ | ⟨hi', -⟩
          · left; exact ⟨hi, hw⟩
          · rw [hi] at hi'; cases hi'
      | some i =>
        simp only [hi] at hs ⊢
        rcases h hs with ⟨hi', -⟩ | ⟨hi', hw⟩
        · rw [hi] at hi'; cases hi'
        · right; exact ⟨hi ▸ hi', hw⟩
  | received r =>
    unfold sndStep at hs ⊢
    dsimp only at hs ⊢
    by_cases hc : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
    · simp only [hc, ↓reduceIte] at hs ⊢
      simp only [Bool.or_eq_false_iff] at hs
      obtain ⟨hs0, hadv⟩ := hs
      rcases h hs0 with ⟨hi, -⟩ | ⟨hi, hw⟩
      · simp [hi] at hc
      · have hadvf : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
          rw [hi] at hadv
          simpa using hadv
        right
        simp only [hadvf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hi, fun w hw' => ?_⟩
        split at hw' <;>
          (split <;> rename_i hcond <;> simp only [hcond, ↓reduceIte] at hw' <;>
            first | (cases hw'; rfl) | exact hw w hw')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      by_cases hc2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true
      · simp only [hc2, ↓reduceIte] at hs ⊢
        rcases h hs with ⟨hi, -⟩ | ⟨hi, -⟩
        · simp [hi] at hc2
        · right; exact ⟨hi, fun w hw' => by cases hw'; rfl⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        exact h hs
  | _ => exact h hs

theorem preSyn_sndState (a : Agreed) (p : List Event) : PreSyn (sndState a p) := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      PreSyn st → PreSyn (xs.foldl (sndStep a) st) := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih _ (sndStep_preSyn a st pe hst)
  unfold sndState
  exact hfold _ _ (fun _ => Or.inl ⟨rfl, rfl⟩)

/-- Before our SYN is acknowledged the adopted width is the literal SND.WND,
so the effective zero test is the literal one. -/
theorem adoptedZero_of_not_synAcked (a : Agreed) (p : List Event)
    (h : (sndState a p).synAcked = false) :
    adoptedZero a p = (match peerAckWindow a p with | some (_, 0) => true | _ => false) := by
  unfold adoptedZero effectiveWindow peerAckWindow
  dsimp only
  rcases preSyn_sndState a p h with ⟨-, hw⟩ | ⟨-, hw⟩
  · rw [hw]; rfl
  · cases hwv : (sndState a p).wnd with
    | none => rfl
    | some w =>
      rw [hw w hwv]
      simp only [Option.map_some, Option.any_some]
      cases w.2.2 <;> rfl

/-! ## 2. `thresholds_of_row` and `reached_of_row` -/

theorem thresholds_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss) :
    let y := UInt32.ofNat row.send.una.val
    let r2 : U64 := if decide (row.send.una = row.send.iss) then row.retrans.r2_syn_ms else row.settings.r2_ms
    thresholds tcpEndpointConfig inc.agreed (entries inc.log) y =
      (.timeouts 3, if r2 = seq.FAR then none else some (.timeoutsAndElapsed 4 r2.val)) := by
  dsimp only
  have hss := hrm.snd_sync hft (by omega)
  have hproto : proj (entries inc.log) = inc.proto := rfl
  unfold thresholds
  dsimp only
  rw [hproto, hss.1]
  by_cases hsyn : row.send.una = row.send.iss
  · have hsa_f : (sndState inc.agreed inc.proto).synAcked = false := hsyn_acked.mpr hsyn
    have hr2_ne : (180000#u64) ≠ seq.FAR := by
      intro h
      have hv := congrArg UScalar.val h
      rw [seq_FAR_nat] at hv
      have h180 : (180000#u64).val = 180000 := rfl
      omega
    simp only [hsyn, decide_true, beq_self_eq_true, hsa_f, Bool.not_false, Bool.and_true, ↓reduceIte,
      hr2s, hr2_ne, tcpEndpointConfig, r2AboveR1]
    rfl
  · have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      cases hs : (sndState inc.agreed inc.proto).synAcked with
      | true => rfl
      | false => exact absurd (hsyn_acked.mp hs) hsyn
    simp only [hsyn, decide_false, hsa_t, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, tcpEndpointConfig]
    have hset := hrm.settings_sync.2.2.1
    dsimp only [tcpEndpointConfig] at hset
    rw [hset]

/-- A due first-SYN timer advances the same saturated count even while the
selected SYN still has no physical flight. -/
theorem deferred_syn_due_trace_count {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max) :
    (rtoExpiryCount row).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired t])
        (UInt32.ofNat row.incarnation.send.una.val)) U8.max := by
  have qualified : rtoCounts a tr (UInt32.ofNat row.incarnation.send.una.val) = true := by
    simp [rtoCounts, rtoStallSince, zeroWindowRegime, unacknowledged, clock]
  have nativeCount : rtoExpiryCount row =
      core.num.U8.saturating_add row.incarnation.retrans.retransmissions 1#u8 := by
    have stillSyn : row.send.una = row.send.iss := syn
    apply rtoExpiryCount_of_eligible
    · simpa only [stillSyn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] using finite
    · exact fun answered => answered.1 stillSyn
  rw [nativeCount]
  exact due_retransmission_count a tr _ t _ position qualified count

/-- The native count checked by the SYN R2 selector is a lower bound on the
number of qualifying expiries in the history through this tick. This also
covers an already emitted SYN. -/
theorem syn_r2_count_at_selected_expiry {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (selected : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val) :
    4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired t]) (UInt32.ofNat row.incarnation.send.una.val) := by
  have exactCount := deferred_syn_due_trace_count row a tr t syn unacknowledged finite
    position clock count
  have threshold : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
  have reached : 3 < (rtoExpiryCount row).val := threshold ▸ selected
  rw [exactCount] at reached
  exact Nat.le_trans (Nat.succ_le_of_lt reached) (Nat.min_le_left _ _)

#print axioms syn_r2_count_at_selected_expiry

/-- The expiry reaches the SYN R2 threshold exactly at the native counted
deadline, including while the first handoff is still deferred. -/
theorem deferred_syn_r2_readback {B E : Type} (row : conn.Conn B E)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (now : U64)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.incarnation.retrans.retry_since.val,
        UInt32.ofNat row.incarnation.send.una.val, true, none⟩)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed 180000)) :
    let y := UInt32.ofNat row.incarnation.send.una.val
    (thresholds cfg a tr y).2 = some (.timeoutsAndElapsed 4 180000) ∧
      r2ReachedAtTimeout a tr y now.val (.timeoutsAndElapsed 4 180000) =
        decide (4 ≤ (rtoExpiryCount row).val ∧
          row.incarnation.retrans.retry_since.val + 180000 ≤ now.val) := by
  dsimp only
  let y := UInt32.ofNat row.incarnation.send.una.val
  have clock : ordinaryRtoStallSince a tr y = some row.incarnation.retrans.retry_since.val := by
    simp [ordinaryRtoStallSince, origin, y]
  have afterCount := deferred_syn_due_trace_count row a tr now.val syn unacknowledged finite
    position clock count
  have projection : proj (tr ++ [.timerExpired now.val]) = proj tr := by
    unfold proj
    rw [List.filterMap_append]
    exact List.append_nil _
  have dueClock : rtoStallSince a (tr ++ [.timerExpired now.val]) y =
      some row.incarnation.retrans.retry_since.val := by
    simp [rtoStallSince, zeroWindowRegime, projection, unacknowledged,
      ordinaryRtoStallSince, deferredRtoOrigin_snoc_timer, origin, y]
  constructor
  · simp [thresholds, origin, unacknowledged, r1, r2, r2AboveR1]
  · change TcpProtoSpec.reached a (tr ++ [.timerExpired now.val]) y now.val
      (.timeoutsAndElapsed 4 180000) = _
    have reachesCount : (4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) ↔
        (4 ≤ (rtoExpiryCount row).val) := by
      change (rtoExpiryCount row).val =
        min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max at afterCount
      rw [afterCount]
      have ceiling : 4 ≤ U8.max := by
        norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
      omega
    simp only [TcpProtoSpec.reached, dueClock, Option.any_some, reachesCount]
    by_cases enough : 4 ≤ (rtoExpiryCount row).val <;> simp [enough]

#print axioms deferred_syn_r2_readback

/-- An open-window data handoff uses the same prospective count and elapsed
clock in RFC R2 and in the native ordinary timeout selector. -/
theorem deferred_data_r2_readback {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (now : U64) (ms : Nat)
    (window : row.send.window ≠ 0#u64) (openWindow : zeroWindowRegime a (proj tr) = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, false, none⟩)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.send.una.val))
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    r2ReachedAtTimeout a tr (UInt32.ofNat row.send.una.val) now.val (.timeoutsAndElapsed 4 ms) =
      decide (4 ≤ (rtoExpiryCount row).val ∧ row.retrans.retry_since.val + ms ≤ now.val) := by
  let y := UInt32.ofNat row.send.una.val
  have clock : ordinaryRtoStallSince a tr y = some row.retrans.retry_since.val := by
    simp [ordinaryRtoStallSince, origin, y]
  have afterCount := deferred_retry_count_after_expiry row a tr now.val window openWindow
    finite position clock count
  have projection : proj (tr ++ [.timerExpired now.val]) = proj tr :=
    TcpLayerTopTimersTickRfc.proj_snoc_timerExpired tr now.val
  have dueClock : rtoStallSince a (tr ++ [.timerExpired now.val]) y =
      some row.retrans.retry_since.val := by
    simp [rtoStallSince, projection, openWindow, ordinaryRtoStallSince,
      deferredRtoOrigin_snoc_timer, origin, y]
  change reached a (tr ++ [.timerExpired now.val]) y now.val (.timeoutsAndElapsed 4 ms) = _
  have reachesCount : (4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) ↔
      (4 ≤ (rtoExpiryCount row).val) := by
    change (rtoExpiryCount row).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max at afterCount
    rw [afterCount]
    have ceiling : 4 ≤ U8.max := by
      norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
    omega
  simp only [reached, dueClock, Option.any_some, reachesCount]
  by_cases enough : 4 ≤ (rtoExpiryCount row).val <;> simp [enough]

#print axioms deferred_data_r2_readback

/-- A waiting zero-window probe that has not been answered counts from its
own logical clock, even before the deferred segment has reached the wire. -/
theorem deferred_probe_r2_readback {B E : Type} (row : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (now : U64) (ms : Nat)
    (notSyn : row.send.una ≠ row.send.iss) (window : row.send.window = 0#u64)
    (closedWindow : zeroWindowRegime a (proj tr) = true)
    (unanswered : row.probe_answered ≠ conn.Answered.Yes)
    (noReply : probesAnswered a (proj tr) = false)
    (origin : deferredRtoOrigin a tr = some ⟨row.retrans.retry_since.val,
      UInt32.ofNat row.send.una.val, false, some row.retrans.probe_since.val⟩)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.send.una.val))
    (finite : row.retrans.probe_since.val < seq.FAR.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max) :
    let y := UInt32.ofNat row.send.una.val
    (rtoExpiryCount row).val = min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max ∧
    r2ReachedAtTimeout a tr y now.val (.timeoutsAndElapsed 4 ms) =
      decide (4 ≤ (rtoExpiryCount row).val ∧ row.retrans.probe_since.val + ms ≤ now.val) := by
  dsimp only
  let y := UInt32.ofNat row.send.una.val
  have actual : rtoExpiryCount row = core.num.U8.saturating_add row.retrans.retransmissions 1#u8 := by
    apply rtoExpiryCount_of_eligible
    · simpa [notSyn, window] using finite
    · exact fun answered => unanswered answered.2.2
  have qualified : rtoCounts a tr y = true := by
    simp [rtoCounts, rtoStallSince, rtoProbeSince, closedWindow, noReply, origin, y, Option.filter_some]
  have afterCount : (rtoExpiryCount row).val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) U8.max := by
    rw [actual]
    exact due_retransmission_count a tr y now.val _ position qualified count
  refine ⟨afterCount, ?_⟩
  have projection := TcpLayerTopTimersTickRfc.proj_snoc_timerExpired tr now.val
  have dueClock : rtoStallSince a (tr ++ [.timerExpired now.val]) y =
      some row.retrans.probe_since.val := by
    simp [rtoStallSince, rtoProbeSince, projection, closedWindow,
      deferredRtoOrigin_snoc_timer, origin, y, Option.filter_some]
  change reached a (tr ++ [.timerExpired now.val]) y now.val (.timeoutsAndElapsed 4 ms) = _
  have reachesCount : (4 ≤ retransmissionTimeouts a (tr ++ [.timerExpired now.val]) y) ↔
      (4 ≤ (rtoExpiryCount row).val) := by
    rw [afterCount]
    have cap : 4 ≤ U8.max := by
      norm_num [U8.max, UScalar.max, U8.numBits, UScalarTy.numBits]
    omega
  simp only [reached, dueClock, Option.any_some, reachesCount]
  by_cases enough : 4 ≤ (rtoExpiryCount row).val <;> simp [enough]

#print axioms deferred_probe_r2_readback

/-- An unsent local SYN has introduced no ECN marking in any prefix. -/
private theorem no_ecn_mark_before_first_syn (tr : List (Entry Message))
    (noSyn : ourSyns (proj tr) = []) (i : Nat) :
    ecnMayMark (proj (tr.take i)) = false := by
  unfold ecnMayMark
  have noSetup : ((txs (proj (tr.take i))).any (·.seg.isEcnSetup)) = false := by
    apply Bool.eq_false_iff.mpr
    intro setup
    obtain ⟨x, pref, marked⟩ := List.any_eq_true.mp setup
    have hasSyn : x.seg.isSyn = true := by
      unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
        Segment.isInitialSyn Segment.isSynAck at marked
      by_cases flag : x.seg.header.flags.syn = true
      · exact flag
      · simp [Bool.eq_false_iff.mpr flag] at marked
    have whole : x ∈ txs (proj tr) := by
      obtain ⟨ev, hEv, hTx⟩ := List.mem_filterMap.mp pref
      obtain ⟨entry, hEntry, hProj⟩ := List.mem_filterMap.mp hEv
      exact List.mem_filterMap.mpr ⟨ev, List.mem_filterMap.mpr
        ⟨entry, List.mem_of_mem_take hEntry, hProj⟩, hTx⟩
    have sent : x.seg ∈ ourSyns (proj tr) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem whole, hasSyn⟩
    exact (List.not_mem_nil (noSyn ▸ sent)).elim
  simp [noSetup]

theorem reached_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64) (ms : Nat)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hretry_since_le : row.retrans.retry_since.val ≤ now.val)
    (hprobe_since_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (logicalClock : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (hfinite :
      (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
        then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val ∨ 0 < ms) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    reached inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) now.val (.elapsed ms) =
      decide (since.val < seq.FAR.val ∧ ms ≤ now.val - since.val) := by
  dsimp only
  have hss := hrm.snd_sync hft (by omega)
  have hrs := hrm.retrans_sync hft hmax
  have hproto : proj (entries inc.log) = inc.proto := rfl
  have hpr := hrs.2.2.1
  have hnow_le : now.val ≤ seq.FAR.val := by
    have hb := now.hBounds
    rw [seq_FAR_nat]
    dsimp only [UScalar.max, UScalarTy.numBits] at hb
    omega
  have haux : ∀ s : U64, s.val ≤ now.val → (s.val < seq.FAR.val ∨ 0 < ms) →
      decide (s.val + ms ≤ now.val) = decide (s.val < seq.FAR.val ∧ ms ≤ now.val - s.val) := by
    intro s hsle hfinite
    apply decide_eq_decide.mpr
    constructor
    · intro h; exact ⟨by rcases hfinite with h | h <;> omega, by omega⟩
    · rintro ⟨_, h2⟩; omega
  simp only [reached, rtoStallSince]
  rw [hproto]
  by_cases hsyn : row.send.una = row.send.iss
  · have hsa_f := hsyn_acked.mpr hsyn
    simp only [zeroWindowRegime, hsa_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hsyn, decide_true, Bool.not_true]
    rw [← hsyn, logicalClock]
    simp only [Option.any_some]
    exact haux row.retrans.retry_since hretry_since_le (by simpa [hsyn] using hfinite)
  · have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      cases hs : (sndState inc.agreed inc.proto).synAcked with
      | true => rfl
      | false => exact absurd (hsyn_acked.mp hs) hsyn
    simp only [zeroWindowRegime, hsa_t, Bool.true_and]
    have hwnd_some := sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa_t
    cases hw : (sndState inc.agreed inc.proto).wnd with
    | none => rw [hw] at hwnd_some; cases hwnd_some
    | some w =>
      obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 hw
      have hadz : adoptedZero inc.agreed inc.proto = (row.send.window.val == 0) := by
        unfold adoptedZero effectiveWindow
        dsimp only
        rw [hw]
        simp only [Option.map_some, Option.any_some]
        rw [hw_eq]
      rw [hadz]
      by_cases hwz : row.send.window = 0#u64
      · have hwzv : row.send.window.val = 0 := by rw [hwz]; rfl
        simp only [hsyn, decide_false, Bool.not_false, hwz, beq_self_eq_true, Bool.and_true,
          ↓reduceIte, hwzv]
        rw [hpr hwz]
        by_cases hpf : row.retrans.probe_since = seq.FAR
        · simp [hpf]
        · simp only [hpf, ↓reduceIte, Option.any_some]
          have hple : row.retrans.probe_since.val ≤ now.val := by
            rcases hprobe_since_le with h | h
            · exact absurd h hpf
            · exact h
          exact haux row.retrans.probe_since hple (by simpa [hsyn, hwz] using hfinite)
      · have hwzn : row.send.window.val ≠ 0 := fun h => hwz (UScalar.eq_of_val_eq h)
        have hbz : (row.send.window == 0#u64) = false := by simp [hwz]
        simp only [hsyn, decide_false, Bool.not_false, hbz, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        have hb0 : (row.send.window.val == 0) = false := by simp [hwzn]
        simp only [hb0, Bool.false_eq_true, ↓reduceIte, logicalClock, Option.any_some]
        exact haux row.retrans.retry_since hretry_since_le (by simpa [hwz] using hfinite)

/-- The unacknowledged SYN's source stall clock is its first transmission. -/
theorem first_transmission_eq_una_since_of_syn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hmax : row.send.una.val < row.send.max.val) (hsyn : row.send.una = row.send.iss) :
    (transmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 =
      some row.retrans.una_since.val := by
  have hss := hrm.snd_sync hft (by rw [← hsyn]; exact hmax)
  have hsa : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
    change (sndState inc.agreed inc.proto).synAcked = false
    rw [hss.2.2.2.1, hsyn]
    simp
  exact (TcpProtoSpec.SendStream.stalledSince_eq_transmissions_of_syn_unacked
    inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) hsa).symm.trans
      (hrm.retrans_sync hft hmax).1

/-! ## 3. Branch 3 (R2 close) RFC justification -/

private theorem deferred_origin_clocks_le {a : Agreed} {tr : List (Entry Message)} {now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) :
    ∀ o, deferredRtoOrigin a tr = some o → o.time ≤ now ∧ ∀ t, o.probe = some t → t ≤ now := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro o origin
    cases origin
  | append_singleton tr e ih =>
    intro o origin
    have previous := ih (fun entry mem => times entry (List.mem_append_left _ mem))
    have current := times e (List.mem_append_right _ (List.mem_singleton_self _))
    unfold deferredRtoOrigin at origin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at origin
    try dsimp only at origin
    split at origin
    · split at origin
      · obtain rfl := Option.some.inj origin
        refine ⟨current, fun t probe => ?_⟩
        dsimp only at probe
        split at probe
        · obtain rfl := Option.some.inj probe
          exact current
        · cases probe
      · exact previous _ origin
    · cases origin
    · split at origin
      · cases origin
      · split at origin
        · split at origin
          · cases origin
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp origin
            exact ⟨current, fun _ probe => by cases probe⟩
        · exact previous _ origin
    · exact previous _ origin

theorem deferred_origin_time_le {a : Agreed} {tr : List (Entry Message)} {now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) (o : DeferredSend) (origin : deferredRtoOrigin a tr = some o) :
    o.time ≤ now :=
  (deferred_origin_clocks_le times o origin).1

private theorem stalled_since_time_le {a : Agreed} {tr : List (Entry Message)}
    {y : UInt32} {now : Nat} (times : ∀ e ∈ tr, e.time ≤ now) :
    ∀ t, stalledSince a tr y = some t → t ≤ now := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro t clock
    cases clock
  | append_singleton tr e ih =>
    intro t clock
    have previous := ih (fun entry mem => times entry (List.mem_append_left _ mem))
    have current := times e (List.mem_append_right _ (List.mem_singleton_self _))
    unfold stalledSince at clock
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at clock
    try dsimp only at clock
    split at clock
    · split at clock
      · cases old : stalledSince a tr y with
        | none =>
          change (stalledSince a tr y).or _ = some t at clock
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact current
        | some oldTime =>
          change (stalledSince a tr y).or _ = some t at clock
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact previous _ old
      · exact previous _ clock
    · split at clock
      · cases clock
      · split at clock
        · obtain rfl := Option.some.inj clock
          exact current
        · exact previous _ clock
    · split at clock
      · exact previous _ clock
      · cases clock

private theorem probe_clock_time_le {a : Agreed} {tr : List (Entry Message)}
    {y : UInt32} {now : Nat} (times : ∀ e ∈ tr, e.time ≤ now) :
    ∀ t, (probeTransmissions a tr y).2 = some t → t ≤ now := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro t clock
    cases clock
  | append_singleton tr e ih =>
    intro t clock
    have previous := ih (fun entry mem => times entry (List.mem_append_left _ mem))
    have current := times e (List.mem_append_right _ (List.mem_singleton_self _))
    unfold probeTransmissions at clock
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at clock
    try dsimp only at clock
    split at clock
    · split at clock
      · change (probeTransmissions a tr y).2.or _ = some t at clock
        cases old : (probeTransmissions a tr y).2 with
        | none =>
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact current
        | some oldTime =>
          rw [old] at clock
          obtain rfl := Option.some.inj clock
          exact previous _ old
      · exact previous _ clock
    · split at clock
      · cases clock
      · exact previous _ clock
    · split at clock
      · exact previous _ clock
      · cases clock

theorem ordinary_rto_time_le {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {t now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) (clock : ordinaryRtoStallSince a tr y = some t) : t ≤ now := by
  unfold ordinaryRtoStallSince at clock
  cases h : ((deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)).map (·.time) with
  | none => exact stalled_since_time_le times t (by simpa [h] using clock)
  | some time =>
    obtain ⟨o, origin, selected⟩ := Option.map_eq_some_iff.mp h
    have bound := deferred_origin_time_le times o (Option.filter_eq_some_iff.mp origin).1
    have same : time = t := Option.some.inj (by simpa [h] using clock)
    exact (selected.trans same) ▸ bound

theorem rto_stall_time_le {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {t now : Nat}
    (times : ∀ e ∈ tr, e.time ≤ now) (clock : rtoStallSince a tr y = some t) : t ≤ now := by
  unfold rtoStallSince at clock
  split at clock
  · unfold rtoProbeSince at clock
    cases h : ((deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)).bind (·.probe) with
    | none => exact probe_clock_time_le times t (by simpa [h] using clock)
    | some time =>
      obtain ⟨o, origin, probe⟩ := Option.bind_eq_some_iff.mp h
      have bound := (deferred_origin_clocks_le times o (Option.filter_eq_some_iff.mp origin).1).2 time probe
      have same : time = t := Option.some.inj (by simpa [h] using clock)
      exact same ▸ bound
  · exact ordinary_rto_time_le times clock

/-- An R2 close uses the synchronized logical retry clock, including any
wait for the first lower handoff. The counted expiry applies to that same position. -/
theorem r2_timeout_close_of_logical_clock {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)

    (hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤ (now.val : Rat))
    (times : ∀ e ∈ entries inc.log, e.time ≤ now.val)
    (clock : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
        then row.retrans.probe_since.val else row.retrans.retry_since.val))
    (hcount : 4 ≤ retransmissionTimeouts inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val))
    (hr2_hit :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2Timeout := by
  dsimp only at hr2_hit
  have htw_f : timeWait inc.agreed inc.proto = false := by
    have hst := (hrm.state_sync hft).1
    cases hs : row.state with
    | TimeWait => exact absurd hs hnot_tw
    | Listen | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      rw [hs] at hst; exact hst
  refine ⟨htw_f, hut_false, ?_, fun i x m hi ha hece hecn hred c hc hcwnd hno_te =>
    hece_ok i x m hi ha hece hecn hred c hc hcwnd (fun j h1 h2 e' hj => by
      have h := hno_te j h1 h2 e' hj; cases e' <;> exact h)⟩
  set syn : Bool := decide (row.send.una = row.send.iss)
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  have hr2_ne : r2 ≠ seq.FAR := fun h => by rw [h] at hr2_hit; omega
  have hpa_f : probesAnswered inc.agreed inc.proto = false := by
    by_cases hs : row.send.una = row.send.iss
    · exact hsyn_no_pa hs
    · cases hpa : probesAnswered inc.agreed inc.proto with
      | false => rfl
      | true =>
        obtain ⟨hw, hp⟩ := ((hrm.alive_sync hft).2.2.1 hnot_tw).mpr hpa
        exact absurd ⟨hs, hw, hp⟩ hr2_hit.2.2.2
  have heo := earliestOutstanding_of_row hrm hft hiss (Nat.le_of_lt hmax) hdiff
  rw [ite_eq_left hmax] at heo
  have hth := thresholds_of_row hrm hft hiss hmax hr2s hsyn_acked
  have position : earliestRtoPosition inc.agreed (entries inc.log) =
      some (UInt32.ofNat row.send.una.val) := by
    simp [earliestRtoPosition, heo, show proj (entries inc.log) = inc.proto from rfl]
  refine ⟨UInt32.ofNat row.send.una.val, .timeoutsAndElapsed 4 r2.val, hpa_f, position, ?_, ?_, ?_⟩
  · rw [hth]
    change (Threshold.timeouts 3,
      if r2 = seq.FAR then none else some (Threshold.timeoutsAndElapsed 4 r2.val)).2 =
        some (Threshold.timeoutsAndElapsed 4 r2.val)
    dsimp only
    rw [ite_eq_right hr2_ne]
  · have hout := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding heo
    rw [reached_timeoutsAndElapsed, reached_elapsed_snoc_timeout _ _ _ _ _ hout,
      Bool.and_eq_true]
    refine ⟨decide_eq_true hcount, ?_⟩
    have elapsed := hr2_hit.2.2.1
    have sinceLE := rto_stall_time_le times clock
    unfold reached
    rw [clock]
    simp only [Option.any_some, decide_eq_true_eq]
    by_cases hu : row.send.una = row.send.iss <;>
      by_cases hw : row.send.window = 0#u64 <;>
      simp [syn, hu, hw] at elapsed sinceLE ⊢ <;> omega
  · intro haw f hf
    unfold awaitingSynAck at haw
    have hnsyn : (sndState inc.agreed inc.proto).synAcked = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at haw; exact haw.2
    have hsyn_eq : row.send.una = row.send.iss := hsyn_acked.mp hnsyn
    have hout := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding heo
    rw [TcpLayerTopTimersCloseRfc.snoc_timerExpired_ordinaryRtoStallSince _ _ _ _ hout] at hf
    have ordinary : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        some row.retrans.retry_since.val := by
      have hnsyn' : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hnsyn
      simpa [rtoStallSince, zeroWindowRegime, hnsyn', hsyn_eq] using clock
    rw [ordinary] at hf
    have hf_le : f ≤ row.retrans.retry_since.val := by cases hf; exact Nat.le_refl _
    have hr2_val : r2.val = 180000 := by
      simp [r2, syn, hsyn_eq, hr2s]
    have hsince_eq : (if (!syn && (row.send.window == 0#u64)) = true
        then row.retrans.probe_since else row.retrans.retry_since) = row.retrans.retry_since := by
      simp [syn, hsyn_eq]
    have hge := hr2_hit.2.2.1
    rw [hsince_eq, hr2_val] at hge
    omega

#print axioms r2_timeout_close_of_logical_clock

theorem r2_timeout_close_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (times : ∀ e ∈ entries inc.log, e.time ≤ now.val)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)

    (hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤ (now.val : Rat))
    (noDeferred : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (sameClock : row.retrans.retry_since = row.retrans.una_since)
    (hcount : 4 ≤ retransmissionTimeouts inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val))
    (hr2_hit :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2Timeout := by
  apply r2_timeout_close_of_logical_clock now hrm hft hnot_tw hiss hmax hdiff hr2s hsyn_acked
    hsyn_no_pa hut_false hece_ok times ?_ hcount hr2_hit
  have hss := hrm.snd_sync hft (by omega)
  have hrs := hrm.retrans_sync hft hmax
  have projected : proj (entries inc.log) = inc.proto := rfl
  have hpr : row.send.window = 0#u64 →
      (probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 =
        (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val) :=
    fun hw => by
      have h := hrs.2.2.1 hw
      simp only [rtoProbeSince, noDeferred, Option.filter_none, Option.bind_none,
        Option.none_or] at h
      exact h
  unfold rtoStallSince
  simp only [ordinaryRtoStallSince, rtoProbeSince, noDeferred,
    Option.filter_none, Option.map_none, Option.bind_none, Option.none_or]
  rw [projected]
  by_cases syn : row.send.una = row.send.iss
  · have notAcked := hsyn_acked.mpr syn
    simp only [zeroWindowRegime, notAcked, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      syn, ne_eq, not_true_eq_false, false_and]
    rw [← syn]
    simpa [sameClock] using hrs.1
  · have acked : (sndState inc.agreed inc.proto).synAcked = true := by
      cases result : (sndState inc.agreed inc.proto).synAcked
      · exact absurd (hsyn_acked.mp result) syn
      · rfl
    simp only [zeroWindowRegime, acked, Bool.true_and]
    have window := sndState_wnd_isSome_of_synAcked inc.agreed inc.proto acked
    cases read : (sndState inc.agreed inc.proto).wnd with
    | none => rw [read] at window; cases window
    | some w =>
      obtain ⟨_, _, equal⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 read
      have zero : adoptedZero inc.agreed inc.proto = (row.send.window.val == 0) := by
        unfold adoptedZero effectiveWindow
        dsimp only
        rw [read]
        simp only [Option.map_some, Option.any_some]
        rw [equal]
      rw [zero]
      by_cases noWindow : row.send.window = 0#u64
      · have nativeZero : row.send.window.val = 0 := by rw [noWindow]; rfl
        have armed : row.retrans.probe_since ≠ seq.FAR := by
          intro far
          have finite := hr2_hit.1
          simp [syn, noWindow, far] at finite
        rw [nativeZero]
        have uZero : (0#u64).val = 0 := rfl
        simp [uZero, syn, noWindow, hpr noWindow, armed]
      · have positive : row.send.window.val ≠ 0 := fun eq => noWindow (UScalar.eq_of_val_eq eq)
        simp [positive, noWindow, sameClock, hrs.1]

/-- Below the native counted R2 limit, the waiting first SYN records a
timer expiry on its retained handoff clock. No wire transmission has started
the physical user timeout or the ECN reaction clock. -/
theorem deferred_syn_backoff_cond {B E : Type} (row : conn.Conn B E)
    (cfg : EndpointConfig) (net : Network) (a : Agreed) (tr : List (Entry Message)) (now : U64)
    (syn : row.send.una = row.send.iss)
    (noSyn : ourSyns (proj tr) = [])
    (noFlight : earliestOutstanding a (proj tr) = none)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, true, none⟩)
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max)
    (belowR2 : ¬ (4 ≤ (rtoExpiryCount row).val ∧ row.retrans.retry_since.val + 180000 ≤ now.val))
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed 180000)) :
    TimerAuxCond net cfg a tr now.val .timerExpired := by
  let pos := UInt32.ofNat row.send.una.val
  have oldest : earliestRtoPosition a tr = some pos := by
    simp [earliestRtoPosition, noFlight, origin, pos]
  obtain ⟨threshold, decision⟩ :=
    deferred_syn_r2_readback row cfg a tr now syn unacknowledged origin oldest finite count r1 r2
  refine ⟨by simp [userTimeoutExpiredAt, noFlight], ?_, ?_⟩
  · intro y selected limit thresholdRead reached
    have same := Option.some.inj (selected.symm.trans oldest)
    subst y
    rw [threshold] at thresholdRead
    obtain rfl := Option.some.inj thresholdRead
    rw [decision] at reached
    exact (belowR2 (of_decide_eq_true reached)).elim
  · intro i x m _ _ _ _ marked
    rw [no_ecn_mark_before_first_syn tr noSyn i] at marked
    cases marked

#print axioms deferred_syn_backoff_cond

/-- A counted expiry can close the waiting first SYN before any wire
transmission. The handshake minimum has no physical first send to check. -/
theorem deferred_syn_close_cond {B E : Type} (row : conn.Conn B E)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (now : U64)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (noSyn : ourSyns (proj tr) = [])
    (noFlight : earliestOutstanding a (proj tr) = none)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.incarnation.retrans.retry_since.val,
        UInt32.ofNat row.incarnation.send.una.val, true, none⟩)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (hit : 4 ≤ (rtoExpiryCount row).val ∧
      row.incarnation.retrans.retry_since.val + 180000 ≤ now.val)
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed 180000)) :
    TimerCloseCond cfg a tr now.val .r2Timeout := by
  let pos := UInt32.ofNat row.incarnation.send.una.val
  have oldest : earliestRtoPosition a tr = some pos := by
    simp [earliestRtoPosition, noFlight, origin, pos]
  obtain ⟨threshold, decision⟩ := deferred_syn_r2_readback row cfg a tr now syn
    unacknowledged origin oldest finite count r1 r2
  have noIss := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := a) (proj tr) noSyn
  have reachedR2 : reached a (tr ++ [.timerExpired now.val]) pos now.val
      (.timeoutsAndElapsed 4 180000) = true :=
    decision.trans (decide_eq_true hit)
  refine ⟨?_, ⟨pos, .timeoutsAndElapsed 4 180000, ?_, oldest, threshold, reachedR2, ?_⟩, ?_⟩
  · simp [userTimeoutExpiredAt, noFlight]
  · simp [probesAnswered, adoptedZero, effectiveWindow, unacknowledged,
      show (sndState a (proj tr)).wnd = none from by
        rcases preSyn_sndState a (proj tr) unacknowledged with own | ⟨other, _⟩
        · exact own.2
        · rw [noIss] at other; cases other]
  · simp [awaitingSynAck, noIss]
  · intro i x m _ _ _ marked
    rw [no_ecn_mark_before_first_syn tr noSyn i] at marked
    cases marked

#print axioms deferred_syn_close_cond

/-- The first SYN may already be on the wire when its native R2 timer closes
the active open. The ordinary retry age still begins at the first handoff. -/
theorem active_syn_handoff_r2_close {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (now : U64)
    (opening : row.incarnation.state = .SynSent)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (nativeLimit : row.incarnation.retrans.r2_syn_ms.val = 180000)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (oldest : earliestOutstanding a (proj tr) =
      some (UInt32.ofNat row.incarnation.send.una.val))
    (origin : deferredRtoOrigin a tr =
      some ⟨row.incarnation.retrans.retry_since.val,
        UInt32.ofNat row.incarnation.send.una.val, true, none⟩)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (hit : 4 ≤ (rtoExpiryCount row).val ∧
      row.incarnation.retrans.retry_since.val + 180000 ≤ now.val)
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed 180000))
    (userTimer : userTimeoutExpiredAt a tr now.val = false)
    (noAnswer : probesAnswered a (proj tr) = false)
    (noEce : ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow a (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        e'.ecnHoldExpiry? = none) →
      (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (now.val : Rat))
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    TimerCloseCond cfg a tr now.val .r2Timeout ∧
      after.incarnation.state = .Closed ∧ after.incarnation.timers = conn.Timers.NONE ∧
      after.incarnation.retrans.retransmissions = rtoExpiryCount row ∧
      after.incarnation.retrans.r1_advised = true ∧
      after.incarnation.retrans.negative_advice_owed = true ∧
      after.reports.close = .Aborted ∧ after.reports.pending = true ∧
      after.reports.r1 = (row.reports.r1 || (!row.incarnation.retrans.r1_advised &&
        (match row.settings.reports with | .On => true | .Off => false))) := by
  let position := UInt32.ofNat row.incarnation.send.una.val
  have selected : earliestRtoPosition a tr = some position := by
    simp [earliestRtoPosition, oldest, position]
  obtain ⟨threshold, expired⟩ := deferred_syn_r2_readback row cfg a tr now syn
    unacknowledged origin selected finite count r1 r2
  have reached := expired.trans (decide_eq_true hit)
  have handoff : ordinaryRtoStallSince a (tr ++ [.timerExpired now.val]) position =
      some row.incarnation.retrans.retry_since.val := by
    simp [ordinaryRtoStallSince, deferredRtoOrigin_snoc_timer, origin, position]
  refine ⟨⟨userTimer, ⟨position, .timeoutsAndElapsed 4 180000, noAnswer, selected, threshold,
    reached, ?_⟩, noEce⟩, ?_⟩
  · intro _ first since
    rw [handoff] at since
    obtain rfl := Option.some.inj since
    exact hit.2
  · exact TcpLayerTopTimersTickRto.retransmit_timeout_active_syn_close bR bM eR eM
      row after now opening syn finite nativeLimit hit run

#print axioms active_syn_handoff_r2_close


/-! ## 4. Branch 4 (non-closing RTO backoff) 1–5 step `AuxRfc` burst -/

/-- Exact entry list appended by a non-closing RTO backoff (`retransmit_timeout` Branch 4):
1. `.timerExpired t` (always)
2. `.congestion t c` (when `emitCong = some c`, i.e. `!zwp ∧ established`)
3. `.wire (.cwndReduced t)` (when `emitCwndRed = true`, i.e. `!zwp ∧ established ∧ ectEver`)
4. `.negativeAdvice t` (when `emitNegAdv = true`, i.e. `r1Hit`)
5. `.report t .excessiveRetransmission` (when `emitR1Rep = true`, i.e. `r1Hit ∧ !r1_advised ∧ reports.enabled = .On`) -/
private def optCongEntry {M : Type} (t : Nat) : Option CongestionVars → List (Entry M)
  | some c => [.congestion t c]
  | none => []

def rtoBackoffEntries {M : Type} (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) : List (Entry M) :=
  [.timerExpired t] ++
  optCongEntry t emitCong ++
  (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
  (if emitNegAdv then [.negativeAdvice t] else []) ++
  (if emitR1Rep then [.report t .excessiveRetransmission] else [])

theorem rtoBackoffEntries_noAckSend (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) :
    ∀ e ∈ (rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep : List (Entry Msg)),
      TcpLayerTopInv.AckSend e = false := by
  cases emitCong <;> cases emitCwndRed <;> cases emitNegAdv <;> cases emitR1Rep <;>
    simp [rtoBackoffEntries, optCongEntry, TcpLayerTopInv.AckSend]

theorem proj_rtoBackoffEntries {M : Type} (tr : List (Entry M)) (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool) :
    proj (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) =
      if emitCwndRed then proj tr ++ [.cwndReduced t] else proj tr := by
  unfold rtoBackoffEntries
  cases emitCong <;> cases emitCwndRed <;> cases emitNegAdv <;> cases emitR1Rep <;>
    simp [optCongEntry, TcpLayerTopDataRfc.proj_append, proj, Entry.event?,
      List.filterMap_cons, List.filterMap_nil]

private theorem prefixes_snoc_local {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, prefixesAux acc (ys ++ [e]) = prefixesAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp [prefixesAux]
    | cons y ys ih =>
      simp only [List.cons_append, prefixesAux, List.cons_eq_cons, true_and]
      simpa [List.append_assoc] using ih (acc ++ [y])
  simpa [prefixes] using aux [] xs

/-- A due retry retains the ordinary clock of the selected send position. -/
theorem ordinary_retry_clock_after_expiry {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat)
    (selected : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y = ordinaryRtoStallSince a tr y := by
  unfold ordinaryRtoStallSince
  rw [deferredRtoOrigin_snoc_timer]
  cases physical : earliestOutstanding a (proj tr) with
  | none =>
    cases origin : deferredRtoOrigin a tr with
    | none => simp [earliestRtoPosition, physical, origin] at selected
    | some deferred =>
      have position : deferred.seq = y := by
        simpa [earliestRtoPosition, physical, origin] using selected
      simp [Option.filter_some, position]
  | some first =>
    have position : first = y := by simpa [earliestRtoPosition, physical] using selected
    subst first
    have outstanding := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding physical
    have projected : proj (tr ++ [.timerExpired t]) = proj tr := by
      rw [TcpLayerTopDataRfc.proj_append]
      exact List.append_nil _
    have clocks : stalledSince a (tr ++ [.timerExpired t]) y = stalledSince a tr y := by
      unfold stalledSince
      rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [projected, outstanding]
      rfl
    rw [clocks]

/-- Native SYN expiry readback agrees with the appended timeout at SND.UNA. -/
theorem syn_retry_readback_after_expiry {B E : Type} (row after : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (unaKept : after.incarnation.send.una = row.incarnation.send.una)
    (clockKept : after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (nativeCount : after.incarnation.retrans.retransmissions = rtoExpiryCount row) :
    ordinaryRtoStallSince a (tr ++ [.timerExpired t]) (UInt32.ofNat after.incarnation.send.una.val) =
      some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a (tr ++ [.timerExpired t]) (UInt32.ofNat after.incarnation.send.una.val)) U8.max := by
  rw [unaKept, clockKept, nativeCount]
  exact ⟨(ordinary_retry_clock_after_expiry a tr _ t position).trans clock,
    deferred_syn_due_trace_count row a tr t syn unacknowledged finite position clock count⟩

private theorem syn_retry_history_after_quiet_entry {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (e : Entry M)
    (aux : (∃ call, e = .user t call) ∨ (∃ call reason, e = .refused t call reason) ∨
      (∃ cong, e = .congestion t cong) ∨
      e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t ∨
      e = .report t .excessiveRetransmission)
    (send : sndState a (proj (tr ++ [e])) = sndState a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [e]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [e]) y = retransmissionTimeouts a tr y := by
  have expiredProjection : proj (tr ++ [.timerExpired t]) = proj tr := by
    rw [TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  have origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
    unfold deferredRtoOrigin
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  have keptPosition : earliestRtoPosition a (tr ++ [e]) = some y := by
    simpa only [earliestRtoPosition, earliestOutstanding, send, origin] using selected
  have physical : stalledSince a (tr ++ [e]) y = stalledSince a (tr ++ [.timerExpired t]) y := by
    unfold stalledSince
    simp only [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rw [send, expiredProjection]
  have clock : ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y := by
    calc
      _ = ordinaryRtoStallSince a (tr ++ [.timerExpired t]) y := by
        unfold ordinaryRtoStallSince
        rw [origin, deferredRtoOrigin_snoc_timer, physical]
      _ = _ := ordinary_retry_clock_after_expiry a tr y t selected
  have noTimer : ∀ t', e ≠ .timerExpired t' := by
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> intro t' impossible <;> cases impossible
  have noReceive : ∀ r m, e ≠ .received r m := by
    rcases aux with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> intro r m impossible <;> cases impossible
  refine ⟨keptPosition, clock, ?_⟩
  rw [retransmissionTimeouts_snoc_other a tr y e noTimer noReceive, keptPosition]
  simp

/-- A user call leaves the selected ordinary retry history at the same position. -/
theorem syn_retry_history_after_user {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (call : UserCall)
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [.user t call]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [.user t call]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [.user t call]) y = retransmissionTimeouts a tr y := by
  apply syn_retry_history_after_quiet_entry a tr y t (.user t call) (Or.inl ⟨call, rfl⟩) _ selected
  rw [TcpLayerTopDataRfc.proj_append]
  cases call <;> try exact congrArg (sndState a) (List.append_nil _)
  exact TcpLayerTopTimersUserTimeout.sndState_snoc_nonTxRx a (proj tr) _
    (by intro _ h; cases h) (by intro _ h; cases h)

/-- Refusing a user call leaves the selected ordinary retry history at the same position. -/
theorem syn_retry_history_after_refused {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (call : UserCall) (reason : CallError)
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [.refused t call reason]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [.refused t call reason]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [.refused t call reason]) y = retransmissionTimeouts a tr y := by
  apply syn_retry_history_after_quiet_entry a tr y t (.refused t call reason)
    (Or.inr (Or.inl ⟨call, reason, rfl⟩)) _ selected
  rw [TcpLayerTopDataRfc.proj_append]
  exact congrArg (sndState a) (List.append_nil _)

/-- A sent reply outside the stream leaves the selected ordinary retry history unchanged. -/
theorem syn_retry_history_after_quiet_send {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (x : Tx) (m : SendMore)
    (send : sndState a (proj (tr ++ [.sent x m])) = sndState a (proj tr))
    (quiet : streamSend a (proj tr) x.seg = false)
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [.sent x m]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [.sent x m]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [.sent x m]) y = retransmissionTimeouts a tr y := by
  have origin : deferredRtoOrigin a (tr ++ [.sent x m]) = deferredRtoOrigin a tr := by
    unfold deferredRtoOrigin
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have position : earliestRtoPosition a (tr ++ [.sent x m]) = some y := by
    simpa only [earliestRtoPosition, earliestOutstanding, send, origin] using selected
  have clock : stalledSince a (tr ++ [.sent x m]) y = stalledSince a tr y := by
    unfold stalledSince
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    simp [quiet]
  refine ⟨position, by simp only [ordinaryRtoStallSince, origin, clock], ?_⟩
  rw [retransmissionTimeouts_snoc_other _ _ _ _ (by intro _ h; cases h)
    (by intro _ _ h; cases h), position]
  simp

/-- An unacknowledged SYN's timer backoff adds one timeout. Its optional
reactions preserve the retry position, count and ordinary clock. -/
theorem syn_retry_history_after_backoff {B E : Type} (row after : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat)
    (congestion : Option CongestionVars) (reduce advise report : Bool)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (unaKept : after.incarnation.send.una = row.incarnation.send.una)
    (clockKept : after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (nativeCount : after.incarnation.retrans.retransmissions = rtoExpiryCount row) :
    let history := tr ++ rtoBackoffEntries t congestion reduce advise report
    let y := UInt32.ofNat after.incarnation.send.una.val
    earliestRtoPosition a history = some y ∧
    ordinaryRtoStallSince a history y = some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val = min (retransmissionTimeouts a history y) U8.max := by
  let y := UInt32.ofNat after.incarnation.send.una.val
  let finish := fun (history : List (Entry Message)) => earliestRtoPosition a history = some y ∧
    ordinaryRtoStallSince a history y = some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val = min (retransmissionTimeouts a history y) U8.max
  have timeout : finish (tr ++ [.timerExpired t]) := by
    refine ⟨?_, syn_retry_readback_after_expiry row after a tr t syn unacknowledged finite
      position clock count unaKept clockKept nativeCount⟩
    rw [earliestRtoPosition_snoc_timer, position]
    simp only [y, unaKept]
  have quiet (history : List (Entry Message)) (e : Entry Message)
      (aux : (∃ cong, e = .congestion t cong) ∨ e = .wire (.cwndReduced t) ∨
        e = .negativeAdvice t ∨ e = .report t .excessiveRetransmission)
      (before : finish history) : finish (history ++ [e]) := by
    have send : sndState a (proj (history ++ [e])) = sndState a (proj history) := by
      rw [TcpLayerTopDataRfc.proj_append]
      rcases aux with ⟨_, rfl⟩ | rfl | rfl | rfl <;>
        try exact congrArg (sndState a) (List.append_nil _)
      exact TcpLayerTopTimersUserTimeout.sndState_snoc_nonTxRx a (proj history) _
        (by intro _ h; cases h) (by intro _ h; cases h)
    obtain ⟨kept, time, count⟩ :=
      syn_retry_history_after_quiet_entry a history y t e (Or.inr (Or.inr aux)) send before.1
    exact ⟨kept, time.trans before.2.1, by rw [count]; exact before.2.2⟩
  have optional (history : List (Entry Message)) (enabled : Bool) (e : Entry Message)
      (aux : (∃ cong, e = .congestion t cong) ∨ e = .wire (.cwndReduced t) ∨
        e = .negativeAdvice t ∨ e = .report t .excessiveRetransmission)
      (before : finish history) : finish (history ++ (if enabled then [e] else [])) := by
    cases enabled
    · simpa using before
    · exact quiet history e aux before
  have congested : finish ((tr ++ [.timerExpired t]) ++ optCongEntry t congestion) := by
    cases congestion with
    | none => simpa [optCongEntry] using timeout
    | some c => exact quiet _ (.congestion t c) (Or.inl ⟨c, rfl⟩) timeout
  have reduced := optional _ reduce (.wire (.cwndReduced t)) (Or.inr (Or.inl rfl)) congested
  have advised := optional _ advise (.negativeAdvice t) (Or.inr (Or.inr (Or.inl rfl))) reduced
  have reported := optional _ report (.report t .excessiveRetransmission) (Or.inr (Or.inr (Or.inr rfl))) advised
  simpa only [finish, rtoBackoffEntries, List.append_assoc] using reported

/-- An unacknowledged SYN's timer backoff can advise IP and report R1 without
changing the retry position, expiry count, or ordinary clock again. -/
theorem syn_retry_readback_after_backoff {B E : Type} (row after : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat) (advise report : Bool)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (unaKept : after.incarnation.send.una = row.incarnation.send.una)
    (clockKept : after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (nativeCount : after.incarnation.retrans.retransmissions = rtoExpiryCount row) :
    let history := tr ++ rtoBackoffEntries t none false advise report
    let y := UInt32.ofNat after.incarnation.send.una.val
    ordinaryRtoStallSince a history y = some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val = min (retransmissionTimeouts a history y) U8.max :=
  (syn_retry_history_after_backoff row after a tr t none false advise report syn unacknowledged finite
    position clock count unaKept clockKept nativeCount).2

private theorem rto_reaction_keeps_r1 {M : Type} (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry M)) (e : Entry M) (y : UInt32) (t n : Nat)
    (reaction : (∃ c, e = .congestion t c) ∨
      e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t)
    (position : earliestRtoPosition a tr = some y)
    (threshold : (thresholds cfg a tr y).1 = .timeouts n)
    (count : n ≤ retransmissionTimeouts a tr y) :
    earliestRtoPosition a (tr ++ [e]) = some y ∧
      (thresholds cfg a (tr ++ [e]) y).1 = .timeouts n ∧
      n ≤ retransmissionTimeouts a (tr ++ [e]) y ∧
      probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
  have noReceive : ∀ r m, e ≠ .received r m := by
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;> intro r m h <;> cases h
  have noTimer : ∀ t', e ≠ .timerExpired t' := by
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;> intro t' h <;> cases h
  have send : sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl
    · exact congrArg (sndState a) (List.append_nil _)
    · exact TcpLayerTopTimersUserTimeout.sndState_snoc_nonTxRx a (proj tr) _
        (by intro _ h; cases h) (by intro _ h; cases h)
    · exact congrArg (sndState a) (List.append_nil _)
  have probes : probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl
    · exact congrArg (probesAnswered a) (List.append_nil _)
    · exact TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx a (proj tr) _
        (by intro _ h; cases h) (by intro _ h; cases h)
    · exact congrArg (probesAnswered a) (List.append_nil _)
  have origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;>
      unfold deferredRtoOrigin <;> rw [prefixes_snoc_local, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
  have setting : r2Now cfg (tr ++ [e]) = r2Now cfg tr := by
    unfold r2Now settingsNow
    rw [Settings.read_append]
    rcases reaction with ⟨c, rfl⟩ | rfl | rfl <;> rfl
  have keptPos : earliestRtoPosition a (tr ++ [e]) = some y := by
    unfold earliestRtoPosition earliestOutstanding at *
    simpa only [send, origin] using position
  have keptThreshold : thresholds cfg a (tr ++ [e]) y = thresholds cfg a tr y := by
    unfold thresholds
    rw [send, origin, setting]
  have keptCount := retransmissionTimeouts_snoc_other a tr y e noTimer noReceive
  rw [keptPos] at keptCount
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at keptCount
  exact ⟨keptPos, by rw [keptThreshold, threshold], by rw [keptCount]; exact count, probes⟩

private theorem rto_reactions_keep_r1 {M : Type} (cfg : EndpointConfig)
    (a : Agreed) (y : UInt32) (t n : Nat) : ∀ (ys : List (Entry M)) (xs : List (Entry M)),
    (∀ e ∈ ys, (∃ c, e = .congestion t c) ∨
      e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t) →
    earliestRtoPosition a xs = some y →
    (thresholds cfg a xs y).1 = .timeouts n →
    n ≤ retransmissionTimeouts a xs y →
    probesAnswered a (proj xs) = false →
    earliestRtoPosition a (xs ++ ys) = some y ∧
    (thresholds cfg a (xs ++ ys) y).1 = .timeouts n ∧
    n ≤ retransmissionTimeouts a (xs ++ ys) y ∧
    probesAnswered a (proj (xs ++ ys)) = false := by
  intro ys
  induction ys with
  | nil => intro xs _ h1 h2 h3 h4; simpa using And.intro h1 ⟨h2, h3, h4⟩
  | cons e rest ih =>
    intro xs hall h1 h2 h3 h4
    obtain ⟨nextPos, nextThreshold, nextCount, nextProbes⟩ :=
      rto_reaction_keeps_r1 cfg a xs e y t n (hall e List.mem_cons_self) h1 h2 h3
    have kept := ih (xs ++ [e]) (fun e' he' => hall e' (List.mem_cons_of_mem e he'))
      nextPos nextThreshold nextCount (nextProbes.trans h4)
    simpa [List.append_assoc] using kept

/-- Master RFC preservation theorem for `retransmit_timeout` Branch 4 (non-closing RTO backoff):
composes up to 5 sequential `TcpLayerTopTimersAuxRfc.endpointTraceUntimed_and_noPending_snoc_aux`
steps, preserving `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and
`NotInRxOrLossReaction`. -/
theorem rto_backoff_burst_rfc {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t : Nat)
    (emitCong : Option CongestionVars) (emitCwndRed emitNegAdv emitR1Rep : Bool)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hvalid_cwnd : emitCwndRed = true →
      ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.cwndReduced t]))
    (hcond_te : TimerAuxCond net cfg a tr t .timerExpired)
    (hcond_cong : ∀ c, emitCong = some c →
      TimerAuxCond net cfg a (tr ++ [.timerExpired t]) t (.congestion c) ∧
      CongestionRecordOk (cfgOf secret) net a (tr ++ [.timerExpired t]) c)
    (hcond_r1 : emitR1Rep = true →
      ∃ y n, earliestRtoPosition a tr = some y ∧
        (thresholds cfg a tr y).1 = .timeouts n ∧
        n ≤ retransmissionTimeouts a (tr ++ [.timerExpired t]) y ∧
        probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) reopened ∧
    NotInRxOrLossReaction
      (tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep) := by
  have hvalid0 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr) := htr.2.2.2.2.1
  -- Step 1: append `.timerExpired t`.
  have hproj1 : proj (tr ++ [.timerExpired t]) = proj tr := proj_snoc_timerExpired tr t
  obtain ⟨htr1, hno1, hbar1⟩ :=
    endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr reopened t
      .timerExpired htr hno ht (fun h => by cases h)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj1]; exact hvalid0) hcond_te trivial
  dsimp only [TimerAuxEntry.toEntry] at htr1 hno1 hbar1
  have ht1 : ∀ y ∈ tr ++ [.timerExpired t], y.time ≤ t := by
    intro y hy; rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with h | rfl; exact ht y h; exact le_refl _
  -- Step 2: optionally append `.congestion t c`.
  set tr1 := tr ++ [.timerExpired t]
  set tr2 := tr1 ++ optCongEntry t emitCong
  have hstep2 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened ∧
      NoPendingEndpointObligations cfg a tr2 reopened ∧
      NotInRxOrLossReaction tr2 ∧
      (∀ y ∈ tr2, y.time ≤ t) ∧
      proj tr2 = proj tr ∧
      tr2[tr.length]? = some (.timerExpired t) ∧
      tr.length < tr2.length ∧
      (∀ k, tr.length < k → k < tr2.length → ∀ t', tr2[k]? ≠ some (.wire (.cwndReduced t'))) := by
    rcases Option.eq_none_or_eq_some emitCong with hc | ⟨c, hc⟩
    · have htr2_eq : tr2 = tr1 := by simp only [tr2, hc, optCongEntry, List.append_nil]
      rw [htr2_eq]
      refine ⟨htr1, hno1, hbar1, ht1, hproj1,
        by simp [tr1], by simp [tr1],
        fun k h1 h2 => by simp [tr1] at h2; omega⟩
    · have htr2_eq : tr2 = tr1 ++ [.congestion t c] := by simp only [tr2, hc, optCongEntry]
      rw [htr2_eq]
      have hproj2 : proj (tr1 ++ [.congestion t c]) = proj tr := by
        rw [TcpLayerTopDataRfc.proj_append, hproj1]; simp [proj, Entry.event?]
      obtain ⟨hcond, hrecord⟩ := hcond_cong c hc
      obtain ⟨htr2, hno2, hbar2⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr1 reopened t
          (.congestion c) htr1 hno1 ht1 (fun _ => hbar1)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj2]; exact hvalid0)
          hcond hrecord
      dsimp only [TimerAuxEntry.toEntry] at htr2 hno2 hbar2
      refine ⟨htr2, hno2, hbar2, ?_, hproj2, ?_, ?_, ?_⟩
      · intro y hy; rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with h | rfl; exact ht1 y h; exact le_refl _
      · rw [List.getElem?_append_left (by simp [tr1])]
        simp [tr1]
      · simp [tr1]
      · intro k h1 h2 t' hk
        have hl1 : tr1.length = tr.length + 1 := by simp [tr1]
        have hkeq : k = tr1.length := by simp only [List.length_append, List.length_singleton] at h2; omega
        subst hkeq
        simp at hk
  obtain ⟨htr2, hno2, hbar2, ht2, hproj2, hte_get2, hte_lt2, hno_cr2⟩ := hstep2
  -- Step 3: optionally append `.wire (.cwndReduced t)`.
  set tr3 := tr2 ++ (if emitCwndRed then [.wire (.cwndReduced t)] else [])
  have hstep3 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr3 reopened ∧
      NoPendingEndpointObligations cfg a tr3 reopened ∧
      NotInRxOrLossReaction tr3 ∧
      (∀ y ∈ tr3, y.time ≤ t) ∧
      proj tr3 = (if emitCwndRed then proj tr ++ [.cwndReduced t] else proj tr) := by
    by_cases hcr : emitCwndRed = true
    · have htr3_eq : tr3 = tr2 ++ [.wire (.cwndReduced t)] := by simp only [tr3, hcr, ↓reduceIte]
      rw [htr3_eq]
      have hproj3 : proj (tr2 ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
        rw [TcpLayerTopDataRfc.proj_append, hproj2]; rfl
      have hcond_cr : TimerAuxCond net cfg a tr2 t .cwndReduced :=
        ⟨tr.length, hte_lt2, hno_cr2, Or.inr (Or.inl ⟨t, hte_get2⟩)⟩
      obtain ⟨htr3, hno3, hbar3⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr2 reopened t
          .cwndReduced htr2 hno2 ht2 (fun _ => hbar2)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj3]; exact hvalid_cwnd hcr) hcond_cr trivial
      dsimp only [TimerAuxEntry.toEntry] at htr3 hno3 hbar3
      refine ⟨htr3, hno3, hbar3, ?_, by simp only [hcr, ↓reduceIte]; exact hproj3⟩
      intro y hy; rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl; exact ht2 y h; exact le_refl _
    · have hcrf : emitCwndRed = false := Bool.eq_false_iff.mpr hcr
      have htr3_eq : tr3 = tr2 := by simp only [tr3, hcrf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [htr3_eq]
      exact ⟨htr2, hno2, hbar2, ht2, by simp only [hcrf, Bool.false_eq_true, ↓reduceIte]; exact hproj2⟩
  obtain ⟨htr3, hno3, hbar3, ht3, hproj3⟩ := hstep3
  have hvalid3 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr3) := htr3.2.2.2.2.1
  -- Step 4: optionally append `.negativeAdvice t`.
  set tr4 := tr3 ++ (if emitNegAdv then [.negativeAdvice t] else [])
  have hstep4 :
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr4 reopened ∧
      NoPendingEndpointObligations cfg a tr4 reopened ∧
      NotInRxOrLossReaction tr4 ∧
      (∀ y ∈ tr4, y.time ≤ t) ∧
      proj tr4 = proj tr3 := by
    by_cases hna : emitNegAdv = true
    · have htr4_eq : tr4 = tr3 ++ [.negativeAdvice t] := by simp only [tr4, hna, ↓reduceIte]
      rw [htr4_eq]
      have hproj4 : proj (tr3 ++ [.negativeAdvice t]) = proj tr3 := by
        rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
      obtain ⟨htr4, hno4, hbar4⟩ :=
        endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr3 reopened t
          .negativeAdvice htr3 hno3 ht3 (fun h => by cases h)
          (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj4]; exact hvalid3) trivial trivial
      dsimp only [TimerAuxEntry.toEntry] at htr4 hno4 hbar4
      refine ⟨htr4, hno4, hbar4, ?_, hproj4⟩
      intro y hy; rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl; exact ht3 y h; exact le_refl _
    · have hnaf : emitNegAdv = false := Bool.eq_false_iff.mpr hna
      have htr4_eq : tr4 = tr3 := by simp only [tr4, hnaf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [htr4_eq]
      exact ⟨htr3, hno3, hbar3, ht3, rfl⟩
  obtain ⟨htr4, hno4, hbar4, ht4, hproj4⟩ := hstep4
  have hvalid4 : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr4) := htr4.2.2.2.2.1
  -- Step 5: optionally append `.report t .excessiveRetransmission`.
  have hfinal_eq : tr ++ rtoBackoffEntries t emitCong emitCwndRed emitNegAdv emitR1Rep =
      tr4 ++ (if emitR1Rep then [.report t .excessiveRetransmission] else []) := by
    dsimp only [rtoBackoffEntries, tr4, tr3, tr2, tr1]
    simp only [List.append_assoc]
  rw [hfinal_eq]
  by_cases hr1 : emitR1Rep = true
  · simp only [hr1, ↓reduceIte]
    have hproj5 : proj (tr4 ++ [.report t .excessiveRetransmission]) = proj tr4 := by
      rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]
    -- The expiry contributes to the count before any report is recorded.
    have htr4_eq : tr4 = tr1 ++ (optCongEntry t emitCong ++
        (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
        (if emitNegAdv then [.negativeAdvice t] else [])) := by
      dsimp only [tr4, tr3, tr2]
      simp only [List.append_assoc]
    have reactions : ∀ e ∈ (optCongEntry t emitCong ++
        (if emitCwndRed then [.wire (.cwndReduced t)] else []) ++
        (if emitNegAdv then [.negativeAdvice t] else []) : List (Entry M)),
        (∃ c, e = .congestion t c) ∨
          e = .wire (.cwndReduced t) ∨ e = .negativeAdvice t := by
      intro e he
      simp only [List.mem_append] at he
      rcases he with ((h2 | h3) | h4)
      · cases emitCong with
        | none => simp [optCongEntry] at h2
        | some c => exact Or.inl ⟨c, by simpa [optCongEntry] using h2⟩
      · cases emitCwndRed with
        | false => simp at h3
        | true => exact Or.inr (Or.inl (by simpa using h3))
      · cases emitNegAdv with
        | false => simp at h4
        | true => exact Or.inr (Or.inr (by simpa using h4))
    obtain ⟨y, n, oldest, threshold, count, answered⟩ := hcond_r1 hr1
    have oldest1 : earliestRtoPosition a tr1 = some y :=
      (earliestRtoPosition_snoc_timer a tr t).trans oldest
    have noAnswer1 : probesAnswered a (proj tr1) = false := by rw [hproj1, answered]
    have origin1 : deferredRtoOrigin a tr1 = deferredRtoOrigin a tr :=
      deferredRtoOrigin_snoc_timer a tr t
    have settings1 : r2Now cfg tr1 = r2Now cfg tr := by
      change r2Now cfg (tr ++ [.timerExpired t]) = r2Now cfg tr
      unfold r2Now settingsNow
      rw [Settings.read_append]
      rfl
    have threshold1 : thresholds cfg a tr1 y = thresholds cfg a tr y := by
      unfold thresholds
      rw [hproj1, origin1, settings1]
    obtain ⟨finalPos, finalThreshold, finalCount, finalProbes⟩ :=
      rto_reactions_keep_r1 cfg a y t n _ tr1 reactions oldest1
        (by rw [threshold1, threshold]) count noAnswer1
    rw [← htr4_eq] at finalPos finalThreshold finalCount finalProbes
    have reachedR1 : reached a tr4 y t (thresholds cfg a tr4 y).1 = true := by
      simp [finalThreshold, reached, finalCount]
    exact endpointTraceUntimed_and_noPending_snoc_aux cfgOf secret net tolPpm cfg a tr4 reopened t
      .reportR1 htr4 hno4 ht4 (fun _ => hbar4)
      (by dsimp only [TimerAuxEntry.toEntry]; rw [hproj5]; exact hvalid4)
      ⟨y, Or.inr finalPos, reachedR1, finalProbes⟩ trivial
  · have hr1f : emitR1Rep = false := Bool.eq_false_iff.mpr hr1
    simp only [hr1f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ⟨htr4, hno4, hbar4⟩

end TcpLayerTopTimersRtoRfc

#print axioms TcpLayerTopTimersRtoRfc.first_transmission_eq_una_since_of_syn
