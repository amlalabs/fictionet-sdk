import RfcFormTcpCalls.LastRules
import RfcFormTcpCalls.Bridge

open Machines

namespace TcpProtoSpec
namespace HostCalls

open HostForm

variable {Message : Type}

/-! ## Positive and negative witnesses: non-vacuity of `HostCalls.form` -/

namespace Witnesses

private def testCfgOf : Unit → NamedConfig := fun _ => .all
  { mmsR := 1460, rcvBuff := 65535, rcvShiftWanted := 0, clock := { ticks := id, offset := 0 },
    isnClock := fun t => t / 4, isnOffset := fun _ _ _ => 0,
    rfc5961Rst := false, rfc5961Syn := false, rfc5961Ack := false, maxSndWndCap := none }

private def ackArr : Arriving where
  source := .v4 0
  destination := .v4 0
  s := ⟨[], { segment := () }, ⟨.v4 0, [], 0⟩⟩
  seg :=
    { header :=
        { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
          flags := Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
      options := [], data := [] }

private def rstReply : Segment where
  header :=
    { srcPort := 2, dstPort := 1, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 4, window := 0, checksum := 0, urgent := 0 }
  options := []
  data := []

private def testPair : Lookup.Pair Address :=
  ⟨⟨.v4 0, 2⟩, ⟨.v4 0, 1⟩⟩

private def testTx : Tx :=
  { t := 5, seg := rstReply, bytes := [], ect := false, dontFragment := true,
    loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

private def testMore : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none,
    localAddress := .v4 0 }

private def testAgreed : Agreed where
  sendMss := 536
  rcvShift := 0
  sndShift := 0
  tsOk := false

private def testDataSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 100, ack := 200, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 16, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := [42]

private def testAckSeg : Segment where
  header :=
    { srcPort := 2, dstPort := 1, seq := 200, ack := 101, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 16, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def testRx (t : Nat) : Rx where
  t := t
  bytes := []
  arrival := { segment := testDataSeg }
  d := { rcvNxt := 100, rcvWnd := 1024, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

private def testAckTx (t : Nat) : Tx where
  t := t
  seg := testAckSeg
  bytes := []
  ect := false
  dontFragment := true
  loc := { rcvWnd := 1024, ipOptionSize := 0, sndUp := none, held := fun _ => false }

private def synSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 99, ack := 0, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 2, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def synRx : Rx where
  t := 0
  bytes := []
  arrival := { segment := synSeg }
  d := { rcvNxt := 0, rcvWnd := 0, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

private def synAckTx : Tx where
  t := 0
  seg :=
    { header :=
        { srcPort := 2, dstPort := 1, seq := 199, ack := 100, dataOffset := 5, reserved := 0,
          flags := Flags.ofNat 18, window := 1024, checksum := 0, urgent := 0 },
      options := [], data := [] }
  bytes := []
  ect := false
  dontFragment := true
  loc := { rcvWnd := 1024, ipOptionSize := 0, sndUp := none, held := fun _ => false }

private def estAckSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 100, ack := 200, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 16, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def estAckRx : Rx where
  t := 0
  bytes := []
  arrival := { segment := estAckSeg }
  d := { rcvNxt := 100, rcvWnd := 1024, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

/-- Negative witness: queueing a CLOSED reset without emitting it leaves
`owedState` non-empty, so the log is NOT `Finished` in `HostCalls.form`. -/
theorem witness_owed_not_finished (cfg : EndpointConfig) (bs : Bytes) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.closedOwe 0 ackArr rstReply bs] := by
  rintro ⟨-, hq, -⟩
  simp [owedState, owedFrom, owedStep, OwedState.empty] at hq

/-- Positive witness: draining the owed reply via `sendReply` empties
`owedState` and satisfies `owedState = some OwedState.empty`. -/
theorem witness_owed_then_sent_queue (bs : Bytes) :
    owedState ([.closedOwe 0 ackArr rstReply bs, .sendReply 0 ackArr 0 rstReply bs] :
      List (CallsEv Unit)) = some OwedState.empty := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty, ackArr]

/-- An arrival like `ackArr`, from another host. -/
private def otherArr : Arriving := { ackArr with source := .v4 9 }

/-- Positive witness: a reply to one host goes before an older one to
another, which stays owed. -/
theorem witness_reply_passes_one_to_another_host (bs : Bytes) :
    owedState ([.closedOwe 0 otherArr rstReply bs, .closedOwe 0 ackArr rstReply bs,
        .sendReply 0 ackArr 0 rstReply bs] : List (CallsEv Unit)) =
      some ⟨[.reply otherArr 0 rstReply bs], []⟩ := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty,
    otherArr, ackArr]

/-- Negative witness: a reply never goes before an older one from the same address
to the same host with the same type of service. -/
theorem witness_reply_before_older_to_same_host_refused {first second : Bytes}
    (differ : first ≠ second) :
    owedState ([.closedOwe 0 ackArr rstReply first, .closedOwe 0 ackArr rstReply second,
        .sendReply 0 ackArr 0 rstReply second] : List (CallsEv Unit)) = none := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty, ackArr, differ]

/-- Negative witness: nor before an older connection `<RST>` of that kind. -/
theorem witness_reply_before_older_reset_to_same_host_refused (x : Rx) (m : RecvMore)
    (bs : Bytes) :
    owedState ([.connRstOwe 0 1 testPair x m testTx testMore, .closedOwe 0 ackArr rstReply bs,
        .sendReply 0 ackArr 0 rstReply bs] : List (CallsEv Unit)) = none := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty,
    testPair, testMore, ackArr]

/-- Positive witness: a reply goes before an older connection `<RST>` to the same
host with another type of service, which stays owed. -/
theorem witness_reply_passes_one_of_another_service (x : Rx) (m : RecvMore) (bs : Bytes) :
    owedState ([.connRstOwe 0 1 testPair x m testTx { testMore with diffserv := 4 }, .closedOwe 0 ackArr rstReply bs,
        .sendReply 0 ackArr 0 rstReply bs] : List (CallsEv Unit)) =
      some ⟨[.conn (.v4 0) (.v4 0) testTx { testMore with diffserv := 4 }], []⟩ := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty,
    testPair, ackArr]

/-- Positive witness: a reply goes before an older connection `<RST>` to the same
host from another address of ours, which stays owed. -/
theorem witness_reply_passes_one_of_another_address (x : Rx) (m : RecvMore) (bs : Bytes) :
    owedState ([.connRstOwe 0 1 { testPair with localSocket := ⟨.v4 7, testPair.localSocket.port⟩ } x m testTx testMore,
        .closedOwe 0 ackArr rstReply bs, .sendReply 0 ackArr 0 rstReply bs] : List (CallsEv Unit)) =
      some ⟨[.conn (.v4 7) (.v4 0) testTx testMore], []⟩ := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty,
    testPair, ackArr]

/-- The arrival `ackArr` with the Diffserv field `service`. -/
private def ackArrWith (service : Nat) : Arriving :=
  { ackArr with s := { ackArr.s with ip := { ackArr.s.ip with diffserv := service } } }

/-- Positive witness: a reset that belongs to no connection leaves with the Diffserv field of the segment it answers. -/
theorem witness_reset_has_the_arrivals_service (service : Nat) (bs : Bytes) :
    owedState ([.closedOwe 0 (ackArrWith service) rstReply bs, .sendReply 0 (ackArrWith service) service rstReply bs] :
      List (CallsEv Unit)) = some OwedState.empty := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty, ackArrWith]

/-- Negative witness: it never leaves with another. -/
theorem witness_reset_with_another_service_refused {service other : Nat} (differ : service ≠ other) (bs : Bytes) :
    owedState ([.closedOwe 0 (ackArrWith service) rstReply bs, .sendReply 0 (ackArrWith service) other rstReply bs] :
      List (CallsEv Unit)) = none := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty, ackArrWith, differ]

/-- Negative witness: emitting a reply when none was owed fails `owedState`
and is rejected by `HostCalls.form.Allowed`. -/
theorem witness_unsolicited_reply_rejected (cfg : EndpointConfig) (bs : Bytes) :
    ¬ (form Unit testCfgOf () 0 cfg).Allowed
        [.sendReply 0 ackArr 0 rstReply bs] := by
  rintro ⟨-, ⟨q, hq⟩, -⟩
  simp [owedState, owedFrom, owedStep, takeOldestTo, OwedState.empty] at hq

/-- Positive witness: `abortOwe` holds the abort `<RST>` in `aborts`,
`flushAbort` moves it onto `replies`, and `sendConnReply` drains it cleanly
(even interleaved with an independent CLOSED-port reply!). -/
theorem witness_abort_flush_interleaved_pos (bs : Bytes) :
    owedState ([.abortOwe 5 1 testPair testTx testMore,
                .closedOwe 6 ackArr rstReply bs,
                .sendReply 7 ackArr 0 rstReply bs,
                .flushAbort 8 1,
                .sendConnReply 8 (.v4 0) (.v4 0) testTx testMore] :
      List (CallsEv Unit)) = some OwedState.empty ∧
    CallsEv.above (Message := Unit) (.abortOwe 5 1 testPair testTx testMore) = [.call 1 .abort] ∧
    CallsEv.up (Message := Unit) (.abortOwe 5 1 testPair testTx testMore) = [.user 1 .taken] ∧
    CallsEv.down (Message := Unit) (.abortOwe 5 1 testPair testTx testMore) = [] := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty, ackArr, eraseFirstAbort,
    testPair, CallsEv.above, CallsEv.up, CallsEv.down]

/-- Negative witness: an `abortOwe` whose `<RST>` has not been flushed and sent
is NOT `Finished` in `HostCalls.form`. -/
theorem witness_abort_owe_not_finished (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.abortOwe 5 1 testPair testTx testMore] := by
  rintro ⟨-, hq, -⟩
  simp [owedState, owedFrom, owedStep, OwedState.empty] at hq

/-- Positive witness: `keepAliveAbortOwe` records the sent/closed pair in
`toHostLog`, holds the `<RST>` in `OwedState.aborts` until `flushAbort` +
`sendConnReply`, and emits empty `above`, `up`, `below`, and `down` lists. -/
theorem witness_keep_alive_abort_owe_pos :
    owedState ([.keepAliveAbortOwe 5 1 testPair testTx testMore,
                .flushAbort 8 1,
                .sendConnReply 8 (.v4 0) (.v4 0) testTx testMore] :
      List (CallsEv Unit)) = some OwedState.empty ∧
    toHostLog ([.keepAliveAbortOwe 5 1 testPair testTx testMore] : List (CallsEv Unit)) =
      [.conn 1 ⟨none, none, .entry (.keepAliveExpired 5)⟩,
       .conn 1 ⟨some testPair, none, .entry (.sent testTx testMore)⟩,
       .conn 1 ⟨some testPair, none, .entry (.wire (.closed 5 .abort))⟩] ∧
    CallsEv.above (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] ∧
    CallsEv.up (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] ∧
    CallsEv.below (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] ∧
    CallsEv.down (Message := Unit) (.keepAliveAbortOwe 5 1 testPair testTx testMore) = [] := by
  simp [owedState, owedFrom, owedStep, takeOldestTo, QueuedReply.way, OwedState.empty, eraseFirstAbort, toHostLog,
    testPair, testTx, CallsEv.above, CallsEv.up, CallsEv.below, CallsEv.down]

/-- Negative witness: a `keepAliveAbortOwe` whose `<RST>` has not been flushed and
sent is NOT `Finished` in `HostCalls.form`. -/
theorem witness_keep_alive_abort_owe_not_finished (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.keepAliveAbortOwe 5 1 testPair testTx testMore] := by
  rintro ⟨-, hq, -⟩
  simp [owedState, owedFrom, owedStep, OwedState.empty] at hq

/-- Positive witness: `queueReport` followed by `pullReport` drains
`pendingReports` to `[]` and emits `.user nm (.report r)` on `up`. -/
theorem witness_queue_then_pull_report_pos :
    pendingReports ([.queueReport 7 10 .closedNormally,
                     .pullReport 12 7 .closedNormally] : List (CallsEv Unit)) = some [] ∧
    CallsEv.up (Message := Unit) (.queueReport 7 10 .closedNormally) = [] ∧
    CallsEv.up (Message := Unit) (.pullReport 12 7 .closedNormally) =
      [.user 7 (.report .closedNormally)] := by
  simp [pendingReports, pendingReportsFrom, reportsStep, upsertReport, upsertReport.go,
    removeReport, CallsEv.up]

/-- Negative witness: an unpulled queued report is NOT `Finished`. -/
theorem witness_pending_report_not_finished (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Finished
        [.queueReport 7 10 .closedNormally] := by
  rintro ⟨-, -, hprs, -⟩
  simp [pendingReports, pendingReportsFrom, reportsStep, upsertReport, upsertReport.go] at hprs

/-- Negative witness: pulling an unqueued report is REFUSED by `Allowed`. -/
theorem witness_unsolicited_pull_report_rejected (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Allowed
        [.pullReport 12 7 .closedNormally] := by
  rintro ⟨-, -, ⟨prs, hprs⟩, -⟩
  simp [pendingReports, pendingReportsFrom, reportsStep, removeReport] at hprs

/-- Negative witness: a log where a `needsAck` segment
arrives at `t = 0` and TCP waits past `t = 500` (`t = 600`) with NO `deferred`
event is STILL REFUSED by `AckDeadlinesOkCalls` (and therefore `Finished`). -/
theorem witness_late_ack_no_deferred_refused :
    let tr : List Event :=
      [.received synRx, .sent synAckTx, .received estAckRx,
       .received (testRx 0), .sent (testAckTx 600)]
    ¬ AckDeadlinesOkCalls (Message := Unit) [] 7 testAgreed tr := by
  intro tr hack
  have hneeds : needsAck testAgreed (tr.take 3) (testRx 0) = true := by decide
  have hge : ∃ e, tr[4]? = some e ∧ (testRx 0).t + ackDelayMs ≤ e.time :=
    ⟨.sent (testAckTx 600), rfl, by decide⟩
  rcases hack 3 4 (testRx 0) (by decide) rfl hneeds hge with
    ⟨k, t, h3k, hk4, -⟩ | ⟨_, hmem, -⟩
  · omega
  · cases hmem

/-- Negative witness: even WITH `CallsEv.deferred 499 7`
inside `[0, 500)`, a log that never sends the ACK (and does not end) is STILL
REFUSED by `FinishedAckOkCalls`. -/
theorem witness_deferred_below_still_needs_ack_neg :
    let tr : List Event :=
      [.received synRx, .sent synAckTx, .received estAckRx, .received (testRx 0)]
    ¬ FinishedAckOkCalls (Message := Unit) [.deferred 499 7] 7 testAgreed tr := by
  intro tr hfin
  have hneeds : needsAck testAgreed (tr.take 3) (testRx 0) = true := by decide
  rcases hfin 3 (testRx 0) rfl hneeds with ⟨k, t, h3k, htk, -⟩ | ⟨k, e, h3k, hek, -⟩
  · have hlen : k < tr.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htk
      cases htk
    simp [tr] at hlen; omega
  · have hlen : k < tr.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hek
      cases hek
    simp [tr] at hlen; omega

/-- Positive witness: WITH `CallsEv.deferred 499 7`
inside `[0, 500)` AND the ACK sent at `t = 600`, `AckDeferredBelow`,
`AckDeadlinesOkCalls`, and `FinishedAckOkCalls` ALL hold. -/
theorem witness_deferred_below_ack_pos :
    let tr : List Event :=
      [.received synRx, .sent synAckTx, .received estAckRx,
       .received (testRx 0), .sent (testAckTx 600)]
    AckDeferredBelow (Message := Unit) [.deferred 499 7] 7 (testRx 0) ∧
    FinishedAckOkCalls (Message := Unit) [.deferred 499 7] 7 testAgreed tr := by
  refine ⟨⟨499, List.mem_cons_self, by decide, by decide⟩, ?_⟩
  intro i r hri hneeds
  match i with
  | 0 =>
    simp at hri; subst hri
    exact Or.inl ⟨1, synAckTx, by decide, rfl, Or.inl (by decide), by decide⟩
  | 1 => simp at hri
  | 2 =>
    simp at hri; subst hri
    change needsAck testAgreed ([.received synRx, .sent synAckTx]) estAckRx = true at hneeds
    have hfalse : needsAck testAgreed ([.received synRx, .sent synAckTx]) estAckRx = false := by decide
    rw [hfalse] at hneeds; cases hneeds
  | 3 =>
    simp at hri; subst hri
    exact Or.inl ⟨4, testAckTx 600, by decide, rfl,
      Or.inr ⟨499, List.mem_cons_self, by decide, by decide⟩, by decide⟩
  | 4 => simp at hri
  | n + 5 => simp at hri

/-- Positive witness: `unsentSeg` projects to `.sent` in `toHostLog`, emits
`[.sendError reason]` on `below`, and emits `[.conn ...]` on `down`. -/
theorem witness_unsent_seg_pos :
    CallsEv.below (Message := Unit) (.unsentSeg 1 testPair testTx testMore (.refused .noRoute) true) =
      [.sendError .noRoute] ∧
    CallsEv.down (Message := Unit) (.unsentSeg 1 testPair testTx testMore (.refused .noRoute) true) =
      [.conn (.v4 0) (.v4 0) (.segment testTx.bytes testTx.ect testTx.dontFragment testMore)] :=
  ⟨rfl, rfl⟩

/-- Positive witness: matched `.host (.conn nm (.entry (.icmp t e)))` and
`.unmatchedIcmp t e` both project to `CallsBelow.icmp e`. -/
theorem witness_icmp_below_unified_pos (e : IcmpError Unit) :
    CallsEv.below (.host (.conn 3 ⟨some testPair, none, .entry (.icmp 10 e)⟩)) = [.icmp e] ∧
    CallsEv.below (.unmatchedIcmp 10 e) = [.icmp e] :=
  ⟨rfl, rfl⟩

/-- Positive witness: an accepted `RECEIVE` in `HostCalls` emits one `Above.call`
request (`UserAsk.receive`) and delivers its octets on `up`. -/
theorem witness_calls_receive_above_pos :
    CallsEv.above (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) =
      [.call 0 .receive] ∧
    CallsEv.up (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) =
      [.user 0 (.data [1, 2])] :=
  ⟨rfl, rfl⟩

/-- Negative witness: an accepted `RECEIVE` in `HostCalls` never has empty
`CallsEv.above`. -/
theorem witness_calls_receive_above_neg :
    CallsEv.above (Message := Unit)
      (.host (.conn 0 ⟨none, none, .entry (.user 5 (.receive [1, 2]))⟩)) ≠ [] := by
  intro h; cases h

/-- Positive witness: `localSetting` and `hostRefused` each emit length-1
`above` and `up` items and leave `toHostLog` unchanged. -/
theorem witness_local_setting_and_host_refused_pos :
    CallsEv.above (Message := Unit) (.localSetting 3 7) = [.call 7 .setLocal] ∧
    CallsEv.up (Message := Unit) (.localSetting 3 7) = [.user 7 .taken] ∧
    CallsEv.above (Message := Unit) (.hostRefused 3 (.call 7 .status) .connectionDoesNotExist) =
      [.call 7 .status] ∧
    CallsEv.up (Message := Unit) (.hostRefused 3 (.call 7 .status) .connectionDoesNotExist) =
      [.user 7 (.refused .connectionDoesNotExist)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative witness: `localSetting` never emits an empty `up` list. -/
theorem witness_local_setting_up_neg :
    CallsEv.up (Message := Unit) (.localSetting 3 7) ≠ [] := by
  intro h; cases h

/-- Positive witness: `clockTick` is a pure `Own` event with `toHostLog = []`,
`owedStep = some st`, `reportsStep = some prs`, `time = some t`, and a
non-decreasing `[.clockTick 5, .clockTick 10]` log is `Allowed`. -/
theorem witness_clock_tick_pos (cfg : EndpointConfig) :
    (form Unit testCfgOf () 0 cfg).Own (.clockTick 5) ∧
    CallsEv.up (Message := Unit) (.clockTick 5) = [] ∧
    CallsEv.down (Message := Unit) (.clockTick 5) = [] ∧
    CallsEv.time (Message := Unit) (.clockTick 5) = some 5 ∧
    (form Unit testCfgOf () 0 cfg).Allowed [.clockTick 5, .clockTick 10] := by
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, allowedReading_append (l := []) (form_allowed_nil (settled := fun _ _ => False)).1 rfl, ⟨OwedState.empty, rfl⟩,
    ⟨[], rfl⟩, ?_, unmatchedIcmpOk_of_none (by simp),
    hostChallengeThrottleOk_of_none (by simp [toHostLog]),
    lastRulesOk_of_quiet (by simp [CallsEv.sizeQuiet])⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => nomatch h) .nil)
  intro b hb ta tb hta htb
  simp only [List.mem_singleton] at hb
  subst hb
  simp [CallsEv.time] at hta htb
  omega

/-- Negative witness: a log whose `clockTick` / clock goes backwards is STILL
refused (`NonDecreasing` rejects `[.clockTick 10, .clockTick 5]`). -/
theorem witness_clock_tick_backwards_rejected (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Allowed [.clockTick 10, .clockTick 5] := by
  rintro ⟨-, -, -, hnd, -⟩
  rw [NonDecreasing, List.pairwise_cons] at hnd
  have hle := hnd.1 (.clockTick 5) List.mem_cons_self 10 5 rfl rfl
  omega

/-- Positive witness: `upperRefusal` carries `above = [.call 0 .abort]`, `up = []`,
`below = []`, `down = []`, `time = some t`, and is `Allowed`. -/
theorem witness_upper_refusal_pos (cfg : EndpointConfig) :
    CallsEv.above (Message := Unit) (.upperRefusal 5) = [.call 0 .abort] ∧
    CallsEv.up (Message := Unit) (.upperRefusal 5) = [] ∧
    CallsEv.below (Message := Unit) (.upperRefusal 5) = [] ∧
    CallsEv.down (Message := Unit) (.upperRefusal 5) = [] ∧
    CallsEv.time (Message := Unit) (.upperRefusal 5) = some 5 ∧
    (form Unit testCfgOf () 0 cfg).Allowed [.upperRefusal 5] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, allowedReading_append (l := []) (form_allowed_nil (settled := fun _ _ => False)).1 rfl, ⟨OwedState.empty, rfl⟩, ⟨[], rfl⟩,
    List.Pairwise.cons (fun _ h => nomatch h) .nil, unmatchedIcmpOk_of_none (by simp),
    hostChallengeThrottleOk_of_none (by simp [toHostLog]),
    lastRulesOk_of_quiet (by simp [CallsEv.sizeQuiet])⟩

/-- Negative witness: `upperRefusal` is NOT an `Own` event (it carries an
`above` refusal), and a backwards-clock `[.upperRefusal 10, .upperRefusal 5]`
log is refused by `NonDecreasing`. -/
theorem witness_upper_refusal_neg (cfg : EndpointConfig) :
    ¬ (form Unit testCfgOf () 0 cfg).Own (.upperRefusal 5) ∧
    ¬ (form Unit testCfgOf () 0 cfg).Allowed [.upperRefusal 10, .upperRefusal 5] := by
  refine ⟨?_, ?_⟩
  · rintro ⟨-, hab⟩
    exact List.cons_ne_nil _ _ hab
  · rintro ⟨-, -, -, hnd, -⟩
    rw [NonDecreasing, List.pairwise_cons] at hnd
    have hle := hnd.1 (.upperRefusal 5) List.mem_cons_self 10 5 rfl rfl
    omega

/-- **Positive & Negative (`controlOnly` active `.start` ACK):**
For an active-OPEN record whose initial SYN is not yet sent (`phase = .start`,
`activeOpen = true`), the `.start ∧ activeOpen` clause holds for an incoming
ACK, whereas for a passive LISTEN record (`phase = .start`, `activeOpen = false`)
it is false. -/
theorem witness_controlOnly_active_start_ack_pos_neg :
    let evAct : List (Ev Unit) := [.entry (.user 1 (.openActive none false none))]
    let evPas : List (Ev Unit) := [.entry (.user 1 (.openPassive none))]
    (phase exWireAgreed (proj (entries evAct)) = .start ∧ activeOpen evAct = true) ∧
    (phase exWireAgreed (proj (entries evPas)) = .start ∧ activeOpen evPas = false) := by
  decide +kernel

private def listenResetSrc : Address := .v4 0x0a000001#32
private def listenResetDst : Address := .v4 0x0a000002#32
private def listenResetNet : Network := .ipv4 0x0a000002#32 0x0a000001#32

private def listenResetSyn : Segment :=
  { synSeg with options := [.mss 12, .timestamps 1 0] }

private def listenResetInput : SegmentIn :=
  { bytes := WireRoundTrip.encode listenResetNet listenResetSyn
    ip := ⟨listenResetDst, [], 0⟩
    facts := { segment := () } }

private def listenResetDecoded : Segment := WireRoundTrip.sent listenResetNet listenResetSyn

private def listenResetAwaits : Lookup.Awaits Address := ⟨some listenResetDst, 2, none⟩

private def listenResetOpen : Tagged Unit :=
  ⟨none, some (.passive listenResetAwaits), .entry (.user 1 (.openPassive (some listenResetDst)))⟩

private def listenResetSetting (offered : Bool) : Tagged Unit :=
  ⟨none, none, .entry (.user 2 (.setTimestampOffer offered))⟩

private def listenResetLog (offered : Bool) : List (HostEv Unit) :=
  [.conn 1 listenResetOpen, .conn 1 (listenResetSetting offered)]

private def listenResetRecords (offered : Bool) (nm : Nat) : List (Inc Unit) :=
  if nm = 1 then
    [{ start := .fresh, agreed := testAgreed, carried := [],
       own := [listenResetOpen.ev, (listenResetSetting offered).ev], pair := testPair }]
  else []

private theorem listenResetDecode :
    decode listenResetNet listenResetInput.bytes = .ok listenResetDecoded := by
  decide +kernel

/-- MMS_S at OPEN of 32 octets (a device whose IP MTU leaves the TCP header
and twelve octets) on every IP version. -/
private def listenResetMmsS : IpVersion → Nat := fun _ => 32

/-- With MMS_S 32, this initial SYN carrying Timestamps leaves no send room
when Timestamps are used: the listener that offers them can defer it for its
reset. -/
theorem listener_offer_allows_deferring_syn_without_send_room :
    listenSynNeedsReset listenResetMmsS (listenResetRecords true) (listenResetLog true)
      listenResetSrc listenResetDst listenResetInput := by
  refine ⟨listenResetDecoded, 1, listenResetAwaits, rfl, ⟨listenResetNet, rfl, ?_⟩,
    rfl, rfl, ?_, rfl, by decide +kernel⟩
  · exact (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).2 rfl
  · refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, ?_, ?_⟩
    · intro address same
      exact (Option.some.inj same).symm
    · intro _ remote
      cases remote

/-- The same decoded SYN at the same MMS_S still has send room when the
listener has disabled its Timestamps offer, so it cannot be deferred for a
reset. -/
theorem listener_without_offer_keeps_syn_with_send_room :
    ¬ listenSynNeedsReset listenResetMmsS (listenResetRecords false) (listenResetLog false)
      listenResetSrc listenResetDst listenResetInput := by
  rintro ⟨s, nm, w, _, ⟨net, hn, hr⟩, _, _, _, hholds, hlimit⟩
  have hnet : net = listenResetNet := by exact (Option.some.inj hn).symm
  subst net
  have hs := (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).mp hr
  change s = listenResetDecoded at hs
  subst s
  have named : nm = 1 := by
    by_contra hne
    simp [Holds, recordAt, listenResetRecords, hne, stateOf, current] at hholds
  subst nm
  exact absurd hlimit (by decide +kernel)

private def activeResetPair : Lookup.Pair Address :=
  ⟨⟨listenResetDst, listenResetDecoded.header.dstPort⟩,
   ⟨listenResetSrc, listenResetDecoded.header.srcPort⟩⟩

private def activeResetOpen : Tagged Unit :=
  ⟨some activeResetPair, some (.active activeResetPair.localSocket.port activeResetPair.remoteSocket),
   .entry (.user 1 (.openActive (some listenResetDst) false none))⟩

private def activeResetLog (offered : Bool) : List (HostEv Unit) :=
  [.conn 1 activeResetOpen, .conn 1 (listenResetSetting offered)]

private def activeResetRecords (offered : Bool) (nm : Nat) : List (Inc Unit) :=
  if nm = 1 then
    [{ start := .fresh, agreed := testAgreed, carried := [],
       own := [activeResetOpen.ev, (listenResetSetting offered).ev], pair := activeResetPair }]
  else []

/-- At MMS_S 32, an unsent active-OPEN SYN-SENT TCB whose Timestamps offer is
enabled can defer a peer `<SYN>` carrying Timestamps, which leaves no send
room once they are counted (`synSentSynNeedsReset`). -/
theorem active_start_offer_allows_deferring_syn_without_send_room :
    synSentSynNeedsReset listenResetMmsS (activeResetRecords true) (activeResetLog true)
      listenResetSrc listenResetDst listenResetInput := by
  refine ⟨listenResetDecoded, 1,
    { start := .fresh, agreed := testAgreed, carried := [],
      own := [activeResetOpen.ev, (listenResetSetting true).ev], pair := activeResetPair },
    [activeResetOpen.ev, (listenResetSetting true).ev],
    rfl, ⟨listenResetNet, rfl, (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).2 rfl⟩,
    rfl, rfl, by decide +kernel, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩

/-- When the unsent active-OPEN SYN-SENT TCB has disabled its Timestamps offer,
the same `<SYN>` at the same MMS_S still has send room and is rejected by
`synSentSynNeedsReset`. -/
theorem active_start_without_offer_keeps_syn_with_send_room :
    ¬ synSentSynNeedsReset listenResetMmsS (activeResetRecords false) (activeResetLog false)
      listenResetSrc listenResetDst listenResetInput := by
  rintro ⟨s, nm, c, evs, _, ⟨net, hn, hr⟩, _, _, hnm, _, _, _, _, _, hlimit⟩
  have hnet : net = listenResetNet := (Option.some.inj hn).symm
  subst net
  have hs := (Wire.received_accept_iff_decode _ _ _ _ listenResetDecode).mp hr
  change s = listenResetDecoded at hs
  subst s
  have named : nm = 1 := by
    simp [activeResetLog, names] at hnm
    exact hnm
  subst nm
  exact absurd hlimit (by decide +kernel)

/-- Positive & negative witness (`controlOnly` deferred RTO origin in `CLOSING`):
For a `CLOSING` connection whose queued FIN was deferred by the lower layer
(`.lowerDeferred`) so `earliestOutstanding = none`, `earliestRtoPosition`
witnesses the deferred RTO origin (`isSome = true`), whereas without
`.lowerDeferred` (and without outstanding wire octets or UT+KA) it remains
`isSome = false`. -/
private def peerFinSeg : Segment where
  header :=
    { srcPort := 1, dstPort := 2, seq := 100, ack := 200, dataOffset := 5, reserved := 0,
      flags := Flags.ofNat 17, window := 1024, checksum := 0, urgent := 0 }
  options := []
  data := []

private def peerFinRx : Rx where
  t := 1
  bytes := []
  arrival := { segment := peerFinSeg }
  d := { rcvNxt := 100, rcvWnd := 1024, inWindow := true, tsVal := none,
         invalidate := false, verdict := .accept, action := .process,
         ceHonored := false, queued := [], rttSampleTicks := none }

theorem witness_controlOnly_deferred_rto_pos_neg :
    let evPlain : List (Ev Unit) :=
      [.entry (.wire (.received synRx)), .entry (.wire (.sent synAckTx)),
       .entry (.wire (.received estAckRx)), .entry (.user 1 .close),
       .entry (.wire (.received peerFinRx))]
    let evDef : List (Ev Unit) := evPlain ++ [.entry (.lowerDeferred 2 200 false)]
    closing testAgreed (proj (entries evDef)) = true ∧
    phase testAgreed (proj (entries evDef)) = .synchronized ∧
    timeWait testAgreed (proj (entries evDef)) = false ∧
    (earliestOutstanding testAgreed (proj (entries evDef))).isSome = false ∧
    (userTimeoutNow (entries evDef)).isSome = false ∧
    (earliestRtoPosition testAgreed (entries evDef)).isSome = true ∧
    closing testAgreed (proj (entries evPlain)) = true ∧
    (earliestRtoPosition testAgreed (entries evPlain)).isSome = false := by
  decide +kernel

private def closedWindowRx : Rx :=
  { estAckRx with
    arrival := { segment := { estAckSeg with header := { estAckSeg.header with window := 0 } } } }

private def windowProbeTx : Tx :=
  { testAckTx 1000 with
    seg := { testAckSeg with header := { testAckSeg.header with seq := 199, ack := 100 } } }

/-- Positive & negative witness (`controlOnly` probes of a closed window): text waits for the
peer's closed window with nothing outstanding, no deferred segment, no user timeout and no
release. Once a probe went (`evProbed`) its silence can close the connection at R2, so the
arm holds; before the first probe (`evWaits`) it does not. -/
theorem witness_controlOnly_window_probes_pos_neg :
    let evWaits : List (Ev Unit) :=
      [.entry (.wire (.received synRx)), .entry (.wire (.sent synAckTx)),
       .entry (.wire (.received closedWindowRx)), .entry (.user 1 (.send [104] false false))]
    let evProbed : List (Ev Unit) := evWaits ++ [.entry (.sent windowProbeTx testMore)]
    phase testAgreed (proj (entries evProbed)) = .synchronized ∧
    timeWait testAgreed (proj (entries evProbed)) = false ∧
    (earliestRtoPosition testAgreed (entries evProbed)).isSome = false ∧
    (userTimeoutNow (entries evProbed)).isSome = false ∧
    keepAlivesUnanswered testAgreed (entries evProbed) = 0 ∧
    finWait2 testAgreed (proj (entries evProbed)) = false ∧
    windowWaits testAgreed (entries evProbed) = true ∧
    (windowProbes testAgreed (entries evProbed)).2.2.isSome = true ∧
    windowWaits testAgreed (entries evWaits) = true ∧
    (windowProbes testAgreed (entries evWaits)).2.2.isSome = false := by
  decide +kernel

end Witnesses

#print axioms Witnesses.witness_controlOnly_active_start_ack_pos_neg
#print axioms Witnesses.witness_controlOnly_deferred_rto_pos_neg
#print axioms Witnesses.witness_controlOnly_window_probes_pos_neg
#print axioms Witnesses.listener_offer_allows_deferring_syn_without_send_room
#print axioms Witnesses.listener_without_offer_keeps_syn_with_send_room
#print axioms Witnesses.active_start_offer_allows_deferring_syn_without_send_room
#print axioms Witnesses.active_start_without_offer_keeps_syn_with_send_room

#print axioms calls_allowed_projects_to_hostForm
#print axioms calls_finished_no_defer_projects_to_hostForm
#print axioms tcp_recoverable_empty
#print axioms recoverable_of_hostFinished
#print axioms Witnesses.witness_owed_not_finished
#print axioms Witnesses.witness_owed_then_sent_queue
#print axioms Witnesses.witness_unsolicited_reply_rejected
#print axioms Witnesses.witness_abort_flush_interleaved_pos
#print axioms Witnesses.witness_abort_owe_not_finished
#print axioms Witnesses.witness_keep_alive_abort_owe_pos
#print axioms Witnesses.witness_keep_alive_abort_owe_not_finished
#print axioms Witnesses.witness_queue_then_pull_report_pos
#print axioms Witnesses.witness_pending_report_not_finished
#print axioms Witnesses.witness_unsolicited_pull_report_rejected
#print axioms Witnesses.witness_late_ack_no_deferred_refused
#print axioms Witnesses.witness_deferred_below_still_needs_ack_neg
#print axioms Witnesses.witness_deferred_below_ack_pos
#print axioms Witnesses.witness_unsent_seg_pos
#print axioms Witnesses.witness_icmp_below_unified_pos
#print axioms Witnesses.witness_calls_receive_above_pos
#print axioms Witnesses.witness_calls_receive_above_neg
#print axioms Witnesses.witness_local_setting_and_host_refused_pos
#print axioms Witnesses.witness_local_setting_up_neg
#print axioms Witnesses.witness_clock_tick_pos
#print axioms Witnesses.witness_clock_tick_backwards_rejected
#print axioms Witnesses.witness_upper_refusal_pos
#print axioms Witnesses.witness_upper_refusal_neg

end HostCalls
end TcpProtoSpec
