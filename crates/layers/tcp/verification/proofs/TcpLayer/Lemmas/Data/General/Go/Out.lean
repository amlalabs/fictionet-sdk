import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Host.ArriveProcessStepRel
import TcpLayer.Lemmas.Data.General.Proc.Host.HandoffIssued
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The processed row of an open-row arrival: statement (`TcpLayerTopDataGeneralGo`)

`ProcOut`: what the row-level half of a `.process` arrival hands the host
step (`TcpLayerTopDataGeneralProcHost.arrive_process_step_rel`): the burst
`rest` after `procEv nm inc.pair x m`, the record's new last log `inc'` with
the host's reading of the new log, the record's ACK deadlines after the
events, and the row `row'` with every per-slot clause (`ProcRowOk`). The
report part says whether the burst queued an urgent report (`urg`).

`GoStep`: the statement of the row-level half on an ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK row whose segment passed the
ACK check (`arrive_ack_with` answered `Go`) and ran the rest of
`arrive_open_general_with`: the receiver's decision is `.process`, it meets
`RecvOk`, and the processed row meets `ProcOut`.

`arrive_process_step_rel_of_out`: `ProcOut` and the host's actual row
writeback give the host step, including a queued urgent report when present.

`aogw_go_tail`: what `arrive_open_general_with` does after `arrive_ack_with`
answered `Go`, read from the translated body: `heard`, `note_timestamp` on an
acceptable segment with Timestamps on, the ECN steps (`tailEcn`), `arrive_text`,
and on an acceptable segment the final `owes` (`tailOwes`).

The ESTABLISHED, accepted, pre-FIN slice (a segment without RST, SYN or FIN,
with ACK, verdict `.accept`, on a row with `recv.fin = false`):

* `go_slice_recv`, `goStep_slice_recv`: the processed decision, with the CE
  mark taken when ECN is on and the out-of-order positions `arrive_text`
  leaves, meets `RecvOk`; the row `arrive_text` leaves meets the receive-side
  clauses against the log with the arrival appended.
* `go_slice_row`: with no URG, the row clauses of `ProcOut` (generation,
  ends, state, clock, deferred bit, reports, negative advice).
* `go_slice_trace`, `go_slice_reads`: with no URG and SEG.ACK = SND.UNA, the
  record's log with the arrival and no reaction meets the endpoint rules, and
  the host reads it (`ProcOut.reads`).
* `go_slice_acks`: `ProcOut.acks` from `Recoverable` and the strict historic
  timing premise of the record's log.
* `goStep_slice`, `goStep_slice_fresh`: `GoStep`'s conclusion on that
  same-ACK slice, every clause of `ProcOut` proved except `ProcRowOk` of the
  processed row, which they take. `goStep_slice_take` proves the ports of the
  extended log and the dispatch to the row's TCB from the invariant. The inputs `GoStep` does not carry (the CE
  mark read back, the pair's network, ports and dispatch, the IP layer's
  `RecvMore`) are named hypotheses. `GoStep` and `goStep_slice_take` take
  the decode `TcpEffect.takeGeneral` runs on `bytes`; `segRel_of_take` gives `SegRel` and the payload bounds from it.

`ProcRowOk` of the processed row on the same-ACK slice, as far as this module
goes:

* timestamps: `arrive_text_ts_at` (the text stage keeps when TS.Recent was
  recorded), `tsSync_snoc_open_take` (RFC 7323 section 4.3: the log's
  timestamp state after the arrival matches the row `note_timestamp`
  leaves), `go_slice_ts_sync` (`RowMatchesInc.ts_sync` of the processed row);
* timers: `go_slice_keep`, `goStep_slice_timers` (`persist_floor`,
  `time_wait_exact`, `rtt_min_floor`); `time_wait_only` and
  `timers_wake_eq` from `go_slice_keep` (the TIME-WAIT timer and far flag
  kept, the wake time exact or the timers as they were, through
  `arrive_ack_with_sync_total_persist_spec`, `heard`, `note_timestamp`, the
  ECN steps and `arrive_text`) and the old row's `NotBeforeInv`;
  `rto_floor`, `user_timeout_valid`, `idle_positive_and_eligible`,
  `idle_deadlines_exact`, `from_tw_clear` and the RTO, clock and idle-setting
  parts of `slot_wf` from `go_slice_keep` (`IdleView`, `IdleClauses`,
  `heard_on_clauses`) and the old row's invariants;
* ACK arming: `text_taken_arm`, `take_text_arm`, `arrive_text_arm`,
  `go_slice_arm`, `goStep_slice_ack_armed` (`ack_deadline_armed` and
  `ack_timer_unacked`; `arrive_ack_with` leaves the delayed-ACK timer by
  `arrive_ack_with_sync_total_persist_spec`);
`TcpLayerTopDataGeneralGoSameAckReact.same_ack_procRowOk_react` assembles
`ProcRowOk` from those.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoOut`: the statement: ProcOut, the arrival step from it, SegRel from the decode, (GoStep cookieKey)
- `TcpLayerTopDataGeneralGoStage`: the ESTABLISHED accepted pre-FIN slice: the decision, the receive stage and the mask
- `TcpLayerTopDataGeneralGoText`: the text stage of the slice
- `TcpLayerTopDataGeneralGoRecv`: the receive tail of the slice (open and zero window)
- `TcpLayerTopDataGeneralGoUrgent`: the urgent report and the slice's row
- `TcpLayerTopDataGeneralGoRecvHost`: GoStep's receive tail on the slice
- `TcpLayerTopDataGeneralGoDuplicate`: the third duplicate ACK: history, recovery, loss trigger and fast retransmit
- `TcpLayerTopDataGeneralGoKarn`: Karn's state on the slice: third duplicate, write-back and RTT reactions
- `TcpLayerTopDataGeneralGoAcks`: the ACK deadlines of the slice's record
- `TcpLayerTopDataGeneralGoSliceOut`: the slice's endpoint log and host reading with SEG.ACK = SND.UNA, and (GoStep cookieKey) on the slice for ProcRowOk (one module: the urgent steps restate the reads' match)
- `TcpLayerTopDataGeneralGoTake`: the slice with the ports and the dispatch proved
- `TcpLayerTopDataGeneralGoTsFrame`: the Timestamps frame through the text stage (tsKeep)
- `TcpLayerTopDataGeneralGoTsSync`: ts_sync on the slice
- `TcpLayerTopDataGeneralGoIdle`: IdleView and IdleClauses
- `TcpLayerTopDataGeneralGoKeep`: the slice keeps the idle clauses: go_slice_keep and the timers
- `TcpLayerTopDataGeneralGoAckArm`: AckKeep through the text stage and the reset paths
- `TcpLayerTopDataGeneralGoSliceArm`: the ACK deadline armed on the slice and at the host
- `TcpLayerTopDataGeneralGoRtoArmed`: the retransmission deadline and hold source armed at the host
-/

/-! # TcpLayerTopDataGeneralGo: the statement: ProcOut, the arrival step from it, SegRel from the decode, GoStep -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv TcpLayerTopDataHostBurst

open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The row-level half of a `.process` arrival on slot `at_` (row `row` before,
`row'` after; record `nm := slotRecordId at_ row` with logs `init ++ [inc]`
under `cs`), as the host step takes it. `t` is the call's clock. -/
structure ProcOut (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (t : Nat)
    (at_ : Usize) (row row' : conn.Conn Bf Rn) (init : List (Inc Msg)) (inc : Inc Msg)
    (x : Rx) (m : RecvMore) (rest : List (CallsEv Msg)) (inc' : Inc Msg) (urg : Option Nat) :
    Prop where
  time : x.t = t
  taken : x.d.action = .process
  rest_internal : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) x.t e
  rest_reports : ∀ e ∈ rest, ∀ r, e = .queueReport (slotRecordId at_ row) x.t r →
    ∃ n, urg = some n ∧ r = .urgent n
  rest_urgent : ∀ n, urg = some n →
    (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
      [.queueReport (slotRecordId at_ row) x.t (.urgent n)]
  reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest))
    (Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (tcpCookieTags cookieKey)
  carried : inc'.carried = inc.carried
  start : inc'.start = inc.start := by rfl
  /-- Once the peer's SYN is processed (SYN-RECEIVED or synchronized) the arrival
  negotiates nothing: the record keeps its `Agreed` (a SYN-SENT row's `<SYN,ACK>`
  fixes it). -/
  agreed : (TcpProtoSpec.peerSyn inc.proto).isSome = true → inc'.agreed = inc.agreed
  /-- The arrival that brings the peer's SYN fixes the first value of each of its options. -/
  takesFirst : TcpProtoSpec.peerSyn inc.proto = none → TakesFirst inc'.agreed inc'.proto
  syns : TcpProtoSpec.crossingSyns inc'.proto = false →
    ∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty
  acks : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t →
    AckDeadlinesOkCalls (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
        (slotRecordId at_ row) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true →
        r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
          (slotRecordId at_ row) r
  gen : row'.generation = row.generation
  ends : row'.ends = row.ends
  not_closed : row'.state ≠ .Closed
  not_listen : row'.state ≠ .Listen
  now_eq : row'.now.val = t
  timer : TcpEffect.TimerStep row' { row with now := row'.now }
  deferred : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  reports_none : urg = none →
    row'.reports.pending = row.reports.pending ∧ rowPendingReports row' = rowPendingReports row
  reports_some : ∀ n, urg = some n → UrgentSet row.reports row'.reports n
  advice : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed
  ok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s'
    (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc'
  /-- The log the step leaves: the arrival, then only its reaction and report
  entries (no other arrival, no timer or close entry). -/
  burst : ∃ es, entries inc'.log = entries inc.log ++ .received x m :: es ∧
    ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e
  /-- The native RTT estimator contains the spec's estimate after the log (RFC 6298
  section 2): the arrival's own sample, if any, is the run's (`advancing_ack_rto_sync`). -/
  rto_est : TcpLayerTopRowRecovery.RtoEst row' inc'
  /-- Karn's algorithm (RFC 6298 section 3): an active marker the step clears with Timestamps
  off, on an ACK that advances SND.UNA past the timed segment's end, leaves an RTT sample or a
  loss detection among the step's reaction entries (`arrive.rs` `sample_karn`). -/
  karn_settle : row'.agreed.stamps = .Off → row'.karn.active = false → row.karn.active = true →
    row.send.una.val < row'.send.una.val → row.karn.seq.val ≤ row'.send.una.val →
    ∀ es, entries inc'.log = entries inc.log ++ .received x m :: es →
      ∃ e ∈ es, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y)
  /-- A loss detection among the step's reaction entries names the row's SND.UNA after the
  step (`arrive.rs`: the fast retransmit and the SACK loss entry both report `send.una`). -/
  loss_una : ∀ es, entries inc'.log = entries inc.log ++ .received x m :: es →
    ∀ t y, Entry.lossDetected t y ∈ es → y = UInt32.ofNat row'.send.una.val
  /-- The step appends no rebuilt event: the record's cookie flag stays. -/
  own_rebuilt : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag

/-- `ProcOut.loss_una` for a log built as `procInc`. -/
theorem loss_una_of_procInc {inc : Inc Msg} {x : Rx} {m : RecvMore} {es0 : List (Entry Msg)}
    {u : UInt32} (h : ∀ t y, Entry.lossDetected t y ∈ es0 → y = u) :
    ∀ es, entries (TcpLayerTopDataGeneralGoLog.procInc inc (.received x m :: es0)).log =
        entries inc.log ++ .received x m :: es →
      ∀ t y, Entry.lossDetected t y ∈ es → y = u := by
  intro es hes
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hes
  have h2 := List.append_cancel_left hes
  injection h2 with _ h3
  rw [← h3]
  exact h

/-- `ProcOut.karn_settle` for a log built as `procInc`: a settling entry among the step's
entries. -/
theorem karn_settle_of_procInc {inc : Inc Msg} {x : Rx} {m : RecvMore} {es0 : List (Entry Msg)}
    (h : ∃ e ∈ es0, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y)) :
    ∀ es, entries (TcpLayerTopDataGeneralGoLog.procInc inc (.received x m :: es0)).log =
        entries inc.log ++ .received x m :: es →
      ∃ e ∈ es, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y) := by
  intro es hes
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hes
  have h2 := List.append_cancel_left hes
  injection h2 with _ h3
  rw [← h3]
  exact h

/-- `ProcOut.karn_settle` of a step that keeps an active marker. -/
theorem karn_settle_of_keep {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (h : row'.agreed.stamps = .Off → row.karn.active = true → row'.karn.active = true) :
    row'.agreed.stamps = .Off → row'.karn.active = false → row.karn.active = true →
      row.send.una.val < row'.send.una.val → row.karn.seq.val ≤ row'.send.una.val →
      ∀ es, entries inc'.log = entries inc.log ++ .received x m :: es →
        ∃ e ∈ es, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y) := by
  intro off cleared act _ _
  have := h off act
  rw [cleared] at this
  cases this

/-- `ProcOut.burst` for a log built as `procInc`. -/
theorem burst_of_procInc (inc : Inc Msg) (x : Rx) (m : RecvMore) {es : List (Entry Msg)}
    (h : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e) :
    ∃ es', entries (TcpLayerTopDataGeneralGoLog.procInc inc (.received x m :: es)).log =
        entries inc.log ++ .received x m :: es' ∧
      ∀ e ∈ es', TcpLayerTopDataGeneralGoAckObs.ReactEntry e :=
  ⟨es, TcpLayerTopDataGeneralGoLog.procInc_entries _ _, h⟩

/-- An urgent report entry is a reaction entry. -/
theorem reactEntry_optUrgent (optUrg : Option Nat) (t : Nat) :
    ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report t (.urgent n)),
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  cases optUrg with
  | none => simp [TcpLayerTopDataProcBurst.optEntry] at he
  | some n => exact Or.inr (Or.inl ⟨t, n, List.mem_singleton.mp he⟩)

/-- The TIME-WAIT anchor after an arrival `x` and its reaction (`cwndReduced` events only), in
TIME-WAIT: the arrival's time (the arrival entered TIME-WAIT or restarted its timer) or, for a
log already in TIME-WAIT, the old anchor. -/
theorem twAnchor_arrival_react (a : Agreed) (p : List Event) (x : Rx) (ws : List Event)
    (hws : TcpLayerTopDataGeneralGoAckObs.CwndOnly ws)
    (htw : timeWait a (p ++ [.received x] ++ ws) = true) :
    twAnchor a (p ++ [.received x] ++ ws) = x.t ∨
      (timeWait a p = true ∧ twAnchor a (p ++ [.received x] ++ ws) = twAnchor a p) := by
  have hT : ∀ q t, timeWait a (q ++ [.cwndReduced t]) = timeWait a q := fun q t =>
    (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs a q t).time_wait
  have key : ∀ ws : List Event, TcpLayerTopDataGeneralGoAckObs.CwndOnly ws →
      timeWait a (p ++ [.received x] ++ ws) = timeWait a (p ++ [.received x]) ∧
      twAnchor a (p ++ [.received x] ++ ws) = twAnchor a (p ++ [.received x]) := by
    intro ws hws
    induction ws using List.reverseRecOn with
    | nil => simp
    | append_singleton w e ih =>
      obtain ⟨t, rfl⟩ := hws e (by simp)
      have ih' := ih (fun e' he' => hws e' (List.mem_append_left _ he'))
      rw [← List.append_assoc]
      refine ⟨(hT _ t).trans ih'.1, ?_⟩
      rw [← ih'.2]
      generalize p ++ [.received x] ++ w = q
      have wait := hT q t
      unfold twAnchor
      rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases seen : timeWait a q <;> simp [wait, seen]
  obtain ⟨hW, hA⟩ := key ws hws
  rw [hA]
  rw [hW] at htw
  unfold twAnchor
  rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases h2 : timeWait a p <;> by_cases h3 : restartsTimeWait a p x <;>
    simp [htw, h2, h3, Event.time]

variable {M Bf Rn Rw Ow : Type}

/-- The log of a row past SYN-SENT holds the peer's SYN. -/
theorem peerSyn_of_row {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hft : HasFourTuple row.state) (hnss : row.state ≠ .SynSent)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) :
    (peerSyn inc.proto).isSome = true := by
  have hph : phase inc.agreed inc.proto = .synchronized ∨
      phase inc.agreed inc.proto = .synReceived := by
    rw [hmatch0.phase_eq]; unfold rowPhase
    cases hst : row.state with
    | SynSent => exact absurd hst hnss
    | Closed => rw [hst] at hft; exact hft.elim
    | Listen => rw [hst] at hft; exact hft.elim
    | SynReceived => exact Or.inr rfl
    | _ => exact Or.inl rfl
  cases hps : (peerSyn inc.proto).isSome
  · have he : established inc.agreed inc.proto = false := by
      unfold established; rw [hps]; rfl
    unfold phase at hph
    rw [he, hps] at hph
    simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hph
    rcases hph with hph | hph <;> (split at hph <;> cases hph)
  · rfl

/-- A `.process` arrival keeps `TwLive` of its row: a row in TIME-WAIT after it has its
2 MSL anchor at the arrival (whose time is at least the clock, so at least `deferred_at`) or
was in TIME-WAIT before with the same anchor (the old row's `deferred_timers`). The SYN-SENT
row, whose log may change `Agreed`, is excluded by `hss`. -/
theorem procOut_twLive
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ row row' init inc x m rest inc' urg)
    (hclk : s.clock.val ≤ t)
    (hss : row.state ≠ .SynSent ∨ (row'.state ≠ .TimeWait ∧ row'.state ≠ .SynSent)) :
    (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.TwLive s.deferred_at row' := by
  intro hbit htw'
  have hnss : row.state ≠ .SynSent := by
    rcases hss with h0 | h0
    · exact h0
    · exact absurd htw' h0.1
  have hbit0 : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
    rw [← hout.deferred]; exact hbit
  have hne_cl : row.state ≠ .Closed := by
    intro hc; rw [hc] at hft; exact hft
  have hda : s.deferred_at.val ≤ x.t := by
    rw [hout.time]
    exact (hrel.host_queue.put_off_le hrel.clock_inv hslot hne_cl hbit0).trans hclk
  have hft' : HasFourTuple row'.state := by rw [htw']; trivial
  have hm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) (slotRecordId at_ row') row' inc' :=
    (hout.ok.slot_wf.connected hft').matched.1
  have htwSpec : timeWait inc'.agreed inc'.proto = true := by
    rw [(hm'.state_sync hft').1, htw']
  obtain ⟨es, hes, hreact⟩ := hout.burst
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x] ++ proj es
    rw [hes, TcpLayerTopDataRfc.proj_append, List.append_assoc]
    rfl
  rw [hproto] at htwSpec
  have hex := hout.ok.time_wait_exact htw'
  refine TcpLayerTopInv.TwLive.of_exact hex ?_ htw'
  have hmsl : 0 < 2 * TcpProtoSpec.mslMs := by decide
  rw [hproto]
  rcases twAnchor_arrival_react inc'.agreed inc.proto x (proj es)
      (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact) htwSpec with hA | ⟨hold, hA⟩
  · rw [hA]; omega
  · rw [hA]
    -- The row was synchronized or SYN-RECEIVED: the peer's SYN is in the log, so the
    -- arrival kept `Agreed`.
    have hpeer : (peerSyn inc.proto).isSome = true := peerSyn_of_row hft hnss hmatch0
    have hag : inc'.agreed = inc.agreed := hout.agreed hpeer
    rw [hag] at hold ⊢
    have hrowTw : row.state = .TimeWait := by
      have hs := (hmatch0.state_sync hft).1
      rw [hold] at hs
      split at hs
      · assumption
      · cases hs
    have hact : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
      ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩
    exact TcpLayerTopInv.TwLive.lt_anchor
      (hrel.host_queue.deferred_timers at_ row hslot hne_cl hbit0).closing hrowTw
      (hNB.time_wait_exact at_ row inc hact hrowTw)

/-- A `.process` arrival leaves PAWS on in its record: the row it leaves is past SYN-SENT and
agrees with its log (`agreed_sync`), or the row was past SYN-SENT and the record keeps its
`Agreed`. -/
theorem procOut_paws
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ row row' init inc x m rest inc' urg)
    (hss : row.state ≠ .SynSent ∨ (row'.state ≠ .TimeWait ∧ row'.state ≠ .SynSent)) :
    inc'.agreed.pawsEnabled = true := by
  by_cases waits : row'.state = .SynSent
  · have hnss : row.state ≠ .SynSent := hss.resolve_right (fun h => h.2 waits)
    rw [hout.agreed (peerSyn_of_row hft hnss hmatch0)]
    exact hRows.paws_used.of_last hmatch0.in_names hcs_nm
  · refine hout.ok.paws ?_ waits
    have closed := hout.not_closed
    have listens := hout.not_listen
    revert closed listens
    cases row'.state <;> simp [HasFourTuple]

/-- The `hss` premise of `arrive_process_step_rel_of_out`, from a state fact in scope. -/
macro "proc_ss" : tactic => `(tactic| first
  | exact Or.inl (by intro h0; simp only [h0, reduceCtorEq] at *)
  | exact Or.inr ⟨by intro h0; simp only [h0, reduceCtorEq] at *,
      by intro h0; simp only [h0, reduceCtorEq] at *⟩)

/-- The `handoffIssued` premise of `arrive_process_step_rel_of_out`, from a state fact in
scope (only a SYN-RECEIVED row holds an inherited sequence floor) or from the hypotheses. -/
macro "proc_issued" : tactic => `(tactic| first
  | (refine Or.inl ?_; intro h0; simp only [h0, reduceCtorEq] at *; done)
  | (refine Or.inl ?_; assumption)
  | assumption)

/-- `ProcOut` with no queued report gives the host step. A SYN-RECEIVED row that still
holds the sequence floor of a TIME-WAIT hand-off has issued its ISS before the arrival
(`handoffIssued`): the arrival clears the floor (`ProcRowOk.from_tw_clear`). The floor is
held from the hand-off, the ISS issued when the <SYN,ACK> is pulled, so this is a fact of
the arrival, not of the row: a SYN-RECEIVED step gives it from the ACK it took
(`TcpLayerTopDataGeneralProcHost.iss_issued_of_synReceived_ack`). -/
theorem arrive_process_step_rel_of_out
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      at_ row row' init inc x m rest inc' urg)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some (TcpEffect.waitedRow row')))
    (hss : row.state ≠ .SynSent ∨ (row'.state ≠ .TimeWait ∧ row'.state ≠ .SynSent) := by proc_ss)
    (handoffIssued : row.state ≠ .SynReceived ∨
      (row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none) := by proc_issued)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r l es t t := by
  have issued : row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none :=
    TcpLayerTopDataGeneralProcHost.handoffIssued_of_state hRows hslot hft hcs_nm hmatch0 handoffIssued
  have hclk_t : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  refine TcpLayerTopDataGeneralProcHost.arrive_process_step_rel
    (pawsKept := procOut_paws hRows hft hcs_nm hmatch0 hout hss)
    (agreedKept := fun seen => by
      rw [hout.agreed seen]; exact TcpLayerTopAgreedSameBase.same_refl _ _)
    (takesFirst := hout.takesFirst) (refused := fun other => absurd hout.taken other)
    (hs'_ck := hs'_ck) (hs'_dev := hs'_dev) (start := hout.start) (cs' :=
      Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (init := init) (urg := urg)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal ?_ hout.rest_urgent
    (by simp) (fun n hn => by simp [Function.update, hn]) hout.reads hout.carried hout.syns
    hout.acks hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hout.gen hout.ends hout.not_closed hout.not_listen
    (by rw [hs'_clk, ← hclk_t]; exact hout.now_eq) hout.deferred hout.reports_none hout.reports_some
    hout.advice hout.timer (procOut_twLive hrel hNB hslot hft hcs_nm hmatch0 hout
      (by
        have h2 := TcpLayerTopDataKept.latest_le_clock (cookieKey := cookieKey) (deviceMtu := deviceMtu) (receiveBytes := config.receive_bytes)
          (key := key) l now
        rw [← hrel.clock_inv.clock_eq] at h2
        exact h2) hss) hout.burst hout.ok issued
  intro hnone e he r hr
  obtain ⟨n, hn, -⟩ := hout.rest_reports e he r hr
  rw [hnone] at hn
  cases hn

/-! ## `SegRel` from `TcpEffect.takeGeneral`'s decode -/

/-- The `SegRel` of the segment `TcpEffect.takeGeneral` decodes, with the payload
bounds `arrive_text` reads, from the decode it runs: `segment.decode_received`
answers `Ok decoded` and `arrive.seg_of` turns `decoded` into `sg`. The
segment `s` the octets are accepted as (`Received`) has the header
`decode_received_rfc_with_options` names (every accepted header is
`parseHeader` of the octets), so its flags, SEG.SEQ, SEG.ACK and SEG.WND are
the decoded fields `seg_of` copies into `sg`; its data is the octets after
the decoded data offset, which is `sg.at`, with `sg.text` octets; and with
the decoded options read as `s.options` (`Rep`, as
`decode_received_rfc_with_options` gives for the segment it names), its first
TSopt is `sg.stamps`. -/
theorem segRel_of_take {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {net' : Network} {s : Segment}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hrecv : Received net' (tcpOcts bytes.val) (.accept s))
    (hrep : TcpSegmentRfc.Rep decoded.options s.options) :
    SegRel sg s ∧ sg.at.val + sg.text.val ≤ bytes.length ∧
      (∀ i, i < sg.text.val →
        s.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val) ∧
      s.header.urgent.toNat = sg.urgent.val := by
  obtain ⟨-, h65, -, h4do, -⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded hdec
  obtain ⟨sg0, hsg0, hsq, hak, hfl, hw0, hurg, hat, htx, hstmp⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  rw [hsg] at hsg0
  obtain rfl := Result.ok_injective hsg0
  obtain ⟨s0, hr0, hh0, -⟩ := TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec
  have hhdr : s.header = s0.header := hrecv.2.2.2.2.2.1.trans hr0.2.2.2.2.2.1.symm
  have hdo : (parseHeader (tcpOcts bytes.val)).dataOffset = decoded.fields.data_offset.val := by
    rw [← hrecv.2.2.2.2.2.1, hhdr, hh0]
  have hdata : s.data = (tcpOcts bytes.val).drop (4 * decoded.fields.data_offset.val) := by
    rw [hrecv.2.2.2.2.2.2.1, ← hdo]; rfl
  have hblen : bytes.length = bytes.val.length := rfl
  have urgent : s.header.urgent.toNat = sg.urgent.val := by
    rw [hhdr, hh0, hurg]
    exact UInt16.toNat_ofNat_of_lt' (by simpa using decoded.fields.urgent.hBounds)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, urgent⟩, ?_, ?_, urgent⟩
  · rw [hhdr, hh0, hfl]
  · rw [hhdr, hh0, hsq]
  · rw [hhdr, hh0, hak]
  · rw [hhdr, hh0, hw0]
  · rw [hdata, htx, List.length_drop, tcpOcts, List.length_map, hblen]
  · have hts : s.tsValues = s.options.filterMap TcpSegmentRfc.tsOf := rfl
    rw [hts, ← hrep.ts, hstmp]
    cases decoded.options.timestamps <;> rfl
  · rw [htx]; omega
  · rw [hat, htx]; omega
  · intro i hi
    rw [htx] at hi
    rw [hdata, hat, tcpOcts, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
      List.getD_eq_getElem?_getD]
    rw [hblen] at hi
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

#print axioms segRel_of_take

/-- The row-level half of an open-row arrival that passed the ACK check. The
row `c` in slot `at_` (already stepped to the call's clock `t`) is in
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK
(`OpenEnv`); the segment `sg` decodes to `arv.segment`, is not a SYN the
host ignores and does not cross a SYN,ACK; it passed RFC 7323's checks
(no PAWS rejection, no missing TSopt), carries <ACK> without <RST> or
<SYN>; the octets are `bytes`, which `TcpEffect.takeGeneral` decodes
(`decode_received`, then `seg_of` to `sg`), with the decoded options read as
the segment's (`SegRel` and the payload bounds follow, `segRel_of_take`);
`arrive_ack_with` answered `Go` and `arrive_open_general_with` left
the row `c'`. The host `s'` holds `c'` at `at_` at clock `t`, owing reports
as the host sets it. Then the decision `.process` (with the CE mark taken,
the queue left and the RTT sample of the run) meets `RecvOk`, and the
processed row meets `ProcOut`. -/
def GoStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.reports_owed = (s.reports_owed || c'.reports.pending) →
    ∃ ceHon q samp m rest inc' urg,
      let x := openRx c c.now.val bts arv .process ceHon q samp
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x ∧
      ProcOut mem laws config key cookieKey deviceMtu s' cs l ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc x m rest inc' urg

end TcpLayerTopDataGeneralGo
