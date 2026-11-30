import TcpLayerTopDataGeneralProcHost
import TcpLayerTopDataGeneralGoTakesText
import TcpLayerTopDataGeneralClassifyRun
import TcpLayerTopDataGeneralOpenBranch
import TcpLayerTopDataGeneralGoTextOpen
import TcpLayerTopDataGeneralGoTextRecv
import TcpLayerTopDataGeneralGoTextUrg
import TcpLayerTopDataEarlyAbove
import TcpLayerTopDataArriveAck
import TcpLayerTopDataProcBurst
import TcpLayerTopDataGeneralGoReads
import TcpLayerTopDataUserHelpers
import TcpLayerTopDataGeneralGoAckSeq
import TcpLayerTopHandshakeReclaim
import TcpLayerTopDataGeneralGoSyns
import TcpLayerTopDataArrivePrep
import TcpLayerTopFrameEvents
import TcpLayerTopDataGeneralGoAckObs
import TcpLayerTopHandshakeSynRecvSpecs
import TcpLayerTopDataGeneralGoAckSndRow
import TcpLayerTopDataGeneralEnvTrace
import TcpLayerTopHandshakeStatusSet
import TcpLayerCalls
import TcpLayerTopCloseArriveUntaken
import TcpLayerTopDataGeneralGoTextZero
import TcpLayerTopDataGeneralGoTextBounds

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
  the decode `Tcp.take_general` runs on `bytes`; `segRel_of_take` gives `SegRel` and the payload bounds from it.

`ProcRowOk` of the processed row on the same-ACK slice, as far as this module
goes:

* timestamps: `arrive_text_ts_at` (the text stage keeps when TS.Recent was
  recorded), `tsSync_snoc_open_take` (RFC 7323 section 4.3: the log's
  timestamp state after the arrival matches the row `note_timestamp`
  leaves), `go_slice_ts_sync` (`RowMatchesInc.ts_sync` of the processed row);
* timers: `go_slice_keep`, `goStep_slice_timers` (`persist_floor`,
  `persist_at_una`, `time_wait_exact`, `rtt_min_floor`); `time_wait_only` and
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

/-- The row `row` with its urgent report set to `n` (`reports.urgent`, `urgent_remaining`). -/
def UrgentSet {Bf Rn : Type} (row row' : conn.Conn Bf Rn) (n : Nat) : Prop :=
  row'.reports.pending = true ∧
  row'.reports.close = row.reports.close ∧
  row'.reports.icmp = row.reports.icmp ∧
  row'.reports.r1 = row.reports.r1 ∧
  row'.reports.abandoned = row.reports.abandoned ∧
  row'.reports.urgent = true ∧
  row'.reports.urgent_remaining.val = n

/-- The row-level half of a `.process` arrival on slot `at_` (row `row` before,
`row'` after; record `nm := slotRecordId at_ row` with logs `init ++ [inc]`
under `cs`), as the host step takes it. `t` is the call's clock. -/
structure ProcOut {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (t : Nat)
    (at_ : Usize) (row row' : conn.Conn Bf Rn) (init : List (Inc Msg)) (inc : Inc Msg)
    (x : Rx) (m : RecvMore) (rest : List (CallsEv Msg)) (inc' : Inc Msg) (urg : Option Nat) :
    Prop where
  time : x.t = t
  rest_internal : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) x.t e
  rest_reports : ∀ e ∈ rest, ∀ r, e = .queueReport (slotRecordId at_ row) x.t r →
    ∃ n, urg = some n ∧ r = .urgent n
  rest_urgent : ∀ n, urg = some n →
    (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
      [.queueReport (slotRecordId at_ row) x.t (.urgent n)]
  reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
    (toHostLog (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest))
    (Function.update cs (slotRecordId at_ row) (init ++ [inc']))
  carried : inc'.carried = inc.carried
  /-- On a synchronized connection the arrival negotiates nothing: the record
  keeps its `Agreed` (a SYN-SENT row's `<SYN,ACK>` fixes it). -/
  agreed : TcpProtoSpec.phase inc.agreed inc.proto = TcpProtoSpec.Phase.synchronized →
    inc'.agreed = inc.agreed
  syns : TcpProtoSpec.crossingSyns inc'.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc'.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  acks : (tcpHostForm config.receive_bytes key).Recoverable l t →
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
  now_le : row'.now.val ≤ t
  deferred : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  reports_none : urg = none →
    row'.reports.pending = row.reports.pending ∧ rowPendingReports row' = rowPendingReports row
  reports_some : ∀ n, urg = some n → UrgentSet row row' n
  advice : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed
  ok : ProcRowOk mem laws config key s'
    (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc'
  /-- The log the step leaves: the arrival, then only its reaction and report
  entries (no other arrival, no timer or close entry). -/
  burst : ∃ es, entries inc'.log = entries inc.log ++ .received x m :: es ∧
    ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e
  /-- The native RTT estimator contains the spec's estimate after the log (RFC 6298
  section 2): the arrival's own sample, if any, is the run's (`advancing_ack_rto_sync`). -/
  rto_est : TcpLayerTopRowRecovery.RtoEst row' inc'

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

/-- `ProcOut` with no queued report gives the host step. -/
theorem arrive_process_step_rel_of_out {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hout : ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
      at_ row row' init inc x m rest inc' urg)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row')) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r l es t t := by
  have hclk_t : (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  refine TcpLayerTopDataGeneralProcHost.arrive_process_step_rel (cs' :=
      Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (init := init) (urg := urg)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal ?_ hout.rest_urgent
    (by simp) (fun n hn => by simp [Function.update, hn]) hout.reads hout.carried hout.syns
    hout.acks hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hout.gen hout.ends hout.not_closed hout.not_listen
    (by rw [hs'_clk, ← hclk_t]; exact hout.now_le) hout.deferred hout.reports_none hout.reports_some
    hout.advice hout.ok
  intro hnone e he r hr
  obtain ⟨n, hn, -⟩ := hout.rest_reports e he r hr
  rw [hnone] at hn
  cases hn

/-! ## `SegRel` from `Tcp.take_general`'s decode -/

/-- The `SegRel` of the segment `Tcp.take_general` decodes, with the payload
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
<SYN>; the octets are `bytes`, which `Tcp.take_general` decodes
(`decode_received`, then `seg_of` to `sg`), with the decoded options read as
the segment's (`SegRel` and the payload bounds follow, `segRel_of_take`);
`arrive_ack_with` answered `Go` and `arrive_open_general_with` left
the row `c'`. The host `s'` holds `c'` at `at_` at clock `t`, owing reports
as the host sets it. Then the decision `.process` (with the CE mark taken,
the queue left and the RTT sample of the run) meets `RecvOk`, and the
processed row meets `ProcOut`. -/
def GoStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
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
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.reports_owed = (s.reports_owed || c'.reports.pending) →
    ∃ ceHon q samp m rest inc' urg,
      let x := openRx c c.now.val bts arv .process ceHon q samp
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' urg

/-! ## The `Go` tail of `arrive_open_general_with` -/

/-! ## The ESTABLISHED, accepted, pre-FIN slice: the decision and the text stage -/

section Slice

open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem limit_eq' : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- What the steps of the `Go` tail before the text keep of a row that takes
text (the ACK check not acknowledging a FIN-WAIT-1 row's FIN): the receiving side, the urgent bookkeeping the text stage reads, the
state, the agreement, the generation, the ends, the clock, the reports, the
deferred bit, the negative advice owed, `owes`, the reset owed, the
retransmission limits and the timestamp offset. -/
def StageKeep (c c' : conn.Conn B E) : Prop :=
  c'.recv = c.recv ∧
  c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled ∧
  c'.recv_cold.consumed = c.recv_cold.consumed ∧
  c'.state = c.state ∧ c'.agreed = c.agreed ∧
  c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now ∧ c'.reports = c.reports ∧
  (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
  c'.owes = c.owes ∧ c'.reset = c.reset ∧
  c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
  c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
  c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
  c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧
  c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
  c'.congestion.repair = c.congestion.repair

theorem StageKeep.repair {c c' : conn.Conn B E} (keep : StageKeep c c') :
    c'.congestion.repair = c.congestion.repair := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, repair⟩ := keep
  exact repair

/-- User settings read by the row's settings invariant. -/
def receiveSettings {B E : Type} (row : conn.Conn B E) :=
  (row.nagle, row.settings.algorithm, row.settings.r2_ms,
    row.user_timeout_ms, row.keep_alive_ms, row.settings.reports, row.tos, row.hop_limit, row.opened)

/-- On an ESTABLISHED row (`OpenEnv`), the ACK check answering `Go`, `heard`,
the Timestamps step of an acceptable segment and the ECN steps keep what
`StageKeep` lists. -/
theorem go_stage_rx_with_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c ∧ c5.karn = c2.karn := by
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin, _, _, _, _, _, _, _, _, _, repair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, hdef2, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, hnow2, hends2, hagr2, -, -,
    _, -, -, -, -, -, h_opened2, -, -, -, hreset2, _, _, -, -, -, hgen2,
    _, _, -, hrc2, _, -, hsettings2, hr2_2,
    hr2s_2, -, hadv2, -, -, -, -, htso2, -, -, hhas2, hwindow2, hfa⟩ := hin hrange
  have hfa' : c2.state = c.state ∧ c2.reports = c.reports ∧ c2.owes = c.owes :=
    bool_cases (fun h => ⟨(hfa.1 h).2.1, (hfa.1 h).2.2.2.2.1, (hfa.1 h).2.2.1⟩) (fun h =>
      have hh := (hfa.2 h).2.2.2 (hkf1.not_finWait1 hlift h)
        (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closing hest)
        (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_lastAck hest)
      ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.1⟩)
  have hst2 := hfa'.1
  have hdef2' : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef2, hst2]
    rcases hest with e | e | e <;> rw [e]
  -- `heard`.
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack sack_len hgo
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.recv = c.recv ∧ c3.recv_cold = c.recv_cold ∧ c3.state = c.state ∧
      c3.agreed = c.agreed ∧ c3.generation = c.generation ∧ c3.ends = c.ends ∧ c3.now = c.now ∧
      c3.reports = c.reports ∧
      (c3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c3.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧ c3.owes = c.owes ∧
      c3.reset = c.reset ∧ c3.settings = c.settings ∧ c3.settings.r2_ms = c.settings.r2_ms ∧
      c3.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
      c3.send_cold.ts_offset = c.send_cold.ts_offset := by
    rw [hc3eq]
    exact ⟨hrecv2, hrc2, hst2, hagr2, hgen2, hends2, hnow2, hfa'.2.1, hdef2',
      hadv2, hfa'.2.2, hreset2, hsettings2, hr2_2, hr2s_2, htso2⟩
  have hk3 : StageKeep c c3 ∧ c3.has_rx_ack_window = true ∧ c3.last_rx_ack_window = sg.window ∧
      receiveSettings c3 = receiveSettings c ∧ c3.karn = c2.karn := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h3
    refine ⟨⟨a1, by rw [a2], by rw [a2], a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, by rw [hc3eq]; exact storage.1, by rw [hc3eq]; exact storage.2, by rw [a2],
      by rw [hc3eq]; exact repair⟩,
      by rw [hc3eq]; exact hhas2, by rw [hc3eq]; exact hwindow2, ?_,
      by rw [hc3eq]⟩
    rw [hc3eq]
    change receiveSettings c2 = receiveSettings c
    unfold receiveSettings
    simp only [conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
      conn.Conn.tos, conn.Conn.hop_limit, hsettings2, h_opened2]
  -- The Timestamps step.
  have hk4 : StageKeep c c4 ∧ c4.has_rx_ack_window = true ∧ c4.last_rx_ack_window = sg.window ∧
      receiveSettings c4 = receiveSettings c ∧ c4.karn = c2.karn := by
    cases hs : c3.agreed.stamps
    · rw [hc4b hs]; exact hk3
    · have hrun := hc4a hs
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by change c3.recv.next.val < seq.LIMIT.val; rw [h3.1]; exact env.next_lim)
      rw [hrun] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact hk3
      | some q =>
        rcases q with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split
        · exact hk3
        · exact hk3
  -- The ECN steps.
  by_cases hce : ce = true ∧ c4.agreed.ecn = .On
  · obtain ⟨mask, hm, hmask, _⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
    rw [hc5a hce.1 hce.2] at hm
    obtain rfl := TcpLayerArrive.ok_inj hm
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, repair⟩,
      hhas4, hwindow4, hsettings4, hkarn4⟩ := hk4
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by rw [← a10]; exact hmask, a11, a12, a13, a14,
      a15, a16, a17, a18, a19, a20, repair⟩, hhas4, hwindow4, hsettings4, hkarn4⟩
  · have hoff : ce = true → c4.agreed.ecn = .Off := by
      intro hc
      cases he : c4.agreed.ecn
      · rfl
      · exact absurd ⟨hc, he⟩ hce
    rw [hc5b hoff]
    exact hk4

theorem go_stage_rx (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c := by
  obtain ⟨hk, hseen, hwindow, hset, _⟩ :=
    go_stage_rx_with_karn lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b
  exact ⟨hk, hseen, hwindow, hset⟩

/-- `go_stage_rx_with_karn` for a segment the receive test did not accept but
the zero-window allowance let through (RFC 9293 section 3.10.7.4, first check:
"special allowance should be made to accept valid ACKs"): the run skips
`note_timestamp` and the CE mark (`aogw_go_tail_shape` with `isAcc = false`),
so `c5` is `heard`'s row with only the CWR step on its ECN state. -/
theorem go_stage_rx_untaken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : c.state = .Established)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc5 : c5 = { c3 with incarnation.ecn := tailEcn c3 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c ∧ c5.karn = c2.karn ∧
      c5.agreed = c2.agreed ∧ c5.ecn = tailEcn c2 sg := by
  subst hc5
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have hagr : c3.agreed = c2.agreed := by rw [hc3eq]
  have hecn : c3.ecn = c2.ecn := by rw [hc3eq]
  have htail : tailEcn c3 sg = tailEcn c2 sg := by unfold tailEcn; rw [hagr, hecn]
  have hlast : (c3.agreed = c2.agreed) ∧ tailEcn c3 sg = tailEcn c2 sg := ⟨hagr, htail⟩
  cases hs : c3.agreed.stamps
  · obtain ⟨hk, h1, h2, h3, h4⟩ := go_stage_rx_with_karn lwB lwE env (Or.inl hest) (ce := false)
      (c4 := c3) hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 (fun h => by rw [hs] at h; cases h) (fun _ => rfl)
      (fun h => by cases h) (fun _ => rfl)
    exact ⟨hk, h1, h2, h3, h4, hlast⟩
  · -- The ACK check keeps the receive side (`arrive_ack_with_sync_total_spec`).
    have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
        c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hstep'
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    subst hs1 hs2
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      by_contra hn
      have h1 := (hout (by omega)).1
      cases h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, -⟩ := hin hrange
    have hlim : c3.incarnation.recv.next.val < seq.LIMIT.val := by
      have hr : c3.recv = c.recv := by rw [hc3eq]; exact hrecv2
      change c3.recv.next.val < seq.LIMIT.val
      rw [hr]; exact env.next_lim
    obtain ⟨c4, hc4, hform⟩ :=
      TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
        (eM := eM) c3 sg hlim
    obtain ⟨hk, h1, h2, h3, h4⟩ := go_stage_rx_with_karn lwB lwE env (Or.inl hest) (ce := false)
      (c4 := c4) hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 (fun _ => hc4) (fun h => by rw [hs] at h; cases h)
      (fun h => by cases h) (fun _ => rfl)
    -- `note_timestamp` writes only TS.Recent and its time, which `StageKeep` does not read.
    have hc4' : c4 = c3 ∨ ∃ (v : U32) (t : U64), c4 =
        { c3 with incarnation.ts_recent := v, incarnation.recv_cold :=
            { c3.incarnation.recv_cold with ts_recent_at := t } } := by
      revert hform
      cases sg.stamps with
      | none => intro h; exact Or.inl h
      | some q =>
        rcases q with ⟨v, e⟩
        rintro ⟨pos, -, h⟩
        try dsimp only at h
        split at h
        · exact Or.inr ⟨v, c3.now, h⟩
        · exact Or.inl h
    rcases hc4' with rfl | ⟨v, t, rfl⟩
    · exact ⟨hk, h1, h2, h3, h4, hlast⟩
    · exact ⟨hk, h1, h2, h3, h4, hlast⟩

/-- An ACK check that answered `Go` on an open row saw SEG.ACK, lifted against
SND.UNA, in `[SND.UNA - MAX.SND.WND, SND.MAX]`. -/
theorem go_ack_in_range (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ ack, seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hl, hout, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, -⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1
  refine ⟨ack, hl, ?_⟩
  by_contra hn
  have h1 := (hout (by omega)).1
  cases h1

/-- `RcvSyncAt`, `RecvBufAt` and `RecvEarlyAt` read the receiving side,
the retained FIN marker and the urgent bookkeeping of the row. -/
theorem rx_clauses_congr (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {r1 r2 : conn.Conn B E} (hr : r1.recv = r2.recv)
    (hu : r1.recv_cold.urgent_signaled = r2.recv_cold.urgent_signaled)
    (hc : r1.recv_cold.consumed = r2.recv_cold.consumed)
    (fin : r1.recv_cold.early_fin = r2.recv_cold.early_fin)
    (buffer : r1.recv_buffer = r2.recv_buffer) (early : r1.early = r2.early)
    (a : Agreed) (p : List Event) (dl : Nat) :
    (RcvSyncAt lwE r1 a p ↔ RcvSyncAt lwE r2 a p) ∧
    (RecvBufAt lwB r1 a p dl ↔ RecvBufAt lwB r2 a p dl) ∧
    (RecvEarlyAt lwB lwE r1 a p ↔ RecvEarlyAt lwB lwE r2 a p) := by
  unfold RcvSyncAt RecvBufAt RecvEarlyAt ringByteAt keptPeerFin
  rw [hr, hu, hc, fin, buffer, early]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- `RcvSyncAt` and `RecvEarlyAt` read of the receiving side only RCV.NXT,
the window's edge, the FIN flag and IRS, besides the retained FIN marker, the ring
and the run table: rows that differ in RCV.UP (or the reports, the cold mask,
the urgent bookkeeping) agree on both. -/
theorem rx_sync_early_congr (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {r1 r2 : conn.Conn B E} (hn : r1.recv.next = r2.recv.next) (he : r1.recv.edge = r2.recv.edge)
    (hf : r1.recv.fin = r2.recv.fin) (hi : r1.recv.irs = r2.recv.irs)
    (fin : r1.recv_cold.early_fin = r2.recv_cold.early_fin)
    (buffer : r1.recv_buffer = r2.recv_buffer) (early : r1.early = r2.early)
    (a : Agreed) (p : List Event) :
    (RcvSyncAt lwE r1 a p ↔ RcvSyncAt lwE r2 a p) ∧
    (RecvEarlyAt lwB lwE r1 a p ↔ RecvEarlyAt lwB lwE r2 a p) := by
  unfold RcvSyncAt RecvEarlyAt ringByteAt keptPeerFin
  rw [hn, he, hf, hi, fin, buffer, early]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A segment without text on a row with a retained FIN (`KeptFin`), URG set
or clear, at any SEG.SEQ in the window: the text stage takes nothing, runs
only its urgent step and keeps the retained FIN. -/
abbrev KeptFinEmpty (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  TcpLayerArrive.KeptFin c ∧ ¬ sg.text > 0#usize

/-- The receive geometry of an ESTABLISHED row whose receive tail keeps the
row ESTABLISHED: no retained FIN, or a retained FIN (`KeptFin`) and
in-order new text, URG set or clear, whose capped take stops before the FIN's
backing run (`CappedTextBeforeFinRun`), or a retained FIN and a segment
without text, URG set or clear (`KeptFinEmpty`). -/
abbrev TailGeometry (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  (¬ TcpLayerArrive.KeptFin c) ∨
    (TcpLayerArrive.KeptFin c ∧
      ∃ position textPosition : U64,
        seq.lift_seq c.recv.next sg.seq = ok position ∧
        position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
          ok textPosition ∧
        textPosition.val ≤ c.recv.next.val ∧
        c.recv.next.val - textPosition.val < sg.text.val ∧
        TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition) ∨
    KeptFinEmpty c sg

/-- A row that keeps no FIN puts none in the decision's queue. -/
theorem keptPeerFin_toList_of_not_kept {c : conn.Conn B E} (h : ¬ TcpLayerArrive.KeptFin c) :
    (TcpLayerTopInv.keptPeerFin c).toList = [] := by
  rw [(TcpLayerTopInv.keptPeerFin_none_iff c).mpr (fun k => h ⟨k.2.1, k.2.2⟩)]
  rfl

/-- `U8.saturating_add` is the sum capped at `U8.max`. -/
theorem sat_add_u8_val (a b : U8) :
    (core.num.U8.saturating_add a b).val = min (a.val + b.val) U8.max := by
  unfold core.num.U8.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U8 = U8.max := by scalar_tac
  rw [hmax]
  change min U8.max (a.val + b.val) % 2 ^ UScalarTy.U8.numBits = min (a.val + b.val) U8.max
  have hlt : min U8.max (a.val + b.val) < 2 ^ UScalarTy.U8.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

/-- A row whose kept-FIN slot is filled keeps a FIN (`KeptFin`). -/
theorem keptFin_of_isSome {c : conn.Conn B E} (h : (TcpLayerTopInv.keptPeerFin c).isSome = true) :
    TcpLayerArrive.KeptFin c := by
  by_contra absent
  rw [(TcpLayerTopInv.keptPeerFin_none_iff c).mpr (fun k => absent ⟨k.2.1, k.2.2⟩)] at h
  cases h

/-- A row before the peer's FIN that keeps a FIN fills its kept-FIN slot. -/
theorem isSome_of_keptFin {c : conn.Conn B E} (fresh : c.recv.fin = false)
    (kept : TcpLayerArrive.KeptFin c) : (TcpLayerTopInv.keptPeerFin c).isSome = true := by
  unfold TcpLayerTopInv.keptPeerFin
  split
  · rfl
  · next absent => exact absurd ⟨fresh, kept.1, kept.2⟩ absent

/-- A row that keeps no FIN reads no history: the `history` premise of the
`TailGeometry` slice lemmas, for any local configuration `cfg`. -/
theorem noKeptHistory (cfg : LocalConfig) {c : conn.Conn B E} (h : ¬ TcpLayerArrive.KeptFin c)
    {a : Agreed} {p : List Event} :
    TcpLayerArrive.KeptFin c → ValidTraceUntimed (fun _ : Unit => cfg) () exNet 0 a p :=
  fun k => absurd k h

/-- The text stage for `KeptFinEmpty`: `arrive_text` on the row `c5` the ACK
check and the ECN steps left (RCV.NXT and the state kept) runs only its urgent
step (`arrive_text_empty_open_spec`): the row is `c5` but for RCV.UP, the
reports, the cold receive state and the cold mask, with the retained FIN
marker and the deferred bit kept. -/
theorem kept_fin_empty_text (lwB : PoolProofs.Lawful iR iM)
    {c c5 c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h5recv : c5.recv = c.recv) (h5st : TcpLayerTopDataGeneralGoTakesText.TakesText c5.state)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hfin0 : (sg.flags &&& arrive.FIN) = 0#u8)
    (ring5 : RingWf lwB c5.recv_buffer) (hrfin : c.recv.fin = false)
    (hempty : KeptFinEmpty c sg)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    (if ((sg.flags &&& arrive.URG) != 0#u8) = true then
      arrive.Conn.note_urgent iR iM eR eM c5 sg c5.recv.next else ok c5) = ok c6 ∧
    c6 = { c5 with
      incarnation.recv := { c5.recv with urgent := c6.recv.urgent }
      reports := c6.reports
      incarnation.recv_cold := c6.recv_cold
      incarnation.cold_mask := c6.cold_mask } ∧
    c6.recv_cold.early_fin = c5.recv_cold.early_fin ∧
    (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨-, empty⟩ := hempty
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; omega
  have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
  obtain ⟨u, stage, run⟩ := TcpLayerTopDataProcText.arrive_text_empty_open_spec lwB c5 sg bytes
    h5st fresh5 hsyn0 hfin0 ring5 bounded5 empty
  rw [hc6] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  obtain ⟨u', stage', shape, -, -, -, deferred, -⟩ :=
    TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
  obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans stage)
  refine ⟨stage, shape, ?_, deferred⟩
  split at stage
  · exact TcpLayerArrive.note_urgent_early_fin iR iM eR eM c5 _ sg _ stage
  · rw [← TcpLayerArrive.ok_inj stage]

/-- The ACK check answering `Go`, `heard`, the Timestamps step and the ECN
steps leave a sound cold mask (`ColdMaskSound`). -/
theorem go_stage_mask (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn :=
          { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) :
    ColdMaskSound c5 := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2mask := (hin hrange).1
  have h2recv : c2.recv = c.recv := (hin hrange).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3mask : ColdMaskSound c3 := by rw [hc3eq]; exact h2mask
  have h4mask : ColdMaskSound c4 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b hs]; exact h3mask
    · have hnext : c3.recv.next.val < seq.LIMIT.val := by
        rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg hnext
      rw [hc4a hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact h3mask
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact h3mask
  by_cases hce : ce = true ∧ c4.agreed.ecn = .On
  · obtain ⟨mask, hm5, _, hmask⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { c4 with incarnation.ecn :=
        { tailEcn c4 sg with ece_owed := true } }
    rw [hc5a hce.1 hce.2] at hm5
    obtain rfl := TcpLayerArrive.ok_inj hm5
    exact hmask
  · have hoff : ce = true → c4.agreed.ecn = .Off := by
      intro hc
      cases he : c4.agreed.ecn
      · rfl
      · exact absurd ⟨hc, he⟩ hce
    rw [hc5b hoff]
    unfold tailEcn
    split
    · exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece h4mask
    · exact h4mask


section TextStage

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

/-- The text stage of the receive tail (`arrive_text` on the row `c5` the
ECN steps left) for either `TailGeometry`: the row keeps everything but the
ACK owed, the cold mask, the timers, the reports, the cold receive state,
RCV.NXT, the urgent pointer, the unacknowledged count, the ring and the run
table; RCV.NXT moves up to the window's right edge, which stays; a segment
without text leaves RCV.NXT; the ACK owed is kept (and is set when a segment
with text meets a retained FIN); the retransmission, persist, TIME-WAIT and idle timers and the
deferred bit stay. -/
theorem go_text_stage (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (h5recv : c5.recv = c.recv) (h5st : TcpLayerTopDataGeneralGoTakesText.TakesText c5.state)
    (stageRing : c5.recv_buffer = c.recv_buffer) (stageRuns : c5.early = c.early)
    (stageFin : c5.recv_cold.early_fin = c.recv_cold.early_fin) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hfin0 : (sg.flags &&& arrive.FIN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    c6 = { c5 with
      incarnation.ack_owed := c6.ack_owed
      changed := c6.changed
      incarnation.cold_mask := c6.cold_mask
      incarnation.timers := c6.timers
      reports := c6.reports
      incarnation.recv_cold := c6.recv_cold
      incarnation.recv := { c5.recv with
        next := c6.recv.next
        urgent := c6.recv.urgent
        unacknowledged := c6.recv.unacknowledged }
      recv_buffer := c6.recv_buffer
      early := c6.early } ∧
    c.recv.next.val ≤ c6.recv.next.val ∧ c6.recv.next.val ≤ c.recv.edge.val ∧
    c6.recv.edge = c.recv.edge ∧
    (sg.text = 0#usize → c6.recv.next = c.recv.next) ∧
    (TcpLayerArrive.KeptFin c → sg.text > 0#usize → c6.ack_owed = true) ∧
    (c5.ack_owed = true → c6.ack_owed = true) ∧
    c6.timers.retransmit = c5.timers.retransmit ∧
    c6.timers.time_wait = c5.timers.time_wait ∧
    c6.timers.persist = c5.timers.persist ∧
    c6.timers.idle = c5.timers.idle ∧
    (c6.timers.wake.val = min c6.timers.retransmit.val
      (min c6.timers.ack.val (min c6.timers.time_wait.val
        (min c6.timers.persist.val c6.timers.idle.val))) ∨ c6.timers = c5.timers) ∧
    (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 ∧
    ((TcpLayerTopInv.keptPeerFin c6).isSome = true →
      ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len, held.2 = c6.recv_cold.early_fin.val) ∧
    (TcpLayerArrive.KeptFin c → c6.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
      (lwB.view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
    rw [h5recv, stageRing]; exact hroom
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  rcases hgeometry with hnoKept | ⟨kept, position, textPosition, lifted, textLifted,
    inOrder, hasText, cap⟩ | third
  · have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
      change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val)
      rw [h5recv, stageFin]
      exact hnoKept
    obtain ⟨c6', hc6', hpost, stayed⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg bytes
      h5st (by rw [h5recv]; exact hrfin) hsyn0 hfin0
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
      (by rw [stageRing, h5recv]; exact hroom)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
      (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
    rw [hc6] at hc6'
    obtain rfl := TcpLayerArrive.ok_inj hc6'
    obtain ⟨b_wf, b_slen, b_elen, b_runs, b_nge, b_nle, b_edge, b_irs, -, -, -, b_room,
      b_next_clear, -, -⟩ := TcpLayerTopDataGeneralGoTextBounds.text_open_bounds lwB lwE hpost hroom5
    have geometry : TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 :=
      ⟨b_nge, b_nle, b_edge, b_irs, b_wf, b_slen, b_elen, b_room, b_runs,
        TcpLayerTopDataEarlyAbove.above_of_runs b_runs b_next_clear⟩
    dsimp only [ArriveTextOpenPost] at hpost
    obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
    dsimp only [TakeTextBytesPost] at htake
    obtain ⟨-, -, -, -, hge, hcap, -, -, -, deferred, ackMono, rt, tw, per, idle, wake, hq, -⟩ :=
      htake
    have e6 : c6.recv.edge = c.recv.edge := by rw [heq]; dsimp only; rw [h5recv]
    rw [h5recv] at hge hcap hq
    rw [stageRuns] at hq
    refine ⟨heq, hge, hcap, e6, ?_, fun k _ => absurd k hnoKept, ackMono, rt, tw, per, idle, wake,
      deferred, geometry, fun filled => absurd (keptFin_of_isSome filled) stayed,
      fun k => absurd k hnoKept⟩
    intro h0
    have h0v : sg.text.val = 0 := by rw [h0]; rfl
    apply UScalar.eq_of_val_eq
    by_contra hne
    have hlt : c.recv.next.val < c6.recv.next.val := by
      have : c.recv.next.val ≠ c6.recv.next.val := fun e => hne e.symm
      omega
    rcases hq c.recv.next.val le_rfl hlt with hb | ⟨hlo, hhi⟩
    · exact hnot hb
    · rw [h0v, Nat.add_zero] at hhi
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _))
        (Nat.le_trans (Nat.le_max_left _ _) hlo))
  · have keptC5 : TcpLayerArrive.KeptFin c5 := by
      change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val
      rw [h5recv, stageFin]
      exact kept
    have stops : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE
        c5 sg textPosition := by
      unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
      rw [h5recv, stageRing, stageRuns, stageFin]
      exact cap
    obtain ⟨u, -, ushape, -, ufin, udef, -, -, cold, urgent, reports, host, timers, backing, -⟩ :=
      TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
        h5st mask (by rw [stageRing]; exact hwf)
        (by rw [stageRuns, h5recv, stageRing, hmin]; exact hruns)
        (by rw [h5recv]; exact hrfin) keptC5 (by rw [h5recv]; exact hedge)
        (by rw [h5recv]; exact lifted) textLifted (by rw [h5recv]; exact inOrder)
        (by rw [h5recv]; exact hasText) hfin0 hbytes hc6 (Or.inr stops)
    obtain ⟨cm, up, reps, rc, rfl⟩ : ∃ cm up reps rc, u = { c5 with
        incarnation.cold_mask := cm, incarnation.recv := { c5.recv with urgent := up },
        reports := reps, incarnation.recv_cold := rc } := ⟨_, _, _, _, ushape⟩
    obtain ⟨held, heldIn, heldFin, -⟩ := stops
    obtain ⟨short, kept6, pending, ackOwed, counted⟩ := backing ⟨held, heldIn, heldFin⟩
    have geometry := TcpLayerTopDataGeneralGoTextOpen.pending_fin_receive_geometry lwB lwE keptC5
      short hroom5 pending
    obtain ⟨ge, edgeSame, -⟩ := pending
    have below : c5.recv_cold.early_fin.val < c.recv.edge.val := by
      have e : c5.recv_cold.early_fin.val < c5.recv.edge.val := keptC5.2
      rw [h5recv] at e
      exact e
    refine ⟨?_, by rw [← h5recv]; exact ge, by omega, by rw [edgeSame, h5recv], fun h0 => ?_,
      fun _ _ => ackOwed, fun _ => ackOwed, timers.retransmit, timers.time_wait, timers.persist,
      timers.idle, timers.wake, host.deferred.trans udef, geometry,
      fun _ => by rw [cold, ufin]; exact kept6,
      fun _ => by rw [counted, sat_add_u8_val]; exact Nat.min_le_left _ _⟩
    · refine timers.shape.trans ?_
      rw [cold, urgent, reports]
    · exfalso
      have h0v : sg.text.val = 0 := by rw [h0]; rfl
      omega
  · -- No text: only the urgent step runs (`kept_fin_empty_text`), URG set or clear.
    obtain ⟨-, shape, efin, udef⟩ := kept_fin_empty_text lwB h5recv h5st hle hedge hsyn0 hfin0
      (by rw [stageRing]; exact hwf) hrfin third hc6
    have n6 : c6.recv.next = c5.recv.next := by rw [shape]
    have e6 : c6.recv.edge = c5.recv.edge := by rw [shape]
    have irs6 : c6.recv.irs = c5.recv.irs := by rw [shape]
    have ring6 : c6.recv_buffer = c5.recv_buffer := by rw [shape]
    have early6 : c6.early = c5.early := by rw [shape]
    have ack6 : c6.ack_owed = c5.ack_owed := by rw [shape]
    have timers6 : c6.timers = c5.timers := by rw [shape]
    have unackEq : c6.recv.unacknowledged = c5.recv.unacknowledged := by rw [shape]
    have geometry : TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 :=
      ⟨Nat.le_of_eq (by rw [n6]), by rw [n6, e6, h5recv]; exact hle, e6, irs6,
        by rw [ring6, stageRing]; exact hwf, by rw [ring6], by rw [early6],
        by rw [e6, n6, ring6]; exact hroom5,
        by rw [early6, n6, e6, ring6, stageRuns, h5recv, stageRing, hmin]; exact hruns,
        by rw [early6, n6, stageRuns, h5recv]; exact hm.early_above_next hft⟩
    have backed6 : (TcpLayerTopInv.keptPeerFin c6).isSome = true →
        ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len,
          held.2 = c6.recv_cold.early_fin.val := by
      intro _
      rw [early6, efin, stageRuns, stageFin]
      exact hm.kept_fin_backed hft (isSome_of_keptFin hrfin third.1)
    have unack6 : TcpLayerArrive.KeptFin c →
        c6.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1 :=
      fun _ => by rw [unackEq]; exact Nat.le_succ _
    refine ⟨?_, Nat.le_of_eq (by rw [n6, h5recv]), by rw [n6, h5recv]; exact hle, by rw [e6, h5recv],
      fun _ => by rw [n6, h5recv], fun _ h => absurd h third.2, fun h => by rw [ack6]; exact h,
      by rw [timers6], by rw [timers6], by rw [timers6], by rw [timers6], Or.inr timers6,
      udef, geometry, backed6, unack6⟩
    obtain ⟨cm, up, reps, rc, rfl⟩ : ∃ cm up reps rc, c6 = { c5 with
        incarnation.recv := { c5.recv with urgent := up }
        reports := reps
        incarnation.recv_cold := rc
        incarnation.cold_mask := cm } := ⟨_, _, _, _, shape⟩
    rfl

end TextStage

/-- The frame of the receive tail's text stage (`go_text_stage`): `c6` is `c5`
but for the ACK owed, the cold mask, the timers, the reports, the cold
receive state, RCV.NXT, RCV.UP, the unacknowledged count, the ring and the
run table; the deferred bit stays. -/
abbrev TextStageFrame (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c5 c6 : conn.Conn B E) : Prop :=
  c6 = { c5 with
    incarnation.ack_owed := c6.ack_owed
    changed := c6.changed
    incarnation.cold_mask := c6.cold_mask
    incarnation.timers := c6.timers
    reports := c6.reports
    incarnation.recv_cold := c6.recv_cold
    incarnation.recv := { c5.recv with
      next := c6.recv.next
      urgent := c6.recv.urgent
      unacknowledged := c6.recv.unacknowledged }
    recv_buffer := c6.recv_buffer
    early := c6.early } ∧
  (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  TcpLayerTopDataGeneralGoTextOpen.PendingFinReceiveGeometry lwB lwE c5 c6 ∧
  ((TcpLayerTopInv.keptPeerFin c6).isSome = true →
    ∃ held ∈ boardOf (lwE.view c6.early.rows) c6.early.len, held.2 = c6.recv_cold.early_fin.val)

/-- The slice of `GoStep` on an ESTABLISHED row before the peer's FIN, for
every receive geometry the tail keeps ESTABLISHED (`TailGeometry`): a
segment without RST, SYN or FIN, with ACK, acceptable (`rxVerd` is
`.accept`), whose ACK check answered `Go`. The run's text stage
(`arrive_text` from the row `c5` the ACK, Timestamps and ECN steps left)
gives the decision `.process` with the out-of-order positions `c6` holds
and, on a row that keeps the peer's FIN ahead of RCV.NXT, that FIN's
sequence number (`keptPeerFin`), the CE mark taken when ECN is on and RTT
sample `samp`; that decision meets `RecvOk`, `c6` meets the receive-side
clauses against the log with the arrival appended, and the run ends in `c'`
as `aogw_go_tail` reads it. A kept FIN reads the log's history
(`ValidTraceUntimed`). -/
theorem go_slice_recv_tail (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    -- the segment's octets
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c).toList)
          samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        (¬ TcpLayerArrive.KeptFin c → ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg ∧
        TextStageFrame lwB lwE c5 c6) ∧
      reply = .None ∧
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq'] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.accept`: no missing TSopt, no PAWS rejection, in the window.
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  -- The run after the ACK check.
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, hwindow⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  obtain ⟨hrep, hcl, hncl⟩ := htail hA
  refine ⟨c5, c6, hc6, hkeep, hwindow, ?_, hrep, hcl, hncl⟩
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hearly5 : RecvEarlyAt lwB lwE c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hrunsMin := hruns
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h | h
    · exact h
    · by_cases he : c.state = .Established
      · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
        rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0
      · exact absurd (hkf1.iss_lt_una he) (by omega)
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestP : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hsynA]
    rfl
  have hestAll : ∀ y : Rx, established inc.agreed (inc.proto ++ [.received y]) = true := by
    intro y
    unfold established
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp env.peer_syn
    rw [TcpProtoSpec.Handshake.peerSyn_append hps,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  have stageMask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
    (hc5a hA) hc5b
  obtain ⟨frame6, -, -, -, -, -, -, -, -, -, -, -, deferred6, geometry6, backed6, -⟩ := go_text_stage lwB lwE hm hest h5recv
    (by rw [h5st]; exact hest) stageRing stageRuns stageFin stageMask hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes
    hgeometry hc6
  have core :
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c).toList)
          samp;
        ReceiveQueueOk inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        (¬ TcpLayerArrive.KeptFin c → ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg) := by
    have state6 : c6.state = c5.state := by
      have h := congrArg (fun r : conn.Conn B E => r.state) frame6
      simpa using h
    have irs6 : c6.recv.irs = c5.recv.irs := by
      have h := congrArg (fun r : conn.Conn B E => r.recv.irs) frame6
      simpa using h
    rcases hgeometry with hnoKept | ⟨kept, position, textPosition, liftedStart, textStart,
      inOrder, hasText, cap⟩ | third
    · -- No retained FIN: the text stage takes the text in order and holds the rest.
      have noFinKept : keptPeerFin c = none := by
        exact (keptPeerFin_none_iff c).mpr (fun h => hnoKept (by
          unfold TcpLayerArrive.KeptFin
          exact ⟨h.2.1, h.2.2⟩))
      rw [noFinKept]
      intro x
      have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
        change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val)
        rw [h5recv, stageFin]
        exact hnoKept
      obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpost⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.text_open_accept lwB lwE (c := c5) (x := x)
          (sg := sg) (sl := sg)
          (by rw [h5st]; exact hest) (by rw [h5recv]; exact hrfin) hseg rfl rfl
          (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
            (by rw [← hseg.flags]; exact hsyn))
          (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
            (by rw [← hseg.flags]; exact hfin))
          hbytes hdata hsyn (Or.inl hfin)
          (by show rxVerd c arv.segment = .accept; exact hverd) rfl
          (by show rxRcvNxt c = _; rw [h5recv]; rfl)
          (by show rxRcvWnd c = _; rw [h5recv]; rfl) (List.append_nil _) env.peer_syn (hestAll x)
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact env.next_lo)
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact env.wnd_le)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 hbuf5 hearly5
          noKept hc6
      exact ⟨hrq, hrcv6, hbuf6, hearly6, fun _ => hpost,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hpost⟩
    · -- A retained FIN and in-order new text that stops before the FIN's run: the FIN stays
      -- pending and is queued with the held positions.
      have someFin : keptPeerFin c = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
        rw [keptPeerFin, ite_eq_left ⟨hrfin, kept.1, kept.2⟩]
      rw [someFin]
      intro x
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      have stops : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE
          c5 sg textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
        rw [h5recv, stageRing, stageRuns, stageFin]
        exact cap
      have mask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
        (hc5a hA) hc5b
      obtain ⟨u, ustage, -, -, ufin, -, -, fin6, cold6, urgent6, reports6, -, -, backing, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
          (by rw [h5st]; exact hest) mask (by rw [stageRing]; exact hwf)
          (by rw [stageRuns, h5recv, stageRing]; exact hrunsMin)
          (by rw [h5recv]; exact hrfin) keptC5 (by rw [h5recv]; exact hedge)
          (by rw [h5recv]; exact liftedStart) textStart (by rw [h5recv]; exact inOrder)
          (by rw [h5recv]; exact hasText) hfin0 hbytes hc6 (Or.inr stops)
      obtain ⟨held, heldIn, heldFin, -⟩ := stops
      obtain ⟨short, -, native, -, -⟩ := backing ⟨held, heldIn, heldFin⟩
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        have hbuf := hm.recv_buf_bytes hft hnss
        have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
          simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
        have hrcvd := hbuf.1
        obtain ⟨u', stage', -, -, -, -, -, -, consOn, consOff, signal, -, -⟩ :=
          TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
        obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans ustage)
        intro signaled
        rw [cold6] at signaled ⊢
        rw [irs6, h5recv]
        by_cases on : ((sg.flags &&& arrive.URG) != 0#u8) = true
        · rw [consOn on, h5recv, stageRing]
          omega
        · have off : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr on
          rw [consOff off, h5cons]
          rw [signal] at signaled
          simp only [off, Bool.false_and, Bool.false_or] at signaled
          rw [h5us] at signaled
          exact hbuf.2.2.1 signaled hrfin
      have textLiftedNat :
          textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val := by
        obtain ⟨actual, lifting, positionValue⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
        rw [liftedStart] at lifting
        obtain rfl := TcpLayerArrive.ok_inj lifting
        have start : position + 0#u64 = ok textPosition := by
          simpa only [hsyn0, bne_self_eq_false, TcpLayerTopDataGeneralPredictedSpec.from_false]
            using textStart
        rw [TcpLayerArrive.add_ok _ _ _ start, show (0#u64).val = 0 by rfl, Nat.add_zero]
        exact positionValue
      have nativeC : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE
          c c6 sg bytes textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes at native ⊢
        rw [h5recv, stageRing, stageRuns] at native
        exact native
      obtain ⟨queueOk, sync, buffer, early⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.pending_fin_receive_queue lwB lwE (bts := bts) env hm
          (history kept) hest hestP hseg hdata hsyn hfin hverd hrfin kept hroom textLiftedNat
          hrunsMin fin6 (by rw [stageFin] at short; exact short) nativeC
          (by rw [cold6, ufin, stageFin]) consumedAt (ce && ecnOn c) samp
      exact ⟨queueOk, sync, buffer, early, fun h => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_stage lwB ring5 bounded5 fresh5 ustage state6
          irs6 urgent6 cold6 reports6⟩
    · -- A retained FIN and a segment without text at RCV.NXT: the row stays as it is and the
      -- FIN is queued with the held positions.
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      obtain ⟨ustage, shape, efin, -⟩ := kept_fin_empty_text lwB h5recv (by rw [h5st]; exact hest)
        hle hedge hsyn0 hfin0 ring5 hrfin third hc6
      have n6 : c6.recv.next = c5.recv.next := by rw [shape]
      have e6 : c6.recv.edge = c5.recv.edge := by rw [shape]
      have f6 : c6.recv.fin = c5.recv.fin := by rw [shape]
      have ring6 : c6.recv_buffer = c5.recv_buffer := by rw [shape]
      have early6 : c6.early = c5.early := by rw [shape]
      have kept := third.1
      have someFin : keptPeerFin c = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
        rw [keptPeerFin, ite_eq_left ⟨hrfin, kept.1, kept.2⟩]
      rw [someFin, early6]
      intro x
      have empty : arv.segment.data = [] := by
        have zero : sg.text.val = 0 := by
          have noText := third.2
          change ¬ 0 < sg.text.val at noText
          omega
        exact List.eq_nil_of_length_eq_zero (by rw [← hseg.text]; exact zero)
      obtain ⟨accepted, noPositions⟩ := TcpLayerTopDataGeneralGoTextOpen.empty_accept_taken
        (now := c.now.val) (bts := bts) (ceHonored := ce && ecnOn c)
        (queue := boardSeqs (boardOf (lwE.view c5.early.rows) c5.early.len) ++
          [UInt32.ofNat c.recv_cold.early_fin.val])
        (sample := samp) (a := inc.agreed) (p := inc.proto) hverd empty hsyn hfin
      obtain ⟨queueOk, sync, early, -, buffer⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.retained_fin_queue_without_new_positions env hm hest
          (history kept) hrfin kept hruns h5recv stageRing stageRuns stageFin accepted hfin
          noPositions rfl
          (fun y => by
            show y ∈ _ ++ [_] ↔ _
            rw [stageRuns, List.mem_append, List.mem_singleton])
      -- The urgent step moved RCV.UP and the urgent bookkeeping only: the queue, the
      -- held text and the ring read as on `c5`; the consumed count is the arm's.
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        have hbuf := hm.recv_buf_bytes hft hnss
        have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
          simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
        have hrcvd := hbuf.1
        obtain ⟨u', stage', -, -, -, -, -, -, consOn, consOff, signal, -, -⟩ :=
          TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
        obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans ustage)
        intro signaled
        rw [irs6, h5recv]
        by_cases on : ((sg.flags &&& arrive.URG) != 0#u8) = true
        · rw [consOn on, h5recv, stageRing]
          omega
        · have off : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr on
          rw [consOff off, h5cons]
          rw [signal] at signaled
          simp only [off, Bool.false_and, Bool.false_or] at signaled
          rw [h5us] at signaled
          exact hbuf.2.2.1 signaled hrfin
      have congr6 := rx_sync_early_congr lwB lwE n6 e6 f6 irs6 efin ring6 early6 inc.agreed
        (inc.proto ++ [.received x])
      have buffer6 : RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length := by
        unfold RecvBufAt at buffer ⊢
        obtain ⟨b1, b2, -, b4⟩ := buffer
        refine ⟨by rw [ring6, stageRing]; exact b1, by rw [n6, f6, irs6, h5recv]; exact b2,
          fun signaled _ => consumedAt signaled, ?_⟩
        rw [ring6, stageRing]
        exact b4
      exact ⟨queueOk, congr6.1.mpr sync, buffer6, congr6.2.mpr early, fun h => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_stage lwB ring5 bounded5 fresh5 ustage state6
          irs6 rfl rfl rfl⟩
  intro x
  obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpost, hurgent⟩ := core
  refine ⟨?_, hrcv6, hbuf6, hearly6, hestAll x, hpost, hurgent, frame6, deferred6, geometry6, backed6⟩
  -- `RecvOk` of the decision.
  obtain ⟨ack, hack_l, hlo, hhi⟩ := go_ack_in_range lwB lwE env hgo
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; unfold seq.CYCLE at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [limit_eq'] at this; omega
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (sndState inc.agreed inc.proto).maxWnd
      arv.segment.header.ack = .process := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack]
    rw [ackAction_open _ _ _ _ hU env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) env.max_window_le hw]
    rw [← hackv]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlo, hhi⟩)
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inl hin))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack ce hce
    (fun h0 _ => hce_back h0) (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_tail

/-- The slice of `GoStep` on an ESTABLISHED row before the peer's FIN: a
segment without RST, SYN or FIN, with ACK, acceptable (`rxVerd` is
`.accept`), whose ACK check answered `Go`. The run's text stage
(`arrive_text` from the row `c5` the ACK, Timestamps and ECN steps left)
gives the decision `.process` with the out-of-order positions `c6` holds,
the CE mark taken when ECN is on and RTT sample `samp`; that decision meets
`RecvOk`, `c6` meets the receive-side clauses against the log with the
arrival appended, and the run ends in `c'` as `aogw_go_tail` reads it.
The case without a retained FIN of `go_slice_recv_tail`. -/
theorem go_slice_recv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    -- the segment's octets
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len)) samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      reply = .None ∧
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  obtain ⟨c5, c6, hc6, hkeep, hwindow, hx, hrep, hcl, hncl⟩ :=
    go_slice_recv_tail rb key net lwB lwE (Secret := Unit)
      (cfgOf := fun _ => tcpLocalConfigOf rb key) (secret := ()) (traceNet := net) (tolPpm := 0)
      env hm hwf hruns hroom hle hedge hrecv hseg hdisc hce hce_back hrst hsyn hack hgo hrun hsui
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (fun k => absurd k hnoKept) hfin hverd hbytes hdata samp hsamp
  have noFinKept : keptPeerFin c = none := by
    exact (keptPeerFin_none_iff c).mpr (fun h => hnoKept (by
      unfold TcpLayerArrive.KeptFin
      exact ⟨h.2.1, h.2.2⟩))
  rw [noFinKept] at hx
  simp only [Option.toList, List.append_nil] at hx
  refine ⟨c5, c6, hc6, hkeep, hwindow, ?_, hrep, hcl, hncl⟩
  intro x
  obtain ⟨r1, r2, r3, r4, r5, r6, -, -⟩ := hx
  exact ⟨r1, r2, r3, r4, r5, r6 hnoKept⟩


/-- The zero-window ACK on the ESTABLISHED slice before the peer's FIN (RFC
9293 section 3.10.7.4, first check: "If the RCV.WND is zero, no segments will
be acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs"): the verdict is `.outsideWindow` and the allowance holds (`hzw`, what
`ActionOk` forces on that verdict). The run skips `note_timestamp` and the CE
mark (RFC 3168 section 6.1.5: "the TCP data receiver SHOULD ignore the CE
codepoint on out-of-window packets"), so the decision is processed with the CE
mark not taken; `arrive_text` takes nothing
(`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window`), and the run ends in
the text stage's row with an ACK owed and `owes` raised
(`aogw_go_tail_shape`). The final row keeps the agreement the ACK check left and
its ECN state but for the CWR step (`tailEcn`). -/
theorem go_slice_recv_zero_window (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false)
    (hverd : rxVerd c arv.segment = .outsideWindow)
    (hzw : rxRcvWnd c = 0 ∧
      ((arv.segment.header.seq = rxRcvNxt c ∧
          (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
       (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process false q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process false
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len)) samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      reply = .None ∧
      c' = { c6 with incarnation.ack_owed := true, owes := true } ∧
      c'.agreed = c2.agreed ∧ c'.ecn = tailEcn c2 sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq'] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.outsideWindow`: no missing TSopt, no PAWS rejection, outside the window.
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hout : rxInWin c arv.segment = false := by
    cases h0 : rxInWin c arv.segment
    · rfl
    · simp [rxVerd, hmiss, hrej, h0] at hverd
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_false : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = false := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hout
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls _ hW _ hls => Or.inr ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hzw.1, hsyn, hzw.2⟩
  -- The run after the ACK check: no `note_timestamp`, no CE mark.
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, -, hc4b, -, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass
      hsyn' hack' hgo
  have hA : isAcc = false := hacc_false L W isAcc hL hW hacc
  have hc43 : c4 = c3 := hc4b (fun h => by rw [hA] at h; cases h)
  subst hc43
  have hc5 : c5 = { c4 with incarnation.ecn := tailEcn c4 sg } :=
    hc5b (fun h => by rw [hA] at h; cases h)
  obtain ⟨hkeep, hseen, hwin, hset, -, hagr5, hecn5⟩ :=
    go_stage_rx_untaken lwB lwE env hest hgo hc3 hc5
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- The text stage takes nothing.
  have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧ c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨c6', hc6', hpost, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg bytes
    (by rw [h5st]; exact Or.inl hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0 (by rw [stageRing]; exact hwf)
    (by rw [stageRuns, h5recv]; exact hruns) (by rw [stageRing, h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
    (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  have hcl6 : c6.state ≠ .Closed := by
    have hpost' := hpost
    dsimp only [ArriveTextOpenPost] at hpost'
    have hst6 : c6.state = .Established := by rw [hpost'.1]; exact h5st.trans hest
    rw [hst6]; intro hh; cases hh
  obtain ⟨hrep, hc'eq, -, -, hacked, -⟩ := htail hcl6
  obtain ⟨hao, hows⟩ := hacked hA
  have hc' : c' = { c6 with incarnation.ack_owed := true, owes := true } := by
    have h := hc'eq
    rw [hao, hows] at h
    exact h
  have hagr6 : c6.agreed = c5.agreed ∧ c6.ecn = c5.ecn := by
    have hpost' := hpost
    dsimp only [ArriveTextOpenPost] at hpost'
    rw [hpost'.1]; exact ⟨rfl, rfl⟩
  refine ⟨c5, c6, hc6, hkeep, ⟨hseen, hwin, hset⟩, ?_, hrep, hc',
    by rw [hc']; exact hagr6.1.trans hagr5, by rw [hc']; exact hagr6.2.trans hecn5⟩
  intro x
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h | h
    · exact h
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed (inc.proto ++ [.received x]) = true := by
    unfold established
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp env.peer_syn
    rw [TcpProtoSpec.Handshake.peerSyn_append hps, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hzero : c5.recv.edge.val = c5.recv.next.val := by
    have h := hzw.1
    unfold rxRcvWnd at h
    rw [h5recv]; omega
  obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ :=
    TcpLayerTopDataGeneralGoTextZero.text_open_zero_window lwB lwE (x := x) hpost
      (by rw [h5recv]; exact hrfin)
      (by show rxVerd c arv.segment ≠ .accept; rw [hverd]; intro hh; cases hh)
      (by show rxRcvNxt c = _; rw [h5recv]; rfl) rfl env.peer_syn
      (by rw [stageRuns, h5recv]; exact hruns) hzero hrcv5 hbuf5
  refine ⟨?_, hrcv6, hbuf6, hearly6, hestL, hpost⟩
  -- `RecvOk` of the decision.
  obtain ⟨ack, hack_l, hlo, hhi⟩ := go_ack_in_range lwB lwE env hgo
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; unfold seq.CYCLE at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [limit_eq'] at this; omega
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (sndState inc.agreed inc.proto).maxWnd
      arv.segment.header.ack = .process := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack]
    rw [ackAction_open _ _ _ _ hU env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) env.max_window_le hw]
    rw [← hackv]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlo, hhi⟩)
  have hzwx : x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      (x.seg.header.seq = x.d.rcvNxt ∨
        (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) := by
    refine ⟨hzw.1, hsyn, ?_⟩
    rcases hzw.2 with ⟨h0, -⟩ | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h0⟩
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inr hzwx))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack false
    (fun h0 => by cases h0) (fun _ h0 => by rw [hverd] at h0; cases h0)
    (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_zero_window

/-- **The urgent report against the log, for any text stage**
(`TcpLayerTopDataGeneralGoTextUrg.urgent_report_log`): `c` is matched,
connected, past SYN-SENT and before the peer's FIN, and the run's `note_urgent`
on `c` leaves `c6`'s remaining count at RCV.UP less the octets consumed
(`hrem`). It reads no text, FIN or verdict. -/
theorem go_urgent_report_log (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c6 : conn.Conn B E} {inc : Inc Msg}
    {sg : arrive.Seg} {x : Rx}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hph : phase inc.agreed inc.proto ≠ .synSent) (hrfin : c.recv.fin = false)
    (hseg : SegRel sg x.seg)
    (hest_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hrem : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg = true →
      c6.reports.urgent_remaining.val =
        max c.recv.urgent.val
          (TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)) -
          (c.recv.next.val - c.recv_buffer.len.val)) :
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sg
    let dl := (receivedStream (entries inc.log)).length
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧ n = uOff - dl) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff → dl < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - dl) := by
  have hfloor := hm.rx_urgent_floor hft hnss hrfin
  have hbuf := hm.recv_buf_bytes hft hnss
  have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
    simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
  have hfin : (peerFinSeq inc.agreed inc.proto).isNone = true := by
    obtain ⟨r, _, _, _, _, hp, _⟩ := hm.rcv_sync hft hnss
    rw [hrfin] at hp
    cases h : peerFinSeq inc.agreed inc.proto <;> simp_all
  exact TcpLayerTopDataGeneralGoTextUrg.urgent_report_log hseg hseg.urgent hph hest_after hfin
    hnxt hnext hbuf.1 (hm.rx_urgent_sync hft hnss hrfin) hfloor.1 hfloor.2 hrem

#print axioms go_urgent_report_log

/-- The urgent report from the actual text stage, carried through the final
writes to the ACK owed and `owes`, with the endpoint meaning of its exact remaining count: the
text stage runs on a row `c5` that keeps the old row `c`'s receive side,
urgent signal, reports and receive buffer, and that is not CLOSED (for
`arrive_text`, ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2); `c` is matched,
connected, past SYN-SENT and before the peer's FIN. -/
theorem go_text_urgent_open (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 c' : conn.Conn B E} {inc : Inc Msg}
    {sg sl : arrive.Seg} {x : Rx}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hph : phase inc.agreed inc.proto ≠ .synSent) (hrfin : c.recv.fin = false)
    (hrecv5 : c5.recv = c.recv)
    (hsig5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (hreports5 : c5.reports = c.reports) (hbuf5 : c5.recv_buffer = c.recv_buffer)
    (h5open : c5.state ≠ .Closed)
    (hpost : TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg)
    (hseg : SegRel sl x.seg) (hslq : sl.seq = sg.seq)
    (hslu : ((sl.flags &&& arrive.URG) != 0#u8) = ((sg.flags &&& arrive.URG) != 0#u8))
    (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hest_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (htail : c6.state ≠ .Closed →
      c'.recv = c6.recv ∧ c'.recv_cold.urgent_signaled = c6.recv_cold.urgent_signaled ∧
        c'.reports = c6.reports) :
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
    let dl := (receivedStream (entries inc.log)).length
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧ n = uOff - dl) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff → dl < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - dl) ∧
    (optUrg = none → c'.reports = c.reports ∧
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    (∀ n, optUrg = some n → UrgentSet c c' n) ∧
    RxUrgentAt c' inc.agreed (inc.proto ++ [.received x]) dl ∧
    c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
    (c'.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v → v ≤ dl) := by
  have hfloor := hm.rx_urgent_floor hft hnss hrfin
  have hbuf := hm.recv_buf_bytes hft hnss
  have hnext : c5.recv.next.val = c5.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
    rw [hrecv5]
    simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
  have hfin : (peerFinSeq inc.agreed inc.proto).isNone = true := by
    obtain ⟨r, _, _, _, _, hp, _⟩ := hm.rcv_sync hft hnss
    rw [hrfin] at hp
    cases h : peerFinSeq inc.agreed inc.proto <;> simp_all
  have hu := TcpLayerTopDataGeneralGoTextUrg.text_urgent_open hpost hseg hslq hslu hurgp hact
    hph hest_after hfin
    (by rw [hrecv5]; exact hnxt) hnext
    (by rw [hbuf5]; exact hbuf.1)
    (by unfold RxUrgentAt; rw [hrecv5, hsig5]; exact hm.rx_urgent_sync hft hnss hrfin)
    (by rw [hrecv5]; exact hfloor.1)
    (by rw [hsig5]; exact hfloor.2)
  obtain ⟨hur, hrem5, hsome, hnone, hlo, hsignal⟩ := hu
  -- The report against the log (`go_urgent_report_log`): `c5` keeps what `note_urgent` reads.
  have hnot5 : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c5 sg =
      TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg := by
    simp only [TcpLayerTopDataGeneralGoTextUrg.urgentNotify, hrecv5, hbuf5, hsig5]
  have hrep5eq : TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg =
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sg := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport
    rw [hnot5]
  -- The decoded segment's `sl` signals as the run's `sg` does.
  have hslp : sl.urgent.val = sg.urgent.val := hseg.urgent.symm.trans hurgp
  have hnotl := TcpLayerTopDataGeneralGoTextUrg.urgentNotify_congr c hslq hslp hslu
  have hrepl : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sl =
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c6 sg := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport
    rw [hnotl]
  have hrem : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sl = true →
      c6.reports.urgent_remaining.val =
        max c.recv.urgent.val
          (TcpLayerAcceptable.lifted c.recv.next.val ((sl.seq.val + sl.urgent.val) % 4294967296)) -
          (c.recv.next.val - c.recv_buffer.len.val) := by
    intro ht
    rw [hslq, hslp, hrem5 (hnot5.trans (hnotl.symm.trans ht)), hrecv5, hbuf5]
  obtain ⟨hok, hnew⟩ := go_urgent_report_log lwB lwE hm hft hnss hph hrfin hseg hest_after hnxt hrem
  have hstate6 : c6.state ≠ .Closed := by rw [hpost.1]; exact h5open
  have hfinal := htail hstate6
  dsimp only
  obtain ⟨hrecv', hsig', hrep'⟩ := hfinal
  refine ⟨(by rw [hrep5eq, ← hrepl]; exact hok), (by rw [hrep5eq, ← hrepl]; exact hnew),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hr : c'.reports = c.reports := hrep'.trans ((hnone hn).trans hreports5)
    exact ⟨hr, congrArg conn.Reports.pending hr, by unfold rowPendingReports; rw [hr]⟩
  · intro n hn
    obtain ⟨hr, hv⟩ := hsome n hn
    unfold UrgentSet
    rw [hrep', hr, hreports5]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hv⟩
  · unfold RxUrgentAt at hur ⊢
    rw [hrecv', hsig']; exact hur
  · rw [hrecv']; exact hlo
  · rw [hsig']; exact hsignal

#print axioms go_text_urgent_open

/-- `go_text_urgent_open` on the ESTABLISHED slice (`OpenEnv`, `StageKeep`). -/
theorem go_slice_text_urgent (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hrfin : c.recv.fin = false)
    (hk : StageKeep c c5) (hpost : TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg)
    (hseg : SegRel sg x.seg) (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hest_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (htail : c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      c' = { c6 with owes := c6.owes || tailOwes c6 u }) :
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
    let dl := (receivedStream (entries inc.log)).length
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧ n = uOff - dl) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff → dl < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - dl) ∧
    (optUrg = none → c'.reports = c.reports ∧
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    (∀ n, optUrg = some n → UrgentSet c c' n) ∧
    RxUrgentAt c' inc.agreed (inc.proto ++ [.received x]) dl ∧
    c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
    (c'.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v → v ≤ dl) :=
  go_text_urgent_open lwB lwE hm (by rcases hest with e | e | e <;> rw [e] <;> trivial) (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (by rw [env.phase]; intro h; cases h) hrfin hk.1 hk.2.1 hk.2.2.2.2.2.2.2.2.1
    hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hk.2.2.2.1]; rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    hpost hseg rfl rfl hurgp hact hest_after hnxt
    (fun h => by obtain ⟨u, -, hc'⟩ := htail h; subst hc'; exact ⟨rfl, rfl, rfl⟩)

#print axioms go_slice_text_urgent

/-- The row clauses of `ProcOut` with no urgent report, for the row `c'` the
slice's run leaves (`go_slice_recv`): a segment without URG leaves the
generation, the ends, the state (ESTABLISHED), the clock, the reports, the
deferred bit and the negative advice owed of `c` as they were. -/
theorem go_slice_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c5 c6 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {t : Nat}
    (hk : StageKeep c c5) (hest : c.state = .Established)
    (hpost : ArriveTextOpenPost lwB lwE c5 c6 sg bytes)
    (hurg : (Flags.ofNat sg.flags.val).urg = false)
    (hncl : c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      c' = { c6 with owes := c6.owes || tailOwes c6 u })
    (hnow : c.now.val ≤ t) :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.state = .Established ∧
    c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now.val ≤ t ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  obtain ⟨-, -, -, h5st, -, h5gen, h5ends, h5now, h5rep, h5def, h5adv, -⟩ := hk
  have hu0 : (sg.flags &&& arrive.URG) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_urg sg.flags) hurg
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, hnot, htake⟩ := hpost
  have hrep6 : c6.reports = c5.reports := hnot (by rw [hu0]; rfl)
  have hdef6 : (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    dsimp only [TakeTextBytesPost] at htake
    exact htake.2.2.2.2.2.2.2.2.2.1
  have hst6 : c6.state = .Established := by rw [heq]; exact h5st.trans hest
  have hgen6 : c6.generation = c5.generation := by rw [heq]
  have hends6 : c6.ends = c5.ends := by rw [heq]
  have hnow6 : c6.now = c5.now := by rw [heq]
  have hadv6 : c6.retrans.negative_advice_owed = c5.retrans.negative_advice_owed := by rw [heq]
  obtain ⟨u, -, rfl⟩ := hncl (by rw [hst6]; intro hh; cases hh)
  refine ⟨?_, ?_, hst6, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← h5gen]; exact hgen6
  · rw [← h5ends]; exact hends6
  · rw [hst6]; intro hh; cases hh
  · rw [hst6]; intro hh; cases hh
  · show c6.now.val ≤ t
    rw [hnow6, h5now]; exact hnow
  · rw [← h5def]; exact hdef6
  · show c6.reports.pending = _
    rw [hrep6, h5rep]
  · unfold rowPendingReports
    show _ = _
    simp only [hrep6, h5rep]
  · rw [← h5adv]; exact hadv6

end Slice

section SliceHost

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- `goStep_slice_recv` for every receive geometry the tail keeps ESTABLISHED
(`TailGeometry`): the decision's queue also holds a retained FIN
(`keptPeerFin`), whose history the log carries (`ValidTraceUntimed`), and
`ArriveTextOpenPost` holds when no FIN is retained. -/
theorem goStep_slice_recv_tail {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c).toList) samp;
        RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
        RcvSyncAt (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt (bufLaw laws) c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt (bufLaw laws) (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        (¬ TcpLayerArrive.KeptFin c → ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg ∧
        TextStageFrame (bufLaw laws) (runsLaw laws) c5 c6) ∧
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -, -, -, -, -,
    -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨c5, c6, h6, hk, hwindow, hx, -, hcl, hncl⟩ :=
    go_slice_recv_tail config.receive_bytes key net (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle (by have := hedge; omega) hrecv hseg hdisc hce hce_back
      hrst hsyn hack hgo hrun (hRows.syn_una_iss_sync at_ c hslot hft).2 hest hkf1 hrfin hgeometry
      history hfin hverd hbytes hdata samp hsamp
  exact ⟨c5, c6, h6, hk, hwindow, hx, hcl, hncl⟩

/-- The ESTABLISHED, accepted, pre-FIN slice of `GoStep`, from `GoStep`'s own
hypotheses on the host: the first half of its conclusion (`RecvOk` of the
processed decision, with the CE mark taken when ECN is on and the
out-of-order positions the text stage leaves), the text stage's receive-side
clauses, and the end of the run (`aogw_go_tail`). The slot's row facts come
from `RowsInv`; the branch is `hest`, `hrfin`, `hfin` and `hverd`; `hce_back`,
`hbytes` and `hdata` are what `Tcp.take` furnishes and `GoStep` does
not carry. -/
theorem goStep_slice_recv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
        RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
        RcvSyncAt (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt (bufLaw laws) c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt (bufLaw laws) (runsLaw laws) c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c6 sg bytes) ∧
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  obtain ⟨c5, c6, h6, hk, hwindow, hx, hcl, hncl⟩ :=
    goStep_slice_recv_tail (Secret := Unit) (cfgOf := fun _ => tcpLocalConfigOf config.receive_bytes key)
      (secret := ()) (traceNet := net) (tolPpm := 0) hRows hslot hmatch0 env hrecv hseg hdisc hce
      hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (fun k => absurd k hnoKept) hfin hverd
      hce_back hbytes hdata samp hsamp
  have noFinKept : keptPeerFin c = none :=
    (keptPeerFin_none_iff c).mpr (fun h => hnoKept (by
      unfold TcpLayerArrive.KeptFin
      exact ⟨h.2.1, h.2.2⟩))
  rw [noFinKept] at hx
  simp only [Option.toList, List.append_nil] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6', -, -⟩ := hx
  exact ⟨c5, c6, h6, hk, hwindow, ⟨h1, h2, h3, h4, h5, h6' hnoKept⟩, hcl, hncl⟩

end SliceHost

/-! ## The burst of the slice with SEG.ACK = SND.UNA: the endpoint log and the host's reading -/

section SliceTrace

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- SEG.ACK = SND.UNA is an ACK that does not advance SND.UNA. -/
theorem not_lt32_of_eq {u a : UInt32} (h : a = u) : lt32 u a = false := by
  rw [h]; exact TcpProtoSpec.SendStream.lt32_self u

/-- An ACK that does not advance SND.UNA (`lt32 SND.UNA SEG.ACK = false`: SEG.ACK = SND.UNA or
an old ACK below it) lifts to a position at or below SND.UNA. -/
theorem lift_le_una_of_not_lt32 {una ack : U64} {sg : arrive.Seg} {seg : Segment}
    (hsack : seg.header.ack = UInt32.ofNat sg.ack.val)
    (hnoadv : lt32 (UInt32.ofNat una.val) seg.header.ack = false)
    (hU : 4294967296 ≤ una.val) (hU2 : una.val < 2 ^ 62)
    (hlift : seq.lift_seq una sg.ack = ok ack) : ack.val ≤ una.val := by
  obtain ⟨ack', hack', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec una sg.ack hU2)
  rw [hlift] at hack'
  obtain rfl := TcpLayerArrive.ok_inj hack'
  rw [hackv]
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  rw [hsack, TcpLayerArrive.lt32_nat, decide_eq_false_iff_not] at hnoadv
  have ha : (UInt32.ofNat sg.ack.val).toNat = sg.ack.val % 4294967296 := by simp
  have hu : (UInt32.ofNat una.val).toNat = una.val % 4294967296 := by simp
  rw [ha, hu] at hnoadv
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  split <;> omega

/-- A processed arrival that does not advance SND.UNA (`lt32 SND.UNA SEG.ACK = false`: SEG.ACK
= SND.UNA, or an old ACK below it) leaves SND.UNA where it was. -/
theorem sndState_una_snoc_rx_at_una (a : Agreed) (p : List Event) (x : Rx)
    (hnoadv : lt32 (sndState a p).una x.seg.header.ack = false) :
    (sndState a (p ++ [.received x])).una = (sndState a p).una := by
  rw [TcpLayerTopDataUserHelpers.sndState_snoc]
  unfold sndStep
  simp only
  split
  · simp only [hnoadv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · split <;> rfl

/-- The receive history records a third duplicate ACK from the actual window
and flight fields. The reported loss position remains outstanding and the
wire flight agrees with the runtime flight even across a sequence wrap. -/
theorem third_duplicate_ack_history (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hflight : c.send.una.val < c.send.max.val)
    (hcount : c.congestion.duplicate_acks.val = 2)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val) :
    let tr := entries inc.log ++ [Entry.received x m]
    let st := sndState inc.agreed (proj tr)
    dupAcks inc.agreed tr = 3 ∧ st.una = UInt32.ofNat c.send.una.val ∧
      outstanding st st.una = true ∧
      flightSize inc.agreed (proj tr) = c.send.max.val - c.send.una.val := by
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val :=
      Nat.lt_of_le_of_lt env.iss_le_una hflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hwindow' := (hm.rx_ack_window_sync hft).symm
  simp only [hseen, ite_true, ← hwindow] at hwindow'
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)
  have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
    intro he
    rw [env.snd_una, env.snd_nxt] at he
    rw [he, UInt32.sub_self] at hdiff
    simp at hdiff
    omega
  have hack_una := huna.trans env.snd_una.symm
  have hdup : isDuplicateAck inc.agreed inc.proto x = true := by
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss
      (by unfold established at hest; exact ((Bool.and_eq_true _ _).mp hest).2) hsyn hfin]
    simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
    exact hne
  have hold_count : dupAcks inc.agreed (entries inc.log) = 2 := by
    have h := (hm.cong_sync hft hest).2.2.2.2.1 (by omega : c.congestion.duplicate_acks.val < 3)
    exact h.symm.trans hcount
  have huna' := sndState_una_snoc_rx_at_una inc.agreed inc.proto x (not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [huna', TcpProtoSpec.SendStream.lt32_self]
  have hs :
      (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true ∧
      (sndState inc.agreed (inc.proto ++ [.received x])).nxt = UInt32.ofNat c.send.max.val := by
    rw [TcpLayerTopDataUserHelpers.sndState_snoc]
    unfold sndStep
    simp only
    split
    · exact ⟨hiss, env.snd_nxt⟩
    · split <;> exact ⟨hiss, env.snd_nxt⟩
  have heq : proj (entries inc.log ++ [Entry.received x m]) =
      inc.proto ++ [.received x] := by
    exact TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TcpLayerTopDataProcSnd.dupAcks_snoc_rx]
    change (if acksNew inc.agreed inc.proto x then 0
      else if isDuplicateAck inc.agreed inc.proto x then
        dupAcks inc.agreed (entries inc.log) + 1
      else dupAcks inc.agreed (entries inc.log)) = _
    simp [hnew, hdup, hold_count]
  · rw [heq, huna', env.snd_una]
  · rw [heq]
    have he := huna'.trans env.snd_una
    rw [he]
    exact TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ hs.1 he hs.2 hflight env.flight_le
  · rw [heq]
    unfold flightSize
    simp only [hs.1, ite_true, hs.2, huna', env.snd_una]
    exact hdiff

#print axioms third_duplicate_ack_history


/-- A fresh duplicate-ACK loss starts outside an active episode and a
covered timeout. The previous episode's wire window selects the runtime
cap using the row's lifted sequence bounds. -/
theorem third_duplicate_ack_recovery_history (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hfast : c.congestion.recovery ≠ .Fast)
    (hcovered : c.congestion.recover.val < c.send.una.val - 1)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una) :
    let tr := entries inc.log ++ [Entry.received x m]
    rtoRecoveryPoint inc.agreed tr = none ∧
      (lossEpisode inc.agreed tr).1 = none ∧
      (∀ prev, (lossEpisode inc.agreed tr).2 = some prev →
        le32 prev.start (UInt32.ofNat c.send.una.val) = true →
        TcpLayerTopCloseArriveUnaSpec.PrevLossCap c = true) := by
  obtain ⟨_, _, _, _, _, hrec, _, _, hrto, _, _, hhistory⟩ := hm.cong_sync hft hest
  have hno_rto : rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_contra h
    have := hrto.1 h
    omega
  have hno_episode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep => exact (hfast (hrec.mpr (Or.inr (by rw [h]; rfl)))).elim
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [sndState_una_snoc_rx_at_una _ _ _ (not_lt32_of_eq hak), TcpProtoSpec.SendStream.lt32_self]
  have hsteady : lossEpisode inc.agreed (entries inc.log ++ [Entry.received x m]) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.lossEpisode_snoc_rx]
    change (match (lossEpisode inc.agreed (entries inc.log)).1 with
      | some _ => _
      | none => _) = _
    rw [hno_episode]
    cases hprev : (lossEpisode inc.agreed (entries inc.log)).2 with
    | none => rfl
    | some _ => simp only [show proj (entries inc.log) = inc.proto from rfl,
        hnew, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  dsimp only
  refine ⟨?_, by rw [hsteady, hno_episode], ?_⟩
  · rw [(TcpLayerTopDataProcRetransObs.retrans_obs_snoc_received _ _ _ _).2.2.2.2,
      hno_rto]
  · intro prev hprev hstart
    rw [hsteady] at hprev
    have hp := hhistory.1
    unfold rowPreviousLoss at hp
    rw [hprev] at hp
    obtain ⟨hnonzero, hstartEq, _, _, hlt0, _, hspan, -⟩ := hp
    have hlt := hlt0 hno_episode
    have hle : c.send_cold.prev_loss_start.val ≤ c.send.una.val := by
      by_contra h
      have hfalse := TcpLayerTopDataProcPos.le32_ofNat_false (Nat.lt_of_not_ge h)
        (Nat.le_of_lt hspan)
      rw [hstartEq, hstart] at hfalse
      cases hfalse
    simp [TcpLayerTopCloseArriveUnaSpec.PrevLossCap, hnonzero, hle, hlt]

#print axioms third_duplicate_ack_recovery_history


/-- An urgent report is part of the arrival reaction and leaves the loss
trigger's sender observations unchanged. -/
theorem urgent_report_loss_prefix (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (urgent : Option Nat) :
    let tr' := tr ++ TcpLayerTopDataProcBurst.optEntry urgent (fun n => Entry.report t (.urgent n))
    proj tr' = proj tr ∧
      dupAcks a tr' = dupAcks a tr ∧
      lossEpisode a tr' = lossEpisode a tr ∧
      rtoRecoveryPoint a tr' = rtoRecoveryPoint a tr ∧
      congestionNow tr' = congestionNow tr ∧
      cubicOn tr' = cubicOn tr := by
  cases urgent with
  | none => simp [TcpLayerTopDataProcBurst.optEntry]
  | some n =>
    simp only [TcpLayerTopDataProcBurst.optEntry]
    refine ⟨TcpLayerTopDataRfc.proj_snoc_none tr _ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dupAcks
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · unfold lossEpisode
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · simp [congestionNow]
    · simp [cubicOn, lastCall]

#print axioms urgent_report_loss_prefix


/-- The processed third duplicate ACK justifies a loss trigger after its
potential urgent report. The threshold calculation uses the actual flight. -/
theorem third_duplicate_ack_loss_trigger (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hflight : c.send.una.val < c.send.max.val)
    (hcount : c.congestion.duplicate_acks.val = 2)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val)
    (hfast : c.congestion.recovery ≠ .Fast)
    (hcovered : c.congestion.recover.val < c.send.una.val - 1) :
    let y := UInt32.ofNat c.send.una.val
    let tr := entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    let st := sndState inc.agreed (proj tr)
    outstanding st y = true ∧
      (3 ≤ dupAcks inc.agreed tr ∧ y = st.una) ∧
      rtoRecoveryPoint inc.agreed tr = none ∧
      (lossEpisode inc.agreed tr).1 = none ∧
      flightSize inc.agreed (proj tr) = c.send.max.val - c.send.una.val ∧
      (∀ prev, (lossEpisode inc.agreed tr).2 = some prev →
        le32 prev.start y = true → TcpLayerTopCloseArriveUnaSpec.PrevLossCap c = true) := by
  let rxLog := entries inc.log ++ [Entry.received x m]
  have ⟨hc, hu, ho, hf⟩ := third_duplicate_ack_history lwB lwE (m := m)
    env hm hft hest hflight hcount hact hack hsyn hfin hempty huna hseen hwindow
  have ⟨hrto, hloss, hprev⟩ := third_duplicate_ack_recovery_history lwB lwE (m := m)
    hm hft hest hfast hcovered (huna.trans env.snd_una.symm)
  have ⟨hp, hd, he, hr, _, _⟩ := urgent_report_loss_prefix inc.agreed rxLog x.t optUrg
  rw [show entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        rxLog ++ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by
          simp [rxLog, List.append_assoc]]
  dsimp only
  rw [hp, hd, he, hr, hrto, hloss, hf, hc]
  exact ⟨by simpa only [hu] using ho, ⟨by decide, hu.symm⟩, rfl, rfl, rfl, hprev⟩

#print axioms third_duplicate_ack_loss_trigger


/-- The third duplicate ACK passes the RFC 6582 section 3.2 entry test when
the row covers `recover`. NewReno's recovery end lies at or above SND.UNA
only while the row's `recover` does not yet cover it. -/
theorem third_duplicate_enters_fast (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hflight : c.send.una.val < c.send.max.val)
    (hcount : c.congestion.duplicate_acks.val = 2)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val)
    (hfast : c.congestion.recovery ≠ .Fast)
    (hcovered : c.congestion.recover.val < c.send.una.val - 1)
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1) :
    entersFastRecovery inc.agreed (entries inc.log) x = true := by
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val :=
      Nat.lt_of_le_of_lt env.iss_le_una hflight
    rw [(hm.snd_sync hft hlt).1]; rfl
  have hwindow' := (hm.rx_ack_window_sync hft).symm
  simp only [hseen, ite_true, ← hwindow] at hwindow'
  have hdiff : (UInt32.ofNat c.send.max.val - UInt32.ofNat c.send.una.val).toNat =
      c.send.max.val - c.send.una.val :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
      (by have := env.flight_le; omega)
  have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
    intro he
    rw [env.snd_una, env.snd_nxt] at he
    rw [he, UInt32.sub_self] at hdiff
    simp at hdiff
    omega
  have hack_una := huna.trans env.snd_una.symm
  have hdup : isDuplicateAck inc.agreed inc.proto x = true := by
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss
      (by unfold established at hest; exact ((Bool.and_eq_true _ _).mp hest).2) hsyn hfin]
    simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
    exact hne
  obtain ⟨_, _, _, _, hcount_sync, hrec, _⟩ := hm.cong_sync hft hest
  have hold_count : dupAcks inc.agreed (entries inc.log) = 2 :=
    (hcount_sync (by omega : c.congestion.duplicate_acks.val < 3)).symm.trans hcount
  have hno_episode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep => exact (hfast (hrec.mpr (Or.inr (by rw [h]; rfl)))).elim
  have hno_end : newRenoRecoveryEnd inc.agreed (entries inc.log) = none := by
    cases h : newRenoRecoveryEnd inc.agreed (entries inc.log) with
    | none => rfl
    | some e =>
      have := hnewreno e h
      omega
  unfold entersFastRecovery
  rw [show proj (entries inc.log) = inc.proto from rfl, hdup, hold_count, hno_episode, hno_end]
  rfl

#print axioms third_duplicate_enters_fast


open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec in
/-- The actual successful ACK check exposes the prepared row and the duplicate
outcome when the ACK advances no bytes. -/
theorem go_slice_duplicate_ack_outcome (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c after : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs) (established : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c seg)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (unadvanced : ack.val ≤ c.send.una.val) :
    ∃ (mw : U64) (before : conn.Conn B E),
      mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
      (do
        let initial := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
        let (prepared, _) ← if (sack_len > 0#u8) &&
            (match c.agreed.sack with | .Off => false | .On => true) then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initial sack sack_len
              ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
            ok (next, found)
          else ok (initial, false)
        if (match c.agreed.ecn with | .Off => false | .On => true) &&
            ((seg.flags &&& arrive.ECE) != 0#u8) then
          arrive.Conn.handle_ece iR iM eR eM prepared
          else ok prepared) = ok before ∧
      before.send.una = c.send.una ∧ before.send.max = c.send.max ∧ before.send.iss = c.send.iss ∧
      before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
      before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧ EceAckFrame c.congestion before.congestion ∧
      AckDuplicateOutcome before after seg ack
        ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, row, selected, actualLift, outside, _, _, _, _, _, _, _, _, _⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE c seg sack sack_len
      env.state env.cold env.send_buf env.sacked env.iss_lo
      (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [lifted] at actualLift
  have sameAck := TcpLayerArrive.ok_inj actualLift
  subst actual
  rw [run] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step row
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  exact (TcpLayerTopDataGeneralGoTakesText.takesText_ack_same lwB lwE env established run hkf1
    lifted inRange (Nat.not_lt_of_ge unadvanced)).2

#print axioms go_slice_duplicate_ack_outcome

/-- A report and a loss notification keep the sender's segment size cap:
neither is an event, a user call or a receive. -/
theorem smssCap_snoc_report {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) (r : Report) :
    smssCap lcfg net a (tr ++ [.report t r]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.report t r]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.report t r]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.report t r]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

theorem smssCap_snoc_lossDetected {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    smssCap lcfg net a (tr ++ [.lossDetected t y]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.lossDetected t y]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.lossDetected t y]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.lossDetected t y]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

#print axioms smssCap_snoc_report
#print axioms smssCap_snoc_lossDetected

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in
/-- Compose the actual ACK writer's fresh loss outcome with endpoint history.
ECE's intermediate congestion can only decrease, so the final cap also
holds relative to the last recorded congestion. -/
theorem go_slice_third_duplicate_loss (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c before after : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    {seg : arrive.Seg} {ack : U64} {ece reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (hest : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hempty : x.seg.data.isEmpty = true)
    (huna : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hseen : c.has_rx_ack_window = true)
    (hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val)
    (hbefore_una : before.send.una = c.send.una)
    (hbefore_max : before.send.max = c.send.max)
    (hbefore_send : before.send_cold =
      { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent })
    (hbefore_alg : before.settings.algorithm = c.settings.algorithm)
    (hframe : EceAckFrame c.congestion before.congestion)
    (hdup : (((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true)
    (hguard : DuplicateFirstGuard before seg.window)
    (hout : AckDuplicateOutcome before after seg ack ece)
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1)
    (hlimited : limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val)
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    let tr := entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
      after.congestion.mss.val⟩
    let rest := Entry.lossDetected x.t (UInt32.ofNat c.send.una.val) ::
      TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd reduced x.t
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed tr inc.start.isReopened →
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed tr inc.start.isReopened →
    (∀ y ∈ tr, y.time ≤ x.t) →
    ended (proj tr) = false →
    awaitingRstClose (proj tr) = false →
    pendingAbort inc.agreed (proj tr) = false →
    (lastAck inc.agreed (proj tr) = true → ourFinAcked inc.agreed (proj tr) = false) →
    timeWait inc.agreed (proj tr) = false →
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (tr ++ rest) inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (tr ++ rest) inc.start.isReopened := by
  dsimp only
  intro htr hnp htime hend hrst hab hla htw
  have hbl : before.send_cold.limited_sent = c.send_cold.limited_sent := by rw [hbefore_send]
  have hbps : before.send_cold.prev_loss_start = c.send_cold.prev_loss_start := by
    rw [hbefore_send]
  have hbpe : before.send_cold.prev_loss_end = c.send_cold.prev_loss_end := by
    rw [hbefore_send]
  obtain ⟨hmss0, hrecover, hrecovery, hcount, hcw, hss, -⟩ := hframe
  have hguards := hguard
  obtain ⟨_, _, hnotfast, htwo, hcovered⟩ := hguards
  rw [hrecovery] at hnotfast
  rw [hcount] at htwo
  rw [hrecover, hbefore_una] at hcovered
  have hflight : c.send.una.val < c.send.max.val := by
    have h := hdup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : before.send.una.val < before.send.max.val := h.1.2
    simpa only [hbefore_una, hbefore_max] using hlt
  obtain ⟨hol, hthree, hnor, hpnone, hflightLog, hprev⟩ :=
    third_duplicate_ack_loss_trigger lwB lwE (m := m) (optUrg := optUrg) env hm hft hest
      hflight htwo hact hack hsyn hfin hempty huna hseen hwindow hnotfast hcovered
  have henters := third_duplicate_enters_fast lwB lwE env hm hft hest
    hflight htwo hact hack hsyn hfin hempty huna hseen hwindow hnotfast hcovered hnewreno
  have hnew : acksNew inc.agreed (proj (entries inc.log)) x = false := by
    show acksNew inc.agreed inc.proto x = false
    unfold acksNew
    rw [sndState_una_snoc_rx_at_una _ _ _ (not_lt32_of_eq (huna.trans env.snd_una.symm)),
      TcpProtoSpec.SendStream.lt32_self]
  obtain ⟨hfr, hls⟩ :=
    TcpLayerTopDataProcBurst.duplicate_loss_observations inc.agreed (entries inc.log) x m optUrg hnew
  have hfr' : fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      x.t (UInt32.ofNat c.send.una.val) = true := by
    rw [← env.snd_una]
    exact hfr.trans henters
  obtain ⟨_, _, _, _, _, _, hmss1, hthreshold, hpostFast0, _⟩ := hout.2.2.2.1 hdup hguard
  have hsmss : after.congestion.mss = c.congestion.mss := hmss1.trans hmss0
  have ⟨pc, hpc, hpcw, hpss, hpsm⟩ := (hm.cong_sync hft hest).1
  have ⟨_, _, _, _, hpCong, hpAlg⟩ :=
    urgent_report_loss_prefix inc.agreed (entries inc.log ++ [Entry.received x m]) x.t optUrg
  have hsplit : entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
      (entries inc.log ++ [Entry.received x m]) ++
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) := by
    simp [List.append_assoc]
  have hprevCong : congestionNow (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) = some pc := by
    rw [hsplit, hpCong, TcpLayerTopDataProcSnd.congestionNow_snoc_rx, hpc]
  have hctxAlg : cubicOn (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
        isCubic before.settings.algorithm := by
    rw [hsplit, hpAlg, (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsyn hm.not_ended).2.1,
      hm.settings_sync.2.1, hbefore_alg]
    cases c.settings.algorithm <;> rfl
  have hthrNative := hthreshold
  rw [← hctxAlg, hbefore_una, hbefore_max, hbl, ← hflightLog, ← hmss1] at hthrNative
  have hthreshold' := hthrNative.trans
    (TcpLayerTopDataProcBurst.loss_threshold_flight_mono _ _ (Nat.sub_le _ _))
  have hthrLimited := hthrNative.trans
    (TcpLayerTopDataProcBurst.loss_threshold_flight_mono _ _
      (show flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) -
            c.send_cold.limited_sent.val ≤
          flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) -
            limitedSent inc.agreed (entries inc.log ++ Entry.received x m ::
              TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
        by rw [hls]; omega))
  have hlossOk : (sackAgreed (proj (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) = true ∧
      ((3 ≤ dupAcks inc.agreed (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) ∧
        UInt32.ofNat c.send.una.val = (sndState inc.agreed (proj (entries inc.log ++
          Entry.received x m :: TcpLayerTopDataProcBurst.optEntry optUrg
            (fun n => Entry.report x.t (.urgent n))))).una) ∨
        sackIsLost inc.agreed (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
          (UInt32.ofNat c.send.una.val) = true)) ∨
      (sackAgreed (proj (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))) = false ∧
        fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
          x.t (UInt32.ofNat c.send.una.val) = true) := by
    cases hs : sackAgreed (proj (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))))
    · exact Or.inr ⟨rfl, hfr'⟩
    · exact Or.inl ⟨rfl, Or.inl hthree⟩
  refine TcpLayerTopDataProcBurst.loss_detected_burst_ok (optCong := some _)
    (emitCwndRed := reduced) htr hnp htime hend hrst hab hla htw
    ⟨hol, hlossOk.elim Or.inl (fun h => Or.inr (Or.inl h)), fun _ => hnor⟩ ?_
    (fun _ => ⟨_, rfl, hthreshold'⟩) ?_
  · intro v hv
    cases hv
    refine ⟨⟨pc, hprevCong, ?_⟩, ?_⟩
    · simp only [hfr', ↓reduceIte]
      have hpostFast : after.congestion.cwnd.val ≤
          after.congestion.ssthresh.val + 3 * after.congestion.mss.val := by
        rw [hmss1]; exact hpostFast0
      exact ⟨hthrLimited, hpostFast⟩
    · have hcapEq : smssCap (tcpLocalConfigOf rb key) net inc.agreed
          ((entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log ++ [Entry.received x m]) := by
        rw [smssCap_snoc_lossDetected]
        cases optUrg with
        | none => rfl
        | some n =>
          rw [show entries inc.log ++ Entry.received x m ::
              TcpLayerTopDataProcBurst.optEntry (some n) (fun n => Entry.report x.t (.urgent n)) =
              (entries inc.log ++ [Entry.received x m]) ++ [Entry.report x.t (.urgent n)] by simp,
            smssCap_snoc_report]
      have hcnLoss : congestionNow ((entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)]) =
          congestionNow (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) := by
        unfold congestionNow; simp
      refine ⟨?_, fun pc' hpc' => Or.inl ?_⟩
      · show after.congestion.mss.val ≤ _
        rw [hcapEq, hsmss]; exact hsmssCap
      · rw [hcnLoss, hprevCong] at hpc'
        obtain rfl := Option.some.inj hpc'
        show after.congestion.mss.val ≤ pc.smss
        rw [hpsm]
        exact Nat.le_of_eq (congrArg (·.val) hsmss)
  · dsimp only
    intro hp
    rcases hp with hactive | ⟨_, prev, hprev_eq, hstart, _⟩
    · simp [hpnone] at hactive
    have hcap : PrevLossCap before = true := by
      simpa only [PrevLossCap, hbefore_una, hbps, hbpe] using hprev prev hprev_eq hstart
    obtain ⟨hcw1, hss1, hlim⟩ := hout.2.2.2.2 hdup hguard hcap
    have hbcw : before.incarnation.congestion.cwnd.val = before.congestion.cwnd.val := rfl
    have hbss : before.incarnation.congestion.ssthresh.val = before.congestion.ssthresh.val := rfl
    refine ⟨_, pc, rfl, hprevCong, ?_, ?_, ?_, hthreshold'⟩
    · rw [hpcw]
      change after.congestion.cwnd.val < c.congestion.cwnd.val ∨
        c.congestion.cwnd.val ≤ after.congestion.mss.val
      omega
    · rw [hpss]
      change after.congestion.ssthresh.val < c.congestion.ssthresh.val ∨
        c.congestion.ssthresh.val ≤ 2 * after.congestion.mss.val
      omega
    · rw [hctxAlg, hpcw]
      cases hAlg : isCubic before.settings.algorithm
      · simp only [hAlg, Bool.false_eq_true, ↓reduceIte] at hlim ⊢
        exact hlim.trans (max_le_max_right _ (Nat.div_le_div_right hcw))
      · simpa only [hAlg, ↓reduceIte] using hlim

#print axioms go_slice_third_duplicate_loss


open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec in
/-- The ACK writer clears Karn on a fresh loss. Every original send in the
extended history has that loss entry after it. -/
theorem go_slice_third_duplicate_karn {before after : conn.Conn B E}
    {seg : arrive.Seg} {ack : U64} {ece reduced : Bool}
    {tr : List (Entry Msg)} (t : Nat)
    (hdup : (((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true)
    (hguard : DuplicateFirstGuard before seg.window)
    (hout : AckDuplicateOutcome before after seg ack ece) :
    after.karn.active = false ∧
      let y := UInt32.ofNat before.send.una.val
      let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
        after.congestion.mss.val⟩
      let tr' := tr ++ (Entry.lossDetected t y ::
        TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion t) ++
        TcpLayerTopDataProcBurst.optCwnd reduced t)
      ∀ i sx m, tr'[i]? = some (.sent sx m) →
        ∃ k, i < k ∧ k < tr'.length ∧ tr'[k]? = some (.lossDetected t y) := by
  refine ⟨(hout.2.2.2.1 hdup hguard).2.1, ?_⟩
  dsimp only
  let y := UInt32.ofNat before.send.una.val
  let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
    after.congestion.mss.val⟩
  let rest : List (Entry Msg) := Entry.lossDetected t y ::
    TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion t) ++
    TcpLayerTopDataProcBurst.optCwnd reduced t
  intro i sx m hi
  change (tr ++ rest)[i]? = some (.sent sx m) at hi
  have hlt : i < tr.length := by
    by_contra h
    rw [List.getElem?_append_right (Nat.le_of_not_gt h)] at hi
    have hmem := List.mem_of_getElem? hi
    cases reduced <;>
      simp [rest, TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] at hmem
  change ∃ k, i < k ∧ k < (tr ++ rest).length ∧ (tr ++ rest)[k]? = some (.lossDetected t y)
  refine ⟨tr.length, hlt, ?_, ?_⟩
  · simp [rest]
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

#print axioms go_slice_third_duplicate_karn


open TcpLayerTopDataProcText in
/-- The acknowledged row's Karn marker survives the remaining writes on
the established, pre-FIN receive path. -/
theorem go_slice_karn_writeback (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) {c c2 c3 c4 c5 c6 row : conn.Conn B E}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {bytes : Slice U8}
    (env : OpenEnv lwB lwE c a p rs) (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with incarnation.ecn := tailEcn c4 sg })
    (hpost : ArriveTextOpenPost lwB lwE c5 c6 sg bytes)
    (htail : c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      row = { c6 with owes := c6.owes || tailOwes c6 u }) :
    row.karn = c2.karn := by
  obtain ⟨hk, _, _, _, hstage⟩ := go_stage_rx_with_karn lwB lwE env (Or.inl hest) hgo (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 hc4a hc4b hc5a hc5b
  have hstate : c6.state = .Established := by rw [hpost.1]; exact hk.2.2.2.1.trans hest
  obtain ⟨_, _, heq⟩ := htail (by rw [hstate]; intro h; cases h)
  rw [heq]
  change c6.karn = c2.karn
  rw [hpost.1]
  exact hstage

#print axioms go_slice_karn_writeback


open TcpLayerTopDataGeneralGoAckObs in
private theorem reaction_not_sent {e : Entry Msg} (reaction : ReactEntry e) (sent : Tx)
    (more : SendMore) : e ≠ .sent sent more := by
  intro selected
  rcases reaction with ⟨_, _, same⟩ | ⟨_, _, same⟩ | ⟨_, _, same⟩ |
    ⟨_, same⟩ | ⟨_, _, same⟩ <;> rw [same] at selected <;> cases selected

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
private theorem karn_reaction_append (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {es : List (Entry Msg)} (reaction : ∀ e ∈ es, ReactEntry e)
    (prior : Fld.karn_sync.holds lwB lwE l nm row inc) :
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc es) := by
  induction es generalizing inc with
  | nil =>
    simpa only [procInc, List.map_nil, List.append_nil] using prior
  | cons e es ih =>
    have frame : FieldKept .karn_sync nm l l inc (Inc.appendOwn inc [.entry e]) :=
      karn_kept_snoc (fun sent more selected =>
        (reaction_not_sent (reaction e List.mem_cons_self) sent more selected).elim)
    have next := frame B E iR iM eR eM lwB lwE row prior
    have result := ih (inc := Inc.appendOwn inc [.entry e])
      (fun elt inTail => reaction elt (List.mem_cons_of_mem _ inTail)) next
    simpa only [procInc, Inc.appendOwn, List.map_cons, List.append_assoc,
      List.singleton_append] using result

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopDataGeneralGoLog
  TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
/-- When an advancing ACK keeps a Karn marker or starts with none, its
shifted send range keeps the Karn history field across the receive and reaction. -/
theorem advancing_ack_karn_received (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c after row : conn.Conn B E} {l l' : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {ack : U64}
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (four : HasFourTuple c.state)
    (native : AckAdvancingKarn c after ack) (marker : row.karn = after.karn)
    (una : row.send.una.val = ack.val) (advancing : c.send.una.val ≤ ack.val)
    (maxSeq : row.send.max = c.send.max) (stamps : row.agreed.stamps = c.agreed.stamps)
    (inactive : row.agreed.stamps = .Off → row.karn.active = false → c.karn.active = false)
    {es : List (Entry Msg)} (reaction : ∀ e ∈ es, ReactEntry e) :
    Fld.karn_sync.holds lwB lwE l' nm row (procInc inc (.received x m :: es)) := by
  have before : Fld.karn_sync.holds lwB lwE l nm row inc := by
    dsimp only [Fld.holds]
    intro _
    obtain ⟨activeBefore, inactiveBefore⟩ := matched.karn_sync four
    constructor
    · intro active
      have ⟨wasActive, beyond, _⟩ := native.2.2 (by rw [← marker]; exact active)
      obtain ⟨_, upper, i, sent, more, index, entry, time, stream, once, occupies⟩ :=
        activeBefore wasActive
      have seqEq : row.karn.seq = c.karn.seq := by rw [marker, native.1]
      have timeEq : row.karn.sent_at = c.karn.sent_at := by rw [marker, native.2.1]
      rw [una, seqEq, timeEq, maxSeq]
      exact ⟨beyond, upper, i, sent, more, index, entry, time, stream, once, occupies⟩
    · intro ts stopped i sent more index entry stream once y lower upper occupies
      exact inactiveBefore (stamps ▸ ts) (inactive ts stopped) i sent more index entry stream once y
        (by rw [una] at lower; exact advancing.trans lower)
        (by rw [maxSeq] at upper; exact upper) occupies
  have kept : FieldKept .karn_sync nm l l' inc (procInc inc [.received x m]) :=
    rxQuiet_karn (nm := nm) (l := l) (l' := l') (inc := inc) (x := x) (m := m)
  have received := kept B E iR iM eR eM lwB lwE row before
  have result := karn_reaction_append lwB lwE reaction received
  simpa only [procInc, List.map_cons, List.map_nil, List.nil_append, List.append_assoc,
    List.singleton_append] using result

#print axioms advancing_ack_karn_received

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
/-- A recorded RTT sample follows every original send when the reaction clears
the Karn marker. -/
theorem karn_cleared_by_rtt_reaction (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {row : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (cleared : row.karn.active = false)
    (reaction : ∀ e ∈ es, ReactEntry e)
    {j t delay : Nat} (sample : es[j]? = some (.rtt t delay)) :
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc (.received x m :: es)) := by
  dsimp only [Fld.holds]
  intro _
  constructor
  · rw [cleared]
    intro active
    cases active
  · rw [procInc_entries, ← List.singleton_append, ← List.append_assoc]
    intro _ _ i sent more _ entry _ _ _ _ _ _
    let prefixLog := entries inc.log ++ [Entry.received x m]
    have sendBefore : i < prefixLog.length := by
      by_contra late
      have outside : prefixLog.length ≤ i := Nat.le_of_not_gt late
      change (prefixLog ++ es)[i]? = _ at entry
      rw [List.getElem?_append_right outside] at entry
      exact reaction_not_sent (reaction (.sent sent more) (List.mem_of_getElem? entry))
        sent more rfl
    let point := prefixLog.length + j
    have pointGe : prefixLog.length ≤ point := Nat.le_add_right _ _
    have pointEntry : (prefixLog ++ es)[point]? = some (.rtt t delay) := by
      rw [List.getElem?_append_right pointGe, Nat.add_sub_cancel_left]
      exact sample
    have pointBound := (List.getElem?_eq_some_iff.mp pointEntry).1
    exact Or.inl ⟨point, t, delay, Nat.lt_of_lt_of_le sendBefore pointGe, pointBound, pointEntry⟩

#print axioms karn_cleared_by_rtt_reaction

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec
  TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in
/-- The fresh loss and final row frame establish Karn's matched-row field
for the receive log, including an optional urgent report. -/
theorem go_slice_third_duplicate_karn_field (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {before after row : conn.Conn B E} {l : List (CallsEv Msg)} {nm : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {urgent : Option Nat}
    {seg : arrive.Seg} {ack : U64} {ece reduced : Bool}
    (hdup : (((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true)
    (hguard : DuplicateFirstGuard before seg.window)
    (hout : AckDuplicateOutcome before after seg ack ece)
    (hrow : row.karn = after.karn) :
    let ur : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry urgent (fun n => Entry.report x.t (.urgent n))
    let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
      after.congestion.mss.val⟩
    let rest := Entry.lossDetected x.t (UInt32.ofNat before.send.una.val) ::
      TcpLayerTopDataProcBurst.optEntry (some cv) (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd reduced x.t
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc ((Entry.received x m :: ur) ++ rest)) := by
  let ur : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry urgent (fun n => Entry.report x.t (.urgent n))
  have ⟨hclear, hwitness⟩ :=
    go_slice_third_duplicate_karn (tr := entries inc.log ++ Entry.received x m :: ur)
      (reduced := reduced) x.t hdup hguard hout
  have hclear' : row.karn.active = false := by rw [hrow, hclear]
  dsimp only [Fld.holds]
  intro _
  constructor
  · intro h
    rw [hclear'] at h
    cases h
  · rw [TcpLayerTopDataGeneralGoLog.procInc_entries, ← List.append_assoc]
    intro _ _ i sx more _ hsent _ _ _ _ _ _
    obtain ⟨k, hik, hlen, hk⟩ := hwitness i sx more hsent
    exact Or.inr ⟨k, .lossDetected x.t _, hik, hlen, hk, trivial⟩

#print axioms go_slice_third_duplicate_karn_field

/-- On an open row, no position the log calls outstanding lies below SND.UNA. -/
theorem not_lt32_una_of_outstanding (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (y : UInt32)
    (hout : outstanding (sndState a p) y = true) : lt32 y (sndState a p).una = false := by
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat (sndState a p)
    c.send.una.val c.send.max.val y env.snd_una env.snd_nxt env.una_le_max
    (by have := env.flight_le; omega) hout
  rw [env.snd_una, TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have := env.flight_le
  simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]
  intro h0
  omega

private theorem entry_time_le_proj {tr : List (Entry Msg)} {t : Nat}
    (ht : ∀ e ∈ tr, e.time ≤ t) : ∀ ev ∈ proj tr, ev.time ≤ t :=
  TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht

/-- The actual receive and optional urgent report satisfy the endpoint rules
when the arrival acknowledges no new octet. The urgent evidence identifies
the report queued by the receive stage. -/
theorem go_slice_trace_urgent (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hiu : c.send.iss.val < c.send.una.val)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) inc.start.isReopened := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true :=
    (hm.agreed_sync hft hnss).2.2.2.2.2 hestL
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hm.state_sync hft).2.2.1
    rcases hest with e | e | e <;> rw [e] at h <;> exact h
  have hV := TcpLayerTopDataProcRecvOk.validTraceUntimed_snoc_process_open htr.2.2.2.2.1
    hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hnla env.time_wait hports rfl
    (fun last hl => entry_time_le_proj htime last (List.mem_of_getLast? hl)) hsyn hsettled hrecv
  have huna := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadv
  have hnoy : ∀ y, outstanding (sndState inc.agreed inc.proto) y = true →
      lt32 y (sndState inc.agreed (inc.proto ++ [Event.received x])).una = true → False := by
    intro y hout hlt
    rw [huna, not_lt32_una_of_outstanding lwB lwE env y hout] at hlt
    cases hlt
  have hburst := TcpLayerTopDataProcBurst.proc_rx_react_burst_ok (optRtt := none) (optUrg := optUrg)
    (optCong := none) (emitCwndRed := false) htr hm.no_pending_obl hact hsyn
    (fun h => by
      have impossible : timeWait inc.agreed inc.proto = true := h
      rw [env.time_wait] at impossible
      cases impossible)
    hchallenge hm.not_ended htime hV
    hlocal hret hm.no_abort_call
    (fun h => by
      have h2 : phase inc.agreed inc.proto = .start := h
      rw [env.phase] at h2; cases h2)
    (fun _ _ _ _ _ _ ⟨y, _, hout, hlt⟩ => (hnoy y hout hlt).elim)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩ => (hnoy y hout hlt).elim)
    (fun _ h => by cases h) hurg_ok (fun _ h => by cases h) (fun h => by cases h)
    hurg_new ?_ (fun _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩ => (hnoy y hout hlt).elim)
  · simpa [TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] using hburst
  · intro h
    unfold repairs at h
    have han : acksNew inc.agreed inc.proto x = false := by
      unfold acksNew; rw [huna]; exact TcpProtoSpec.SendStream.lt32_self _
    split at h
    · simp only [Bool.and_eq_true] at h
      exact absurd h.2 (by rw [show proj (entries inc.log) = inc.proto from rfl, han]; decide)
    · cases h

/-- The endpoint log of the slice's record after the arrival, when SEG.ACK
does not advance SND.UNA (SEG.ACK = SND.UNA or an old ACK: no octet newly acknowledged, so no RTT sample, congestion step or
loss reaction is owed) and the segment carries no URG: the record's last log
with `.received x m` appended meets the untimed endpoint rules and has no
pending endpoint obligation. The decision's `RecvOk` is `go_slice_recv`'s;
`hports`, `hlocal` and `hret` are what the take path furnishes about the
arrival's ports, the local address and IP options. -/
theorem go_slice_trace (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg : x.seg.header.flags.urg = false)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened := by
  have h := go_slice_trace_urgent (optUrg := none) rb key net lwB lwE env hm (Or.inl hest) hiu htr
    hrecv hact hsyn hchallenge (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hnoadv hports htime hlocal hret
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_trace_urgent

/-- The host reads the receive and the same optional urgent report whose
endpoint evidence justifies the reaction burst. -/
theorem go_slice_reads_urgent (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)) :
    let rest : List (CallsEv Msg) := match optUrg with
      | none => []
      | some n => [.queueReport nm x.t (.urgent n)]
    let es : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: rest))
      (Function.update cs nm
        (init ++ [TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened := by
  dsimp only
  let rest : List (CallsEv Msg) := match optUrg with
    | none => []
    | some n => [.queueReport nm x.t (.urgent n)]
  let es : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_slice_trace_urgent rb key net lwB lwE env hm (Or.inl hest) hiu htr hrecv hact hsyn hchallenge hurg_ok hurg_new hnoadv
    hports htime hlocal hret
  have hes : ∀ e ∈ es, TcpLayerTopDataGeneralGoReads.ReactEntry e ∧ e.time = x.t := by
    cases optUrg with
    | none => simp [es]
    | some n =>
      intro e he
      simp only [es, TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
      subst e
      exact ⟨Or.inr (Or.inl ⟨x.t, .urgent n, rfl⟩), rfl⟩
  have hrest : toHostLog rest =
      es.map fun e => HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
    cases optUrg <;>
      simp [rest, es, toHostLog,
        TcpLayerTopDataGeneralGoReads.reactTag]
  have h := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst (rest := rest) (es := es) hR
    hm.in_names hcs hm.not_ended (by rw [env.phase]; intro hh; cases hh) htimeH hact
    hes hrest hfits hdispatch
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact htr'.1)
  refine ⟨?_, htr'.2⟩
  cases optUrg <;> simpa only [rest, es] using h

/-- `ProcOut.reads` for the slice with SEG.ACK at or below SND.UNA and no URG: the
host still reads its events after `procEv nm inc.pair x m` with no
reaction, the record's last log becoming `procInc inc [.received x m]`.
`hnet` ties the decision's network to the record's pair, `hfits` and
`hdispatch` are the take path's demultiplexing of the arrival to this TCB,
and `htimeH` bounds the host log's times by the arrival's. -/
theorem go_slice_reads (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg : x.seg.header.flags.urg = false)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)) :
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ [procEv nm inc.pair x m]))
      (Function.update cs nm (init ++ [TcpLayerTopDataGeneralGoLog.procInc inc [Entry.received x m]])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [Entry.received x m]) inc.start.isReopened := by
  have h := go_slice_reads_urgent (optUrg := none) rb key net lwB lwE hR hcs env hm hest hiu
    hnet hrecv hact hsyn hchallenge (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hnoadv hports htimeH hlocal hret hfits hdispatch
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_reads_urgent

end SliceTrace

/-! ## `GoStep`'s conclusion on the slice, but for `ProcRowOk` and the ACK deadlines -/

section SliceOut

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- The actual receive stages and final row determine the optional urgent
report in both the host log and the endpoint log. This composes the existing
receive certificate with its text report and host-reading certificates. -/
theorem goStep_slice_urgent_reads {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair)) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n));
      let rest : List (CallsEv Msg) := match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)];
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l') (Function.update cs (slotRecordId at_ c) (init ++ [inc'])) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (optUrg = none → c'.reports = c.reports ∧
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c c' n) ∧
      RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) ∧
      ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c6 sg bytes ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.early = c6.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- `SND.ISS < SND.UNA` on an ESTABLISHED row.
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  obtain ⟨hurg_ok, hurg_new, hnone, hsome, hur, hlo, hsignal⟩ :=
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) hrfin hk
      (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hx.2.2.2.2.2) hseg hurgp rfl (phase_synchronized_of_established hx.2.2.2.2.1) rfl hncl
  obtain ⟨hreads, hnp⟩ := go_slice_reads_urgent config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) hR hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn
    (by constructor <;> intro suppressed <;> cases suppressed) hurg_ok hurg_new (by rw [env.snd_una]; exact hnoadv)
    (hports _) htimeH hlocal hret hfits hdispatch
  refine ⟨hrecvx, ?_, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2, hncl⟩
  · cases optUrg <;> simpa only [es, rest] using hreads
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp

#print axioms goStep_slice_urgent_reads

/-- `GoStep`'s conclusion on the ESTABLISHED, accepted, pre-FIN slice whose
segment carries no URG and whose SEG.ACK is SND.UNA (no octet newly
acknowledged): the processed decision meets `RecvOk`, and the run's row `c'`
with the record's new last log `procInc inc [.received x m]` (no reaction,
no report) meets every clause of `ProcOut` but two, which it takes: the
per-slot clauses of the row (`ProcRowOk`) and the record's ACK deadlines
(`acks`). The branch is `hest`, `hrfin`, `hfin`, `hverd`, `hurg` and `hak`;
`hce_back`, `hbytes`, `hdata`, `hnet`, `hports`, `hlocal`, `hret`,
`hfits` and `hdispatch` are what `Tcp.take` furnishes and `GoStep` does not
carry. -/
theorem goStep_slice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair)) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (((tcpHostForm config.receive_bytes key).Recoverable l t →
        AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
          ∀ idx r, inc'.proto[idx]? = some (.received r) →
            needsAck inc'.agreed (inc'.proto.take idx) r = true →
            r.t + ackDelayMs ≤ t →
            (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
              tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
            AckDeferredBelow l' (slotRecordId at_ c) r) →
      ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.early = c6.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x inc' t l'
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- `SND.ISS < SND.UNA` on an ESTABLISHED row.
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hseg.flags]; exact hurg
  obtain ⟨hgen, hends, hst', hncl', hnls, hnow', hdef, hrep, hadv⟩ :=
    go_slice_row (bufLaw laws) (runsLaw laws) (t := t) hk hest hx.2.2.2.2.2 hurg' hncl (by rw [hnow])
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hreads, hnp⟩ := go_slice_reads config.receive_bytes key net (bufLaw laws) (runsLaw laws) hR
    hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn
    (by constructor <;> intro suppressed <;> cases suppressed) hurg
    (by rw [env.snd_una]; exact hnoadv) (hports _) htimeH hlocal hret
    hfits hdispatch
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened := by
    rw [show inc' = procInc inc [Entry.received x m] from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp
  refine ⟨hrecvx, hnp', fun hacks hok est => ?_⟩
  refine
    { time := hxt
      rest_internal := fun e he => by cases he
      rest_reports := fun e he => by cases he
      rest_urgent := fun n hn => by cases hn
      reads := hreads
      carried := rfl
      syns := ?_
      acks := hacks
      gen := hgen
      ends := hends
      not_closed := hncl'
      not_listen := hnls
      now_le := hnow'
      deferred := hdef
      reports_none := fun _ => hrep
      reports_some := fun n hn => by cases hn
      advice := hadv
      ok := hok
      agreed := fun _ => rfl
      burst := burst_of_procInc inc x m (es := []) (fun _ he => nomatch he)
      rto_est := est }
  have hp : inc'.proto = inc.proto ++ [.received x] := by
    rw [show inc' = procInc inc (Entry.received x m :: []) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    simp [proj]
  rw [hp]
  exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
    (fun e he => by
      rw [List.mem_singleton] at he; subst he
      exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩)
    (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

end SliceOut

/-! ## The ACK deadlines of the slice's record -/

section SliceAcks

/-- The ACK deadlines of a record's log after one arrival `x` at the call's
clock `t`, in `ProcOut.acks`'s form: the log before meets
`AckDeadlinesOkCalls` (`hack0`) and every owed ACK of it whose deadline has
passed at `t` was sent before its deadline or deferred by the layer below
(`hfresh`); the new arrival's own deadline is still ahead (`x.t = t`). -/
theorem ackDeadlines_snoc_rx_at_t
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p : List Event} {x : Rx} {t : Nat}
    (hack0 : AckDeadlinesOkCalls l nm a p)
    (hfresh : ∀ idx r, p[idx]? = some (.received r) → needsAck a (p.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (p.take idx) r tx = true) ∨
      AckDeferredBelow l nm r)
    (hxt : x.t = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [Event.received x]) ∧
    ∀ idx r, (p ++ [Event.received x])[idx]? = some (.received r) →
      needsAck a ((p ++ [Event.received x]).take idx) r = true → r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (p ++ [Event.received x]).length ∧
        (p ++ [Event.received x])[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((p ++ [Event.received x]).take idx) r tx = true) ∨
      AckDeferredBelow (l ++ es) nm r := by
  have htake_lt : ∀ i, i < p.length → (p ++ [Event.received x]).take i = p.take i := fun i hi => by
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hlast : ∀ i r, (p ++ [Event.received x])[i]? = some (.received r) → p.length ≤ i → r = x := by
    intro i r hi hle
    rw [List.getElem?_append_right hle] at hi
    rcases hk : i - p.length with _ | k
    · rw [hk] at hi; simp at hi; exact hi.symm
    · rw [hk] at hi; simp at hi
  refine ⟨?_, ?_⟩
  · intro i j r hij hri hna ⟨ej, hej, hge⟩
    have hjlen : j < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
    have hi_lt : i < p.length := by omega
    rw [List.getElem?_append_left hi_lt] at hri
    rw [htake_lt i hi_lt] at hna ⊢
    by_cases hj_lt : j < p.length
    · rw [List.getElem?_append_left hj_lt] at hej
      rcases hack0 i j r hij hri hna ⟨ej, hej, hge⟩ with ⟨k, tx, hik, hkj, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hkp,
          hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · have hj_eq : j = p.length := by omega
      subst hj_eq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hej
      simp at hej
      subst hej
      have hge' : r.t + ackDelayMs ≤ t := by rw [← hxt]; exact hge
      rcases hfresh i r hri hna hge' with ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hk_lt, by rw [List.getElem?_append_left hk_lt]; exact hkp,
          hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
  · intro idx r hri hna hle
    by_cases hi_lt : idx < p.length
    · rw [List.getElem?_append_left hi_lt] at hri
      rw [htake_lt idx hi_lt] at hna ⊢
      rcases hfresh idx r hri hna hle with ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, by simp; omega, by rw [List.getElem?_append_left hk_lt]; exact hkp,
          hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · have hrx := hlast idx r hri (by omega)
      subst hrx
      have : ackDelayMs > 0 := by decide
      omega

/-- The ACK deadline certificate for the receive and its native optional
urgent report. The report adds no protocol event or transmission credit. -/
theorem go_slice_acks_urgent {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let es : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    let rest : List (CallsEv Msg) := match optUrg with
      | none => []
      | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)]
    let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)
    let l' := l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ c) inc.pair x m :: rest
    (tcpHostForm config.receive_bytes key).Recoverable l t →
      AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow l' (slotRecordId at_ c) r := by
  intro t es rest inc' l' hrec
  have ht : s.clock.val ≤ t := by
    rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨hdl, -, -⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
    hrel.clock_inv hR hRows ht hrec
  have hp : inc'.proto = inc.proto ++ [Event.received x] := by
    rw [show inc' = TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    cases optUrg <;> simp [es, proj, Entry.event?]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hres := ackDeadlines_snoc_rx_at_t (es := TcpLayerTopDataGeneralProcEvs.procEv
      (slotRecordId at_ c) inc.pair x m :: rest) (hdl _ hmatch0.in_names inc hmem) (hfresh hrec) hxt
  show AckDeadlinesOkCalls l' (slotRecordId at_ c) inc.agreed inc'.proto ∧ _
  rw [hp]
  exact hres

/-- `ProcOut.acks` for the slice's arrival with no reaction, from
`Recoverable` before the step (which gives `AckDeadlinesOkCalls` of the
record's log) and the strict historic timing premise `hfresh` of the record's
log before the arrival: every owed ACK whose deadline has passed at the
call's clock was sent before its deadline. The new arrival is at the call's
clock, so its own deadline is still ahead. -/
theorem go_slice_acks {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let inc' := TcpLayerTopDataGeneralGoLog.procInc inc [Entry.received x m]
    let l' := l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ c) inc.pair x m]
    (tcpHostForm config.receive_bytes key).Recoverable l t →
      AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow l' (slotRecordId at_ c) r := by
  have h := go_slice_acks_urgent (m := m) (optUrg := none) hrel hR hRows hcs_nm hmatch0 hxt hfresh
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_acks_urgent

end SliceAcks

section SliceUrgentOut

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- The actual optional urgent report satisfies the host's processed-row
contract once the ordinary post-row invariant is established. -/
theorem goStep_slice_urgent {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n));
      let rest : List (CallsEv Msg) := match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)];
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  obtain ⟨c5, c6, h6, hk, hearly, hread⟩ := goStep_slice_urgent_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hnoKept hfin hverd hurgp hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, htail⟩ := hread
  have hst6 : c6.state = .Established := by rw [hpost.1]; exact hk.2.2.2.1.trans hest
  obtain ⟨u, _, hfinal⟩ := htail (by rw [hst6]; intro h; cases h)
  have gen : c'.generation = c.generation := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.1
  have ends : c'.ends = c.ends := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.1
  have state : c'.state = .Established := by rw [hfinal]; exact hst6
  have clk : c'.now = c.now := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.1
  have adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
    rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.2.2.2.1
  have defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have takepost := hpost.2.2.2.2.2.2.2
    dsimp only [TakeTextBytesPost] at takepost
    have postmask := takepost.2.2.2.2.2.2.2.2.2.1
    rw [hfinal]
    exact postmask.trans hk.2.2.2.2.2.2.2.2.2.1
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have proto : inc'.proto = inc.proto ++ [.received x] := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    have erased : ∀ o : Option Nat, proj (TcpLayerTopDataProcBurst.optEntry o
        (fun n => Entry.report (Message := Msg) x.t (.urgent n))) = [] := by
      intro o; cases o <;> rfl
    rw [erased, List.append_nil]
  refine ⟨hrecvx, hnp, fun hok est => ?_⟩
  refine
    { time := hnow
      rest_internal := ?_
      rest_reports := ?_
      rest_urgent := ?_
      reads := hreads
      carried := rfl
      syns := ?_
      acks := by
        have ha := go_slice_acks_urgent (x := x) (m := m) (optUrg := optUrg)
          hrel hR hRows hcs_nm hmatch0 hnow hfresh
        cases hopt : optUrg <;> simpa only [es, rest, inc', hopt] using ha
      gen := gen
      ends := ends
      not_closed := by rw [state]; intro h; cases h
      not_listen := by rw [state]; intro h; cases h
      now_le := by rw [clk]; exact Nat.le_of_eq hnow
      deferred := defbit
      reports_none := fun hn => (hnone hn).2
      reports_some := hsome
      advice := adv
      ok := hok
      agreed := fun _ => rfl
      burst := burst_of_procInc inc x m (reactEntry_optUrgent optUrg x.t)
      rto_est := est }
  · intro e he
    cases hopt : optUrg with
    | none => simp [rest, hopt] at he
    | some n =>
      simp only [rest, hopt, List.mem_singleton] at he
      subst e
      exact Or.inr (Or.inl ⟨.urgent n, rfl⟩)
  · intro e he r hr
    cases hopt : optUrg with
    | none => simp [rest, hopt] at he
    | some n =>
      simp only [rest, hopt, List.mem_singleton] at he
      subst e
      cases he
      exact ⟨n, rfl, rfl⟩
  · intro n hn
    cases hopt : optUrg with
    | none => rw [hopt] at hn; cases hn
    | some k =>
      rw [hopt] at hn
      obtain rfl := Option.some.inj hn
      simp [rest, hopt]
  · rw [proto]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e he => by
        rw [List.mem_singleton] at he; subst he
        exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩)
      (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

#print axioms goStep_slice_urgent

end SliceUrgentOut


section SliceFresh

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

/-- `goStep_slice` with the ACK deadlines discharged by `go_slice_acks`
from the strict historic timing premise `hfresh` of the record's log before
the arrival: the slice's run meets `ProcOut` given the row's `ProcRowOk`. -/
theorem goStep_slice_fresh {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  obtain ⟨c5, c6, h6, hk, he, hx⟩ := goStep_slice hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hurg hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp hports hfits hdispatch
  refine ⟨c5, c6, h6, hk, he, ?_⟩
  intro x inc' t l'
  exact ⟨hx.1, hx.2.1,
    fun hok est => hx.2.2 (go_slice_acks hrel hR hRows hcs_nm hmatch0 hnow hfresh) hok est⟩

end SliceFresh

/-! ## The slice with the ports and the dispatch proved -/

/-- The ports of a record's last log with one more arrival `x` whose ports
are the pair's (`hfits`): every segment of the log is for the pair
(`hostReads_entries_ports_localAddr`), so `ConnectionPortsOk` holds. -/
theorem connectionPortsOk_snoc_rx {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg} {x : Rx}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hnm : nm ∈ names (toHostLog l)) (hmem : inc ∈ cs nm)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port) :
    ConnectionPortsOk (inc.proto ++ [.received x]) := by
  have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hnm inc hmem
  obtain ⟨net', -, -, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  unfold ConnectionPortsOk; dsimp only
  have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
    intro q hq
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
    rcases List.mem_append.mp he with he | he
    · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
      cases en with
      | sent s n =>
        simp [Entry.event?] at hev; subst hev
        simp only [Option.some.injEq] at hfe
        have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
      | received r m0 =>
        simp [Entry.event?] at hev; subst hev
        simp only [Option.some.injEq] at hfe
        have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
      | wire w =>
        simp [Entry.event?] at hev; subst hev
        have hsh := htr0.1 (.wire w) hen
        cases w <;> simp at hsh hfe
      | user _ uc =>
        cases uc <;> simp [Entry.event?] at hev
        subst hev; simp at hfe
      | _ => simp [Entry.event?] at hev
    · simp only [List.mem_singleton] at he; subst he
      simp only [Option.some.injEq] at hfe
      rw [← hfe, hfits.1, hfits.2]
  intro a ha b hb; rw [hall a ha, hall b hb]

section SliceTake

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

/-- `goStep_slice_fresh` with the ports of the extended log
(`connectionPortsOk_snoc_rx`, from the arrival's ports `hfits`) and the
dispatch of the arrival to the row's TCB (`targetsRow_dispatch_tcb`) proved
from the invariant. -/
theorem goStep_slice_take {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hingress : Lookup.discardsIngress arv = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]) :=
    fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hfits.1, hfits.2.1⟩
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hact (by rw [hest]; trivial) arv hingress
  exact goStep_slice_fresh hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hnoKept hfin hverd hurg hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp (fun q => hports q) hfits hdispatch hfresh

end SliceTake

section TextTsFrame

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The Timestamps receive state the text stage keeps: when TS.Recent was
recorded, TS.Recent itself and Last.ACK.sent (RFC 7323 section 4.3). -/
private abbrev tsKeep (c : conn.Conn B E) :=
  (c.recv_cold.ts_recent_at, c.ts_recent, c.last_ack_sent)

private theorem refresh_ts_at {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  exact ⟨rfl, rfl⟩

private theorem arm_idle_ts_at {c c' : conn.Conn B E} (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem note_urgent_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      have h2 := refresh_ts_at iR iM eR eM h
      exact ⟨h2.1, h2.2⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem write_uncovered_ts_at {c c' : conn.Conn B E} {pos : U64} {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem record_sack_recent_ts_at {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem hold_early_ts_at {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  iterate 2 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨rfl, rfl⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_ts_at iR iM eR eM hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        have h2 := refresh_ts_at iR iM eR eM h
        exact ⟨h2.1.trans (by rw [h1.1]), h2.2.trans (by rw [h1.2])⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_ts_at iR iM eR eM hc1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨incarnation, recoveryExit, settings, owes, changed, now, bound, reset, generation, reports,
          reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have fields : (incarnation.recv_cold.ts_recent_at, incarnation.ts_recent,
          incarnation.last_ack_sent) = tsKeep c1 ∧ reopen = c1.reopen := by
        split at hadded
        · obtain ⟨evicted, hevicted, hadded⟩ := bind_ok_inv hadded
          obtain ⟨⟨_, _⟩, -, hadded⟩ := bind_ok_inv hadded
          simp only [uncurry_apply_pair] at hadded
          unfold arrive.Conn.evict_highest_run at hevicted
          iterate 3 (obtain ⟨_, -, hevicted⟩ := bind_ok_inv hevicted)
          split at hevicted <;> cases ok_inj hevicted <;> cases ok_inj hadded <;> exact ⟨rfl, rfl⟩
        · cases ok_inj hadded
          exact ⟨rfl, rfl⟩
      cases added with
      | none =>
        rw [← ok_inj h]
        exact ⟨fields.1.trans h1.1, fields.2.trans h1.2⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_ts_at iR iM eR eM hc2
        have h3 := refresh_ts_at iR iM eR eM h
        exact ⟨h3.1.trans (h2.1.trans (fields.1.trans h1.1)),
          h3.2.trans (h2.2.trans (fields.2.trans h1.2))⟩

private theorem text_taken_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.text_taken at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · unfold arrive.Conn.text_taken_delayed at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        unfold conn.Conn.set_ack at h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← ok_inj h]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem arrive_fin_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c ∧
      c'.reopen.from_tw = c.reopen.from_tw := by
  have hetw : ∀ (x y : conn.Conn B E) (t : U64), conn.Conn.enter_time_wait iR iM eR eM x t = ok y →
      tsKeep y = tsKeep x ∧ y.reopen.from_tw = x.reopen.from_tw := by
    intro x y t hx
    unfold conn.Conn.enter_time_wait at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    simp only [lift, bind_ok] at hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    obtain ⟨_, -, hx⟩ := bind_ok_inv hx
    rw [← ok_inj hx]; exact ⟨rfl, rfl⟩
  unfold arrive.Conn.arrive_fin at h
  split at h
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := hetw _ c1 _ hc1
      rw [← ok_inj h]; exact h1
    · rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc1
    rw [hm] at h
    cases hst : c.state <;> simp only [hst] at h
    all_goals first
      | (rw [← ok_inj h]; exact ⟨rfl, rfl⟩)
      | (have h1 := hetw _ c' _ h; exact h1)
      | (obtain ⟨_, -, h⟩ := bind_ok_inv h
         split at h
         · have h1 := arm_idle_ts_at iR iM eR eM h; exact ⟨h1.1, by rw [h1.2]⟩
         · rw [← ok_inj h]; exact ⟨rfl, rfl⟩)
      | (obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
         simp only [uncurry_apply_pair] at h
         split at h
         · have h1 := hetw _ c' _ h; exact h1
         · obtain ⟨_, -, h⟩ := bind_ok_inv h
           split at h
           · have h1 := arm_idle_ts_at iR iM eR eM h; exact ⟨h1.1, by rw [h1.2]⟩
           · rw [← ok_inj h]; exact ⟨rfl, rfl⟩)

private theorem join_early_held_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') :
    tsKeep c' = tsKeep c := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_inv h
  have previous : tsKeep row = tsKeep c := by
    split at hrow
    · simp only [lift, bind_ok] at hrow
      iterate 2 (obtain ⟨_, -, hrow⟩ := bind_ok_inv hrow)
      exact (refresh_ts_at iR iM eR eM hrow).1
    · rw [← ok_inj hrow]
  split at h
  · exact (arrive_fin_ts_at iR iM eR eM h).1.trans previous
  · rw [← ok_inj h]; exact previous

private theorem take_text_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    tsKeep c' = tsKeep c := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_ts_at iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact h1.1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : tsKeep c1 = tsKeep c := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_ts_at iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : tsKeep c3 = tsKeep c2 := by
            split at hc3
            · rw [← ok_inj hc3]
            · have joined := join_early_held_ts_at iR iM eR eM hc3
              exact joined
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact h3.trans h2.1
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_ts_at iR iM eR eM hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact h2.1.trans h1


private theorem arrive_text_tsKeep {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    (c'.state = .TimeWait ∨ c'.state = .Closed) ∨ tsKeep c' = tsKeep c := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : tsKeep c1 = tsKeep c := by
    split at hc1
    · exact (note_urgent_ts_at iR iM eR eM hc1).1
    · rw [← ok_inj hc1]
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : tsKeep c2 = tsKeep c1 := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_ts_at iR iM eR eM hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : tsKeep c3 = tsKeep c2 := by
    split at hc3
    · split at hc3
      · exact (arrive_fin_ts_at iR iM eR eM hc3).1
      · rw [← ok_inj hc3]
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with eq | ⟨_, _, eq, _, _⟩ |
          ⟨_, _, -, eq, _⟩ <;> rw [eq]
      · rw [← ok_inj hc3]
  split at h
  · unfold arrive.Conn.reset at h
    obtain ⟨⟨state, synReceived⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, bind_ok] at h
    split at h
    · rename_i restoring
      simp only [Bool.and_eq_true] at restoring
      obtain ⟨saved, selected⟩ := Option.isSome_iff_exists.mp restoring.2
      have restored := TcpLayerTier1.restore_time_wait_at_state iR iM eR eM
        { c3 with incarnation.state := state } c' c3.now saved selected h
      left
      change c'.incarnation.state = .TimeWait ∨ c'.incarnation.state = .Closed
      rw [restored]
      unfold TcpLayerTier1.restoredTimeWaitState
      split <;> simp
    · right
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
      have h4 : tsKeep c4 = tsKeep c3 := by
        split at hc4
        · obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨listening, hListen, hc4⟩ := bind_ok_inv hc4
          have hListenTs : tsKeep listening = tsKeep c3 := by
            unfold arrive.Conn.listen_again at hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            obtain ⟨_, -, hListen⟩ := bind_ok_inv hListen
            simp only [lift, bind_ok] at hListen
            rw [← ok_inj hListen]
          split at hc4
          · simp only [lift, bind_ok] at hc4
            rw [← ok_inj hc4]
            exact hListenTs
          · rw [← ok_inj hc4]
            exact hListenTs
        · obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨c_cl, hc_cl, hc4⟩ := bind_ok_inv hc4
          have hcl : tsKeep c_cl = tsKeep c3 := by
            unfold arrive.Conn.close_row at hc_cl
            obtain ⟨_, -, hc_cl⟩ := bind_ok_inv hc_cl
            simp only [lift, bind_ok] at hc_cl
            obtain ⟨⟨_, _⟩, -, hc_cl⟩ := bind_ok_inv hc_cl
            rw [← ok_inj hc_cl]
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          rw [← ok_inj hc4]; exact hcl
      obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
      have h5 := refresh_ts_at iR iM eR eM hc5
      rw [← ok_inj h]
      exact h5.1.trans (h4.trans (h3.trans (h2.trans h1)))
  · right; rw [← ok_inj h]; exact h3.trans (h2.trans h1)

/-- `arrive_text` keeps the Timestamps receive state (when TS.Recent was
recorded, TS.Recent and Last.ACK.sent) on a row that remains open.
A reset of a reopened connection restores the saved timestamps and leaves
the row in TIME-WAIT or closes it if the saved deadline expired. -/
theorem arrive_text_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    (c'.state = .TimeWait ∨ c'.state = .Closed) ∨
      (c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      c'.ts_recent = c.ts_recent ∧ c'.last_ack_sent = c.last_ack_sent) := by
  rcases arrive_text_tsKeep iR iM eR eM h with h' | h'
  · exact Or.inl h'
  · have hp := Prod.mk.inj h'
    have hq := Prod.mk.inj hp.2
    exact Or.inr ⟨hp.1, hq.1, hq.2⟩

end TextTsFrame

section SliceTs

open TcpProtoSpec
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

variable {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- On an acceptable segment (with `las ≤ next` and `next + w - las ≤ 2^30`),
`lift_seq next seg.seq ≤ last_ack_sent` is `le32 seg.header.seq las`, the
comparison RFC 7323 section 4.3 makes (as
`TcpLayerTopCloseArriveTwSpec.lift_seq_le_lastAckSent_iff_le32`, whose module
is outside this one's imports). -/
theorem lift_le_lastAckSent_iff_le32 {seg : Segment} {next las pos : U64} {sg_seq : U32} {w : Nat}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hW : w ≤ 1073741824) (hL : seg.segLen ≤ 65537)
    (hLas1 : las.val ≤ next.val) (hLas2 : next.val + w - las.val ≤ 1073741824)
    (hAcc : acceptable (UInt32.ofNat next.val) w seg = true)
    (hseq : seg.header.seq.toNat = sg_seq.val)
    (hlift : seq.lift_seq next sg_seq = ok pos) :
    decide (pos.val ≤ las.val) = le32 seg.header.seq (UInt32.ofNat las.val) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨l', hl', hlv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hlayer := TcpLayerAcceptable.layerOk_eq next.val w sg_seq.val seg.segLen
    hB hsg_lt hW (by omega) seg hseq rfl
  rw [hAcc] at hlayer
  have hpos_bounds : next.val - 65537 ≤ pos.val ∧ pos.val ≤ next.val + w := by
    rw [hlv]
    unfold TcpLayerAcceptable.layerOk at hlayer
    by_cases hL0 : seg.segLen = 0
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp [hW0] at hlayer
      · simp only [hW0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hlayer
        rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hpos_mod : pos.val % 4294967296 = sg_seq.val := by
    rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  rw [TcpLayerArrive.le32_nat, hseq, show (UInt32.ofNat las.val).toNat = las.val % 4294967296 by simp]
  by_cases hle : pos.val ≤ las.val
  · rw [decide_eq_true hle]; symm; simp only [decide_eq_true_eq]; omega
  · rw [decide_eq_false hle]; symm; simp only [decide_eq_false_iff_not, Nat.not_lt]; omega

/-- RFC 7323 section 4.3 on the accepted text path: the timestamp state after
a processed, acceptable, non-SYN, non-RST <ACK> segment matches the row
`note_timestamp` leaves. The row `c3` `note_timestamp` runs on has `c`'s
timestamp fields, clock and RCV.NXT (the ACK check and `heard` keep them).
TS.Recent takes the segment's TSval exactly when the log's R3 records it:
SEG.SEQ ≤ Last.ACK.sent (the lifted position against `last_ack_sent`,
`lift_seq_le_lastAckSent_iff_le32`) and TSval ≥ TS.Recent or TS.Recent past
the idle limit. -/
theorem tsSync_snoc_open_take (a : Agreed) (p : List Event) {c c3 c4 : conn.Conn B E}
    {sg : arrive.Seg} {x : Rx} {tc : TsConn}
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hon : rxTsOn c = true) (hts_now : tsOkNow a p = true)
    (htc : tsState a p = some tc) (hsync : TsSync c tc)
    (hseg : SegRel sg x.seg)
    (hsyn : x.seg.header.flags.syn = false) (hack : x.seg.header.flags.ack = true)
    (hrst : x.seg.header.flags.rst = false)
    (hact : x.d.action = .process) (htsv : x.d.tsVal = rxTsVal c x.seg)
    (hinv : x.d.invalidate = rxInv c x.seg) (hinw : x.d.inWindow = rxInWin c x.seg)
    (hacc : rxInWin c x.seg = true) (hmiss : rxMissing c x.seg = false)
    (ht : x.t = c.now.val)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < seq.LIMIT.val)
    (hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hL : x.seg.segLen ≤ 65537) (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hlas1 : c.last_ack_sent.val ≤ c.recv.next.val)
    (hlas2 : c.recv.edge.val - c.last_ack_sent.val ≤ 1073741824)
    (h3rec : c3.ts_recent = c.ts_recent) (h3las : c3.last_ack_sent = c.last_ack_sent)
    (h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at) (h3now : c3.now = c.now)
    (h3nxt : c3.recv.next = c.recv.next)
    (hrun : arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) :
    ∃ tc', tsState a (p ++ [.received x]) = some tc' ∧ TsSync c4 tc' ∧
      c4.last_ack_sent = c.last_ack_sent ∧ c4.now = c.now := by
  obtain ⟨hr, hl, hlr, hv⟩ := hsync
  have hne : x.seg.tsValues ≠ [] := by
    intro h0; simp [rxMissing, hon, hrst, h0] at hmiss
  obtain ⟨⟨val, echo⟩, hst⟩ : ∃ q, sg.stamps = some q := by
    cases h0 : sg.stamps with
    | none => exact absurd ((hseg.tsValues_nil_iff).mpr h0) hne
    | some q => exact ⟨q, rfl⟩
  have htv' : x.d.tsVal = some (UInt32.ofNat val.val) := by
    rw [htsv]; simp [rxTsVal, hon, hseg.tsVal_head, hst]
  have hinv' : x.d.invalidate = decide (tsIdleLimitMs < x.t - tc.lastRecordMs) := by
    rw [hinv, ht, hlr]; simp [rxInv, rxIdle, hon, hrst, hne]
  have hvalid_imp : tc.st.tsRecentValid = false → tsIdleLimitMs < x.t - tc.lastRecordMs := by
    intro h0; rw [ht, hlr]; exact hv h0
  obtain ⟨-, tc', htc', hlas', hseg', hrec_t, hrec_f⟩ :=
    TcpLayerTopDataProcRecvOk.rxEffect_and_tsState_snoc_sync_tsOn a p x tc hps hpaws hts_now htc
      hrst hvalid_imp hinv'
  -- The Rust run.
  obtain ⟨c4', hc4', hform⟩ :=
    TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      c3 sg (by rw [h3nxt]; exact hB2)
  rw [hrun] at hc4'
  obtain rfl := TcpLayerArrive.ok_inj hc4'
  rw [hst] at hform
  obtain ⟨pos, hpos, hform⟩ := hform
  rw [h3nxt] at hpos
  have hbridge : decide (pos.val ≤ c.last_ack_sent.val) =
      le32 x.seg.header.seq (UInt32.ofNat c.last_ack_sent.val) :=
    lift_le_lastAckSent_iff_le32 hB hB2 hW hL hlas1
      (by omega) hacc hseg.seq_toNat hpos
  -- The two updates agree.
  have hupd : (decide (pos.val ≤ c3.last_ack_sent.val) &&
      (le32 (UInt32.ofNat c3.ts_recent.val) (UInt32.ofNat val.val) ||
        decide (tsIdleLimitMs < c3.now.val - c3.recv_cold.ts_recent_at.val))) =
      (x.d.action == .process && !x.seg.header.flags.syn && x.seg.header.flags.ack &&
        match x.d.tsVal with
        | none => false
        | some v =>
          (decide (tsIdleLimitMs < x.t - tc.lastRecordMs) || le32 tc.st.tsRecent v) &&
          x.d.inWindow && le32 x.seg.header.seq tc.st.lastAckSent) := by
    rw [htv', hact, hsyn, hack, hinw, hacc, h3las, h3rec, h3now, h3at, hbridge, hl, hr, ht, hlr]
    simp only [beq_self_eq_true, Bool.not_false, Bool.and_true, Bool.true_and]
    generalize le32 x.seg.header.seq (UInt32.ofNat c.last_ack_sent.val) = b1
    generalize le32 (UInt32.ofNat c.ts_recent.val) (UInt32.ofNat val.val) = b2
    generalize decide (tsIdleLimitMs < c.now.val - c.recv_cold.ts_recent_at.val) = b3
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  refine ⟨tc', htc', ?_⟩
  dsimp only at hform hrec_t hrec_f
  cases hu : (decide (pos.val ≤ c3.last_ack_sent.val) &&
      (le32 (UInt32.ofNat c3.ts_recent.val) (UInt32.ofNat val.val) ||
        decide (tsIdleLimitMs < c3.now.val - c3.recv_cold.ts_recent_at.val))) with
  | true =>
    rw [hu] at hform
    simp only [↓reduceIte] at hform
    rw [hu] at hupd
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := hrec_t hupd.symm
    rw [htv'] at hv1
    obtain rfl := Option.some.inj hv1
    rw [hform]
    refine ⟨⟨hv2, by rw [hlas', hl, h3las], by rw [hv4, ht, h3now], ?_⟩, h3las, h3now⟩
    intro h0; rw [hv3] at h0; cases h0
  | false =>
    rw [hu] at hform
    simp only [Bool.false_eq_true, ↓reduceIte] at hform
    rw [hu] at hupd
    obtain ⟨hf1, hf2, hf3⟩ := hrec_f hupd.symm
    rw [hform]
    refine ⟨⟨by rw [hf1, hr, h3rec], by rw [hlas', hl, h3las], by rw [hf2, hlr, h3at], ?_⟩,
      h3las, h3now⟩
    intro h0
    have := hf3 h0
    rw [hf2, hlr, ht] at this
    rw [h3now, h3at]; exact this

/-- RFC 7323 section 4.3 on a processed segment outside the window (the
zero-window allowance of RFC 9293 section 3.10.7.4: the ACK is processed,
the segment is not taken). `note_timestamp` does not run, and the log's R3
does not record: TS.Recent and its record time stay, Last.ACK.sent stays,
so the row `c3` with `c`'s timestamp fields and clock still matches the new
timestamp state. -/
theorem tsSync_snoc_open_untaken (a : Agreed) (p : List Event) {c c3 : conn.Conn B E}
    {x : Rx} {tc : TsConn}
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hon : rxTsOn c = true) (hts_now : tsOkNow a p = true)
    (htc : tsState a p = some tc) (hsync : TsSync c tc)
    (hrst : x.seg.header.flags.rst = false)
    (hinv : x.d.invalidate = rxInv c x.seg) (hinw : x.d.inWindow = rxInWin c x.seg)
    (hout : rxInWin c x.seg = false) (hmiss : rxMissing c x.seg = false)
    (ht : x.t = c.now.val)
    (h3rec : c3.ts_recent = c.ts_recent) (h3las : c3.last_ack_sent = c.last_ack_sent)
    (h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at) (h3now : c3.now = c.now) :
    ∃ tc', tsState a (p ++ [.received x]) = some tc' ∧ TsSync c3 tc' := by
  obtain ⟨hr, hl, hlr, hv⟩ := hsync
  have hne : x.seg.tsValues ≠ [] := by
    intro h0; simp [rxMissing, hon, hrst, h0] at hmiss
  have hinv' : x.d.invalidate = decide (tsIdleLimitMs < x.t - tc.lastRecordMs) := by
    rw [hinv, ht, hlr]; simp [rxInv, rxIdle, hon, hrst, hne]
  have hvalid_imp : tc.st.tsRecentValid = false → tsIdleLimitMs < x.t - tc.lastRecordMs := by
    intro h0; rw [ht, hlr]; exact hv h0
  obtain ⟨-, tc', htc', hlas', -, -, hrec_f⟩ :=
    TcpLayerTopDataProcRecvOk.rxEffect_and_tsState_snoc_sync_tsOn a p x tc hps hpaws hts_now htc
      hrst hvalid_imp hinv'
  obtain ⟨hf1, hf2, hf3⟩ := hrec_f (by rw [hinw, hout]; cases x.d.tsVal <;> simp)
  refine ⟨tc', htc', by rw [hf1, hr, h3rec], by rw [hlas', hl, h3las], by rw [hf2, hlr, h3at], ?_⟩
  intro h0
  have := hf3 h0
  rw [hf2, hlr, ht] at this
  rw [h3now, h3at]; exact this

end SliceTs

section SliceTsSync

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopFrame (Fld)
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The ACK check answering `Go` keeps the row's clock. -/
theorem go_ack_now (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    c2.now = c.now := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnow2, -⟩ := hin hrange
  exact hnow2

/-- The text stage of the receive tail (`arrive_text` on the row `c5` the
ECN steps left) when the in-order text reaches the backing run of a retained
FIN (`KeptFin`, RFC 9293 section 3.10.7.4, eighth check: the FIN is taken once
the text before it has arrived): the row moves to CLOSE-WAIT with the FIN
taken, RCV.NXT one past the FIN, the early runs cleared, the ACK owed, the
received octets through the FIN in the ring (`BackedFinReceiveBytes`), and
the retransmission timer, the clock, the RTT state, the send side and the
congestion state kept. The text stage
does not read the ACK, so this holds for every ACK class. -/
theorem go_text_stage_joins_retained_fin (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c5 c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {position textPosition : U64}
    (h5recv : c5.recv = c.recv) (h5st : c5.state = .Established)
    (stageRing : c5.recv_buffer = c.recv_buffer) (stageRuns : c5.early = c.early)
    (stageFin : c5.recv_cold.early_fin = c.recv_cold.early_fin) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hedge : c.recv.edge.val < seq.LIMIT.val) (hrfin : c.recv.fin = false)
    (kept : TcpLayerArrive.KeptFin c)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (hfin0 : (sg.flags &&& arrive.FIN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (reaches : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val))
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    c6.state = .CloseWait ∧ c6.recv.fin = true ∧
    c6.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
    c6.early.len = 0#usize ∧ c6.recv.edge = c.recv.edge ∧ c6.recv.irs = c.recv.irs ∧
    c6.ack_owed = true ∧
    c6.timers.retransmit = c5.timers.retransmit ∧ c6.now = c5.now ∧ c6.rtt = c5.rtt ∧
    c6.send = c5.send ∧ c6.congestion = c5.congestion ∧
    ∃ beforeFin : conn.Conn B E,
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes
        textPosition ∧
      c6.recv_buffer = beforeFin.recv_buffer ∧
      ∃ afterFin : conn.Conn B E,
        arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
        beforeFin.recv.next = c.recv_cold.early_fin ∧
        (∃ u : conn.Conn B E,
          (if ((sg.flags &&& arrive.URG) != 0#u8) = true then
            arrive.Conn.note_urgent iR iM eR eM c5 sg c5.recv.next else ok c5) = ok u ∧
          u = { c5 with
            incarnation.cold_mask := u.cold_mask,
            incarnation.recv := { c5.recv with urgent := u.recv.urgent },
            reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
          ((sg.flags &&& arrive.URG) = 0#u8 → u = c5) ∧
          beforeFin = { u with
            incarnation.ack_owed := true
            incarnation.cold_mask := beforeFin.cold_mask
            incarnation.recv := { u.recv with next := beforeFin.recv.next },
            recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
          (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length) ∧
        ∃ (ao : Bool) (tm : conn.Timers),
          c6 = { afterFin with
            changed := true, incarnation.ack_owed := ao, incarnation.timers := tm,
            incarnation.recv := { afterFin.recv with
              unacknowledged := core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 } } ∧
          tm.retransmit = afterFin.timers.retransmit ∧ tm.time_wait = afterFin.timers.time_wait ∧
          tm.persist = afterFin.timers.persist ∧ tm.idle = afterFin.timers.idle ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
           tm = afterFin.timers) := by
  have keptC5 : TcpLayerArrive.KeptFin c5 := by
    change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val
    rw [h5recv, stageFin]
    exact kept
  obtain ⟨beforeFin, afterFin, final, arrived, finish, atFin, _, _, _, consumed, next, received,
    sameRing, empty, finalEdge, finalIrs, closes, shapeBefore, shapeFinal⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE
      c5 sg bytes position textPosition c.recv.next.val (Or.inl h5st) mask
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv, stageRing]; exact hruns)
      keptC5 (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hrfin)
      (by rw [h5recv]; exact lifted) textLifted (by rw [h5recv]; exact inOrder)
      (by rw [h5recv]; exact newText) hfin0 hbytes
      (by rw [stageRuns, h5recv, stageRing, stageFin]; exact reaches)
  rw [hc6] at arrived
  obtain rfl := TcpLayerArrive.ok_inj arrived
  obtain ⟨closed, owed, sent, congested⟩ := closes h5st
  obtain ⟨clock, rtt, _, timer⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame iR iM eR eM lwB lwE
      (Or.inl h5st) mask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv, stageRing]; exact hruns)
      (by rw [h5recv]; exact kept.1.trans kept.2.le) (by rw [h5recv]; exact hedge) hbytes hc6
  have survives : c6.timers.retransmit = c5.timers.retransmit := by
    rcases timer with same | ⟨_, reset, _⟩
    · exact same
    · rw [closed] at reset
      cases reset
  refine ⟨closed, consumed, by rw [next, stageFin], empty, by rw [finalEdge, h5recv],
    by rw [finalIrs, h5recv], owed, survives, clock, rtt, sent, congested, beforeFin, ?_, sameRing,
    afterFin, finish, atFin.trans stageFin,
    by
      obtain ⟨u, run, shape, same, before, rows⟩ := shapeBefore
      exact ⟨u, run, shape, same, before, by rw [← stageRuns]; exact rows⟩,
    shapeFinal⟩
  simpa only [TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes, h5recv, stageRing, stageRuns,
    stageFin] using received

#print axioms go_stage_mask

/-- An accepted segment (`rxVerd = .accept`) on an open row passes the
native timestamp check and the first check (`ChecksPass`). -/
theorem accept_checks (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hverd : rxVerd c s = .accept) :
    missingStamp c sg = false ∧ ChecksPass iR iM eR eM c sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c s = true := by
    cases h0 : rxInWin c s
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  refine ⟨hm', hp', fun L W isAcc _ hL hW hacc _ => Or.inl ?_⟩
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
  exact hin

#print axioms accept_checks


#print axioms go_text_stage

/-- `RowMatchesInc.ts_sync` (`Fld.ts_sync`) for the row `c'` the slice's run
leaves (`go_slice_recv`'s branch) against the record's new last log
`procInc inc [.received x m]`: the processed decision `x` of the arrival
(RFC 7323 sections 4.3 and 5.3 through `tsSync_snoc_open_take`), the
octets sent unchanged by a received segment, and the clock, the agreement,
Last.ACK.sent and the window's right edge kept by every step of the run
(`arrive_ack_with`, `heard`, the ECN steps, `arrive_text` through
`arrive_text_ts_at`, the final `owes`). -/
theorem go_slice_ts_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore) :
    Fld.holds lwB lwE l' nm' c'
      (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]) .ts_sync := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, h5agr, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
  -- The ACK check keeps the timestamp fields.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2now, -, h2agr, -, -, -, -, h2rec,
    h2las, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2rc, -, -, -, -, -, -, -, -, -,
    h2tsat, h2tsb, -⟩ := hin2 hrange
  -- `heard` keeps them.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h3tsb : c3.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [hc3eq]; exact h2tsb
  have h3tsat : c3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [hc3eq]; exact h2tsat
  -- The ECN steps keep what `note_timestamp` left.
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold = c4.recv_cold ∧ c5.send_cold = c4.send_cold := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, hmask⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl⟩
  -- `note_timestamp` keeps the octets-sent fields.
  have h43 : c4.send_cold = c3.send_cold := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [h3nxt]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨heq, hn_ge, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage lwB lwE hm hest h5recv (by rw [h5st]; exact hest) stageRing stageRuns stageFin
      (TcpLayerTopDataGeneralGo.go_stage_mask lwB lwE env hgo hc3 (hc4a hA)
        (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : c6.state = c.state := by rw [heq]; exact h5st
  have h6at : c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at := by
    rcases arrive_text_ts_at iR iM eR eM hc6 with (h | h) | h
    · rw [h6st] at h; rcases hest with e | e | e <;> rw [e] at h <;> cases h
    · rw [h6st] at h; rcases hest with e | e | e <;> rw [e] at h <;> cases h
    · exact h.1
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  -- The fields of `c'`, against `c`.
  have hcagr : c6.agreed = c.agreed := by rw [heq]; exact h5agr
  have hcnow : c6.now = c.now := by rw [heq]; exact h5now
  have hcedge : c6.recv.edge = c.recv.edge := by rw [heq]; dsimp only; rw [h5recv]
  have hcnext : c.recv.next.val ≤ c6.recv.next.val := hn_ge
  have hctsb : c6.send_cold.ts_bytes = c.send_cold.ts_bytes := by
    rw [heq]
    change c5.send_cold.ts_bytes = c.send_cold.ts_bytes
    rw [h54.2.2.2, h43, h3tsb]
  have hctsat : c6.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by
    rw [heq]
    change c5.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at
    rw [h54.2.2.2, h43, h3tsat]
  -- The log.
  have hproto : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).proto =
      inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).agreed =
      inc.agreed := rfl
  intro _ hon
  show (_ → _) ∧ _
  rw [hproto, hagr]
  have hon_c : c.agreed.stamps = .On := by rw [← hcagr]; exact hon
  have hon' : rxTsOn c = true := by simp [rxTsOn, hon_c]
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := hm.ts_sync hft hon_c
  -- The timestamp state after the arrival.
  have htsSome := env.ts_some hon'
  obtain ⟨tc, htc⟩ : ∃ tc, tsState inc.agreed inc.proto = some tc := by
    cases h0 : tsState inc.agreed inc.proto with
    | none => rw [h0] at htsSome; cases htsSome
    | some tc => exact ⟨tc, rfl⟩
  have hsync := env.ts_sync hon' tc htc
  obtain ⟨-, -, -, -, h7, h8⟩ := (hm.ts_sync hft hon_c).2.2.2.2.2.2 tc htc
  have h3on : c3.agreed.stamps = .On := by rw [h3agr]; exact hon_c
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ :=
    tsSync_snoc_open_take inc.agreed inc.proto env.peer_syn env.paws hon'
      (x := openRx c c.now.val bts arv .process ceHon q samp)
      (by rw [env.ts_now]; exact hon') htc hsync hseg hsyn hack hrst rfl rfl rfl rfl hin hmiss rfl
      env.next_lo env.next_lim env.wnd_le
      (by
        show arv.segment.segLen ≤ 65537
        have h1 := hseg.text
        have h2 := hseg.text_le
        simp only [Segment.segLen, hsyn, hfin, Bool.false_eq_true, ↓reduceIte]
        omega)
      hle h7 h8 h3rec h3las h3at h3now h3nxt (hc4a hA h3on)
  obtain ⟨s1, s2, s3, s4⟩ := hsync'
  simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
  refine ⟨fun _ => by rw [htc']; rfl, ?_, ?_, o4, ?_, ?_, ?_⟩
  · show c6.send_cold.ts_bytes.val < _; rw [hctsb]; exact o2
  · show c6.send_cold.ts_bytes_at.val ≤ c6.now.val; rw [hctsat, hcnow]; exact o3
  · show _ ≤ c6.send_cold.ts_bytes.val
    rw [hctsat, hctsb]; exact o5
  · intro t ht
    show bytesSent _ t = _
    rw [hctsat] at ht
    exact o6 t ht
  · intro tc2 htc2
    rw [htc'] at htc2
    obtain rfl := Option.some.inj htc2
    show _ = UInt32.ofNat c6.ts_recent.val ∧ _ = UInt32.ofNat c6.last_ack_sent.val ∧
      _ = c6.recv_cold.ts_recent_at.val ∧ (_ → _ < c6.now.val - c6.recv_cold.ts_recent_at.val) ∧
      c6.last_ack_sent.val ≤ c6.recv.next.val ∧ c6.recv.edge.val - c6.last_ack_sent.val ≤ _
    have e1 : c6.ts_recent = c4.ts_recent := by rw [heq]; exact h54.1
    have e2 : c6.last_ack_sent = c4.last_ack_sent := by rw [heq]; exact h54.2.1
    have e3 : c6.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at := by
      rw [h6at, h54.2.2.1]
    have e4 : c6.now = c4.now := by rw [hcnow, h4now]
    rw [e1, e2, e3, e4]
    refine ⟨s1, s2, s3, s4, ?_, ?_⟩
    · rw [h4las]; omega
    · rw [h4las, hcedge]; exact h8

/-- The fields of a row that the retransmission, idle and clock clauses of `ProcRowOk`
read, equal in `c` and `d`: the steps of the slice's run after `heard` keep them. -/
structure IdleView (c d : conn.Conn B E) : Prop where
  state : d.state = c.state
  idle : d.idle = c.idle
  keep_alive_owed : d.keep_alive_owed = c.keep_alive_owed
  keep_alive_ms : d.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms : d.user_timeout_ms = c.user_timeout_ms
  send : d.send = c.send
  keep_alive_from : d.keep_alive_from = c.keep_alive_from
  probes_unanswered : d.probes_unanswered = c.probes_unanswered
  rtt : d.rtt = c.rtt
  probe_answered : d.probe_answered = c.probe_answered
  outstanding_since : d.outstanding_since = c.outstanding_since
  last_heard : d.last_heard = c.last_heard
  keep_alive_at : d.keep_alive_at = c.keep_alive_at
  user_timeout_at : d.user_timeout_at = c.user_timeout_at
  now : d.now = c.now
  idle_timer : d.timers.idle = c.timers.idle
  retransmit : d.timers.retransmit = c.timers.retransmit
  reopen : d.reopen = c.reopen
  retrans : d.retrans = c.retrans
  send_cold : d.send_cold = c.send_cold

theorem IdleView.trans {c d e : conn.Conn B E} (h1 : IdleView c d) (h2 : IdleView d e) :
    IdleView c e :=
  ⟨h2.state.trans h1.state, h2.idle.trans h1.idle, h2.keep_alive_owed.trans h1.keep_alive_owed,
    h2.keep_alive_ms.trans h1.keep_alive_ms, h2.user_timeout_ms.trans h1.user_timeout_ms,
    h2.send.trans h1.send, h2.keep_alive_from.trans h1.keep_alive_from,
    h2.probes_unanswered.trans h1.probes_unanswered, h2.rtt.trans h1.rtt,
    h2.probe_answered.trans h1.probe_answered, h2.outstanding_since.trans h1.outstanding_since,
    h2.last_heard.trans h1.last_heard, h2.keep_alive_at.trans h1.keep_alive_at,
    h2.user_timeout_at.trans h1.user_timeout_at, h2.now.trans h1.now,
    h2.idle_timer.trans h1.idle_timer, h2.retransmit.trans h1.retransmit,
    h2.reopen.trans h1.reopen, h2.retrans.trans h1.retrans, h2.send_cold.trans h1.send_cold⟩

/-- The idle-timer clauses of `ProcRowOk` (`NotBeforeInv.idle_deadlines_exact` on an
idle row, `user_timeout_valid`, `idle_positive_and_eligible`) for the row `d`. -/
structure IdleClauses (d : conn.Conn B E) : Prop where
  idle_min : d.timers.idle.val = min d.keep_alive_at.val d.user_timeout_at.val
  ka_exact : d.keep_alive_at.val = keepAliveDeadline d
  ut_exact : d.user_timeout_at.val = userTimeoutDeadline d
  ut_valid : d.user_timeout_at ≠ seq.FAR →
    d.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple d.state ∧
    (d.send.una.val < d.send.max.val ∨ (d.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ d.probes_unanswered.val))
  idle_pos : d.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive d ∧ ∃ t_arm, t_arm ≤ d.now.val ∧ t_arm < d.timers.idle.val

theorem IdleClauses.congr {c d : conn.Conn B E} (v : IdleView c d) (h : IdleClauses c) :
    IdleClauses d := by
  have hka : keepAliveDeadline d = keepAliveDeadline c := by
    simp only [keepAliveDeadline, v.state, v.keep_alive_owed, v.keep_alive_ms, v.send,
      v.keep_alive_from, v.probes_unanswered, v.rtt]
  have hut : userTimeoutDeadline d = userTimeoutDeadline c := by
    simp only [userTimeoutDeadline, v.state, v.user_timeout_ms, v.send, v.probe_answered,
      v.outstanding_since, v.keep_alive_ms, v.probes_unanswered, v.last_heard, v.keep_alive_from,
      v.rtt]
  have hel : IdleEligibleOrUserTimeoutActive d ↔ IdleEligibleOrUserTimeoutActive c := by
    simp only [IdleEligibleOrUserTimeoutActive, v.idle, v.keep_alive_at, v.keep_alive_ms,
      v.keep_alive_owed, v.state, v.send, v.user_timeout_at, v.user_timeout_ms, v.probe_answered,
      v.probes_unanswered]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [v.idle_timer, v.keep_alive_at, v.user_timeout_at]; exact h.idle_min
  · rw [hka, v.keep_alive_at]; exact h.ka_exact
  · rw [hut, v.user_timeout_at]; exact h.ut_exact
  · rw [v.user_timeout_at, v.user_timeout_ms, v.state, v.send, v.keep_alive_ms,
      v.probes_unanswered]
    exact h.ut_valid
  · rw [hel, v.idle_timer, v.now]; exact h.idle_pos

/-- `heard` on an idle row (`layers/tcp/src/alive.rs`): it clears the keep-alive debt,
sets the last-heard and keep-alive times to now and re-arms the idle timer
(`arm_idle_full_spec`), which then meets the idle-timer clauses. -/
theorem heard_on_clauses {c2 c3 : conn.Conn B E}
    (hka_ms : c2.keep_alive_ms = seq.FAR ∨
      (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c2.user_timeout_ms = seq.FAR ∨
      (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hon : c2.idle = .On) (hnboth : ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR))
    (hiss : c2.send.iss.val ≤ c2.send.una.val) (hos : c2.outstanding_since.val ≤ c2.now.val)
    (hrun : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3) :
    c3.keep_alive_owed = .No ∧ c3.keep_alive_from = c2.now ∧ c3.last_heard = c2.now ∧
    IdleClauses c3 := by
  let heardRow : conn.Conn B E :=
    { c2 with incarnation := {
        c2.incarnation with
        keep_alive_owed := .No
        probes_unanswered := 0#u8
        last_heard := c2.now
        keep_alive_from := c2.now } }
  have hheard : alive.Conn.heard iR iM eR eM c2 c2.now =
      alive.Conn.arm_idle iR iM eR eM heardRow := by
    unfold alive.Conn.heard
    rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok]
    simp only [hon, ↓reduceIte, heardRow]
  rw [hheard] at hrun
  obtain ⟨ka, ut, idle1, w, harm, hmin, -, -, -, -, hka, hut, hutv, hidle⟩ :=
    TcpLayerTopHandshakeStatusSet.arm_idle_full_spec iR iM eR eM heardRow
      hka_ms hut_ms ⟨fun h => (nomatch hon.symm.trans h), fun h => absurd h hnboth⟩
      (fun _ => rfl) (fun _ => hiss) (fun _ => ⟨Nat.le_refl _, hos, Nat.le_refl _⟩)
  rw [harm] at hrun
  obtain rfl := TcpLayerArrive.ok_inj hrun
  exact ⟨rfl, rfl, rfl, ⟨hmin, hka, hut, hutv, hidle⟩⟩

/-- What the slice's run keeps of the row when SEG.ACK = SND.UNA, for the
timer clauses of `ProcRowOk`: the RTT configuration, SND.UNA and SND.NXT
(the ACK acknowledges nothing new), the clock and the state, and the
persist timer as it was or stopped (`arrive_ack_with` may stop it, RFC 9293
section 3.8.6.1; `heard`, `note_timestamp`, the ECN steps, `arrive_text` and
the final `owes` keep it), the TIME-WAIT timer and its far flag as they were,
and the wake time exact or the timers as they were. Also the send side
`arrive_ack_with` left (ISS, SND.MAX, the send buffer and the FIN as they
were), the RTT and reopen state, the retransmission timer kept or armed by
`handle_ece`, the times `zwp_acked` may set, and the idle settings; with idle
off the idle timer, its deadlines and the keep-alive state as they were, with
idle on the idle-timer clauses after `heard` (`heard_on_clauses`). The old
row's keep-alive and user-timeout bounds, idle setting and outstanding time
are premises. -/
theorem go_slice_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨
      (1 ≤ c.keep_alive_ms.val ∧ c.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c.user_timeout_ms = seq.FAR ∨
      (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hidle_iff : c.idle = conn.Idle.Off ↔
      (c.keep_alive_ms = seq.FAR ∧ c.user_timeout_ms = seq.FAR))
    (hos : c.outstanding_since.val ≤ c.now.val) :
    c'.rtt_config = c.rtt_config ∧
    (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
    c'.send.una = c.send.una ∧ c'.send.next = c.send.next ∧
    c'.now = c.now ∧ c'.state = c.state ∧
    c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    (c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∨
     c'.timers = c.timers) ∧
    -- the send side as `arrive_ack_with` left it, and with SEG.ACK at or below SND.UNA
    -- its fields the row bounds read as they were
    c'.send = c2.send ∧ c'.send.iss = c.send.iss ∧ c'.send.max = c.send.max ∧
    c'.send_buffer = c.send_buffer ∧ c'.send.fin = c.send.fin ∧
    -- the RTT state and the reopen state kept; the retransmission timer kept or armed
    -- at now + RTO by `handle_ece`; SND.UNA's and the outstanding time kept or set to
    -- now and the probe time kept or cleared by `zwp_acked`
    c'.rtt = c.rtt ∧ c'.reopen = c.reopen ∧
    (c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
    ((c'.timers.retransmit = c.timers.retransmit ∨
       c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
      (c.timers.retransmit ≠ seq.FAR → c.timers.retransmit.val ≤ c'.timers.retransmit.val)) ∧
    (c'.retrans.una_since = c.retrans.una_since ∨ c'.retrans.una_since = c.now) ∧
    (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
    (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
    -- the idle settings kept; idle off: the idle timer, its deadlines and the keep-alive
    -- state as they were; idle on: `heard` clears the keep-alive debt, sets the
    -- keep-alive and last-heard times to now and re-arms the idle timer
    c'.idle = c.idle ∧ c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    (c.idle = .Off → c'.timers.idle = c.timers.idle ∧ c'.keep_alive_at = c.keep_alive_at ∧
      c'.user_timeout_at = c.user_timeout_at ∧ c'.keep_alive_owed = c.keep_alive_owed ∧
      c'.keep_alive_from = c.keep_alive_from ∧ c'.last_heard = c.last_heard) ∧
    (c.idle = .On → c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧
      c'.last_heard = c.now ∧ IdleClauses c') ∧ c'.agreed = c.agreed := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  have stageMask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
    (hc5a hA) hc5b
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, h5agreed, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, hpersist, -, htwk, hwin2, -, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  -- SEG.ACK lifts to SND.UNA or below it, and in range, since the ACK check went on.
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; unfold seq.CYCLE at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; omega
  have hackle : ack.val ≤ c.send.una.val := lift_le_una_of_not_lt32 hseg.ack hnoadv hU hU2 hlift
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    cases (hout (by omega)).1
  obtain ⟨-, -, -, -, h2rtt, -, -, -, -, h2iss, h2una, h2max, h2next, -, h2recv, h2now, -, -, -,
    -, -, h2idle, -, -, -, -, -, -, -, -, -, h2kam, h2utm, h2lh, h2kaf, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2fa⟩ := hin2 hrange
  have hnlt : ¬ c.send.una.val < ack.val := by omega
  have h2una' : c2.send.una = c.send.una := by rw [h2una]; simp [hnlt]
  have h2next' : c2.send.next = c.send.next := by rw [h2next]; simp [hnlt]
  have hne2 : c.state ≠ .Closing := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closing hest
  have hne3 : c.state ≠ .LastAck := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_lastAck hest
  have h2fk : c2.send.fin = c.send.fin ∧ c2.keep_alive_owed = c.keep_alive_owed := by
    obtain ⟨hF, hT⟩ := h2fa
    exact bool_cases (fun h => ⟨(hF h).2.2.2.2.2.1, (hF h).2.2.2.2.2.2⟩)
      (fun h => ⟨((hT h).2.2.2 (hkf1.not_finWait1 hlift h) hne2 hne3).2.2.2.2.2.1,
        ((hT h).2.2.2 (hkf1.not_finWait1 hlift h) hne2 hne3).2.2.2.2.2.2⟩)
  have h2buf : c2.send_buffer = c.send_buffer := (hwin2 hrange).2.2.2 hnlt
  obtain ⟨s_rtt, s_ro, s_urg, s_rt, s_us, s_ps, s_os, s_off, -⟩ :=
    (TcpLayerTopDataGeneralGoTakesText.takesText_ack_same lwB lwE env hest hgo hkf1 hlift hrange hnlt).1
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, h3rt, -, h3tw, h3per, h3wake⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.rtt_config = c.rtt_config ∧ c3.send = c2.send ∧ c3.now = c.now ∧
      c3.recv = c.recv := by
    rw [hc3eq]; exact ⟨h2rtt, rfl, h2now, h2recv⟩
  have v3 : c3.rtt = c2.rtt ∧ c3.reopen = c2.reopen ∧ c3.retrans = c2.retrans ∧
      c3.outstanding_since = c2.outstanding_since ∧ c3.idle = c2.idle ∧
      c3.keep_alive_ms = c2.keep_alive_ms ∧ c3.user_timeout_ms = c2.user_timeout_ms := by
    rw [hc3eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h3_cold : c3.send_cold = c2.send_cold := by rw [hc3eq]
  -- `note_timestamp`.
  have h43 : c4.rtt_config = c3.rtt_config ∧ c4.timers = c3.timers ∧ c4.send = c3.send ∧
      c4.now = c3.now ∧ (c4.incarnation.tw_at_far = c3.incarnation.tw_at_far ∧
        c4.send_buffer = c3.send_buffer) ∧ IdleView c3 c4 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by change c3.recv.next.val < seq.LIMIT.val
                               rw [h3.2.2.2]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  -- The ECN steps.
  have h54 : c5.rtt_config = c4.rtt_config ∧ c5.timers = c4.timers ∧ c5.send = c4.send ∧
      (c5.incarnation.tw_at_far = c4.incarnation.tw_at_far ∧ c5.send_buffer = c4.send_buffer) ∧
      IdleView c4 c5 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by clear h3wake; omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨heq, -, -, -, -, -, -, h6rt, h6tw, h6per, h6idl, h6wake, -, -⟩ :=
    go_text_stage lwB lwE hm hest h5recv (by rw [h5st]; exact hest) stageRing stageRuns stageFin stageMask hwf hruns hroom
      hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : c6.state = c.state := by rw [heq]; exact h5st
  have v56 : IdleView c5 c6 := by
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      h6idl, h6rt, rfl, rfl, rfl⟩
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  have e6 : c6.rtt_config = c5.rtt_config ∧ c6.send = c5.send ∧ c6.now = c5.now := by
    rw [heq]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h2tw, h2twf, h2wake⟩ :=
    htwk (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh) (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  refine ⟨?_, ?_, ?_, ?_, ?_, h6st, ?_, ?_, ?_, ?_⟩
  rotate_left 8
  · have v : IdleView c3 { c6 with owes := c6.owes || tailOwes c6 u } :=
      ((h43.2.2.2.2.2.trans h54.2.2.2.2).trans v56).trans
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨v3rtt, v3ro, v3ret, v3os, v3id, v3kam, v3utm⟩ := v3
    have vs : ({ c6 with owes := c6.owes || tailOwes c6 u } : conn.Conn B E).send = c2.send := v.send.trans h3.2.1
    have buffer : c6.send_buffer = c.send_buffer := by
      rw [heq]
      change c5.send_buffer = c.send_buffer
      rw [h54.2.2.2.1.2, h43.2.2.2.2.1.2, hc3eq]
      exact h2buf
    refine ⟨vs, by rw [vs]; exact h2iss, by rw [vs]; exact h2max, buffer,
      by rw [vs]; exact h2fk.1, v.rtt.trans (v3rtt.trans s_rtt), v.reopen.trans (v3ro.trans s_ro),
      by rw [v.send_cold, h3_cold]; exact s_urg, by rw [v.retransmit, h3rt]; exact s_rt, by rw [v.retrans, v3ret]; exact s_us,
      by rw [v.retrans, v3ret]; exact s_ps, by rw [v.outstanding_since, v3os]; exact s_os,
      v.idle.trans (v3id.trans h2idle), v.keep_alive_ms.trans (v3kam.trans h2kam),
      v.user_timeout_ms.trans (v3utm.trans h2utm), fun hoff => ?_, fun hon => ?_, ?_⟩
    · have hc32 : c3 = c2 := by
        have h := hc3
        unfold alive.Conn.heard at h
        rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
        simp only [h2idle, hoff, Bool.false_eq_true, ↓reduceIte] at h
        exact (TcpLayerArrive.ok_inj h).symm
      rw [hc32] at v
      obtain ⟨o1, o2, o3⟩ := s_off hoff
      exact ⟨v.idle_timer.trans o1, v.keep_alive_at.trans o2, v.user_timeout_at.trans o3,
        v.keep_alive_owed.trans h2fk.2, v.keep_alive_from.trans h2kaf, v.last_heard.trans h2lh⟩
    · have hon2 : c2.idle = .On := h2idle.trans hon
      obtain ⟨k1, k2, k3, hcl⟩ := heard_on_clauses (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        (c2 := c2) (c3 := c3)
        (by rw [h2kam]; exact hka_ms) (by rw [h2utm]; exact hut_ms) hon2
        (by rw [h2kam, h2utm]; intro hb; rw [hidle_iff.mpr hb] at hon; cases hon)
        (by rw [h2iss, h2una']; exact env.iss_le_una)
        (by rw [h2now]; rcases s_os with h | h <;> rw [h]; exact hos)
        hc3
      exact ⟨v.keep_alive_owed.trans k1, v.keep_alive_from.trans (k2.trans h2now),
        v.last_heard.trans (k3.trans h2now), hcl.congr v⟩
    · show c6.agreed = c.agreed
      rw [heq]
      exact h5agreed
  · show c6.rtt_config = _
    rw [e6.1, h54.1, h43.1, h3.1]
  · show c6.timers.persist = _ ∨ c6.timers.persist = _
    rw [h6per]
    show c5.timers.persist = _ ∨ c5.timers.persist = _
    rw [h54.2.1, h43.2.1, hc3eq]
    exact h3per ▸ hpersist
  · show c6.send.una = _
    rw [e6.2.1, h54.2.2.1, h43.2.2.1, h3.2.1, h2una']
  · show c6.send.next = _
    rw [e6.2.1, h54.2.2.1, h43.2.2.1, h3.2.1, h2next']
  · show c6.now = _
    rw [e6.2.2, h5now]
  · show c6.timers.time_wait = _
    rw [h6tw]
    show c5.timers.time_wait = _
    rw [h54.2.1, h43.2.1, h3tw]
    exact h2tw
  · show c6.incarnation.tw_at_far = _
    have e3 : c3.incarnation.tw_at_far = c2.incarnation.tw_at_far := by rw [hc3eq]
    rw [show c6.incarnation.tw_at_far = c5.incarnation.tw_at_far by rw [heq],
      h54.2.2.2.1.1, h43.2.2.2.2.1.1, e3]
    exact h2twf
  · show (c6.timers.wake.val = min c6.timers.retransmit.val
      (min c6.timers.ack.val (min c6.timers.time_wait.val
        (min c6.timers.persist.val c6.timers.idle.val)))) ∨ c6.timers = c.timers
    rcases h6wake with h | h
    · exact Or.inl h
    have e : c6.timers = c3.timers := h.trans (h54.2.1.trans h43.2.1)
    rw [e]
    rcases h3wake with h' | h'
    · exact Or.inl h'
    rw [show c3.timers = c2.timers from h']
    exact h2wake

end SliceTsSync

section SliceTimers

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcRow
open TcpLayerSackInv (RunsInv)

/-- The timer clauses of `ProcRowOk` (from `NotBeforeInv`) that the slice
decides when SEG.ACK = SND.UNA, for the row `c'` its run leaves from the
row `c` in slot `at_` (`go_slice_keep`): the persist timer's floor and its
SND.NXT = SND.UNA, TIME-WAIT's exact deadline (the row stays ESTABLISHED),
and the RTT configuration's floor. `inc'` is any incarnation. -/
theorem goStep_slice_timers {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s.clock c' ∧
    (c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
    (1000 ≤ c'.rtt_config.minimum.val ∧
      c'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -, hos0, -, -, -,
    -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨hrtt, hper, huna, hnxt, hnow, hst, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hagr⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle
      (by have := hedge; omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hgeometry hfin hverd
      hnoadv hbytes
      hwf.2.2.2.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2.2.2.2.2.1 hos0
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    have hpc : c'.timers.persist = c.timers.persist := hper.resolve_right hp
    rw [hpc] at hp
    obtain ⟨t, ht, hfl⟩ := hNB.persist_floor at_ c inc hact hp
    exact ⟨t, by rw [hnow]; exact ht, by rw [hpc]; exact hfl⟩
  · intro hp
    have hpc : c'.timers.persist = c.timers.persist := hper.resolve_right hp
    rw [hpc] at hp
    rw [huna, hnxt, hagr, hpc]
    exact hNB.persist_at_una at_ c inc hact hp
  · intro htw; rw [hst, hest] at htw; cases htw
  · rw [hrtt]; exact hNB.rtt_min_floor at_ c hslot

end SliceTimers

section TextArm

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the steps of `arrive_text` other than `text_taken` keep of the
delayed-ACK bookkeeping: the timers, the count of segments not yet
acknowledged, the clock, the delay and the state. -/
def AckKeep (c c' : conn.Conn B E) : Prop :=
  c'.timers = c.timers ∧ c'.recv.unacknowledged = c.recv.unacknowledged ∧ c'.now = c.now ∧
    c'.ack_delay_ms = c.ack_delay_ms ∧ c'.state = c.state

omit iR iM eR eM in
theorem AckKeep.refl (c : conn.Conn B E) : AckKeep c c := ⟨rfl, rfl, rfl, rfl, rfl⟩

omit iR iM eR eM in
theorem AckKeep.trans {c1 c2 c3 : conn.Conn B E} (h1 : AckKeep c1 c2) (h2 : AckKeep c2 c3) :
    AckKeep c1 c3 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem refresh_ack {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed ∧ c'.recv.next = c.recv.next := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  exact ⟨AckKeep.refl _, rfl, rfl⟩

theorem note_urgent_ack {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed ∧ c'.recv.next = c.recv.next := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨h1, h2, h3⟩ := refresh_ack iR iM eR eM h
      exact ⟨h1, h2, h3⟩
    · rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl, rfl⟩

theorem write_uncovered_ack {c c' : conn.Conn B E} {pos : U64} {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM c pos data = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl⟩
  · rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl⟩

theorem record_sack_recent_ack {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    AckKeep c c' ∧ c'.ack_owed = c.ack_owed ∧ c'.recv.next = c.recv.next := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl, rfl⟩

theorem hold_early_ack {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') :
    AckKeep c c' ∧ c'.ack_owed = true ∧ c'.recv.next = c.recv.next := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  iterate 2 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  split at h
  · rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl, rfl⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o with
      | none => rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl, rfl⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        have h1 := record_sack_recent_ack iR iM eR eM hc1
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        have h2 := refresh_ack iR iM eR eM h
        obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := h1
        obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := h2
        exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, b6.trans a6,
          b7.trans a7⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      have h1 := write_uncovered_ack iR iM eR eM hc1
      have hn1 : c1.recv.next = c.recv.next :=
        (TcpLayerArrive.write_uncovered_frame iR iM eR eM _ c1 _ _ hc1).1
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨incarnation, recoveryExit, settings, owes, changed, now, bound, reset, generation, reports,
          reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have fields : incarnation.timers = c1.timers ∧
          incarnation.recv.unacknowledged = c1.recv.unacknowledged ∧ now = c1.now ∧
          settings.ack_delay_ms = c1.ack_delay_ms ∧ incarnation.state = c1.state ∧
          incarnation.ack_owed = c1.ack_owed ∧ incarnation.recv.next = c1.recv.next := by
        split at hadded
        · obtain ⟨evicted, hevicted, hadded⟩ := bind_ok_inv hadded
          obtain ⟨⟨_, _⟩, -, hadded⟩ := bind_ok_inv hadded
          simp only [uncurry_apply_pair] at hadded
          unfold arrive.Conn.evict_highest_run at hevicted
          iterate 3 (obtain ⟨_, -, hevicted⟩ := bind_ok_inv hevicted)
          split at hevicted <;> cases ok_inj hevicted <;> cases ok_inj hadded <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases ok_inj hadded
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h1
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fields
      cases added with
      | none =>
        rw [← ok_inj h]
        exact ⟨⟨f1.trans a1, f2.trans a2, f3.trans a3, f4.trans a4, f5.trans a5⟩,
          f6.trans a6, f7.trans hn1⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := record_sack_recent_ack iR iM eR eM hc2
        obtain ⟨⟨d1, d2, d3, d4, d5⟩, d6, d7⟩ := refresh_ack iR iM eR eM h
        exact ⟨⟨d1.trans (b1.trans (f1.trans a1)), d2.trans (b2.trans (f2.trans a2)),
          d3.trans (b3.trans (f3.trans a3)), d4.trans (b4.trans (f4.trans a4)),
          d5.trans (b5.trans (f5.trans a5))⟩, d6.trans (b6.trans (f6.trans a6)),
          d7.trans (b7.trans (f7.trans hn1))⟩

private theorem reached_loop_nondecrease (rows : Slice assemble.Run) (len : Usize) :
    ∀ (fuel : Nat) (cur : U64) (gone : Usize) (last : U64) (used : Usize),
      len.val - gone.val ≤ fuel →
      assemble.reached_loop rows len cur gone = ok (last, used) → cur.val ≤ last.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone last used remaining run
    have done : ¬ gone < len := fun before => by
      have : gone.val < len.val := before
      omega
    unfold assemble.reached_loop at run
    simp only [done, ↓reduceIte] at run
    rw [← (Prod.mk.inj (ok_inj run)).1]
  | succ fuel ih =>
    intro cur gone last used remaining run
    unfold assemble.reached_loop at run
    split at run
    · rename_i before
      obtain ⟨row, -, run⟩ := bind_ok_inv run
      split at run
      · rw [← (Prod.mk.inj (ok_inj run)).1]
      · obtain ⟨next, hn, run⟩ := bind_ok_inv run
        obtain ⟨gone', hg, run⟩ := bind_ok_inv run
        have step : cur.val ≤ next.val := by
          split at hn
          · rename_i greater
            rw [← ok_inj hn]
            exact Nat.le_of_lt greater
          · rw [← ok_inj hn]
        have more : len.val - gone'.val ≤ fuel := by
          have := TcpLayerArrive.add_ok gone 1#usize gone' hg
          have : (1#usize).val = 1 := rfl
          have : gone.val < len.val := before
          omega
        exact step.trans (ih next gone' last used more run)
    · rw [← (Prod.mk.inj (ok_inj run)).1]

private theorem reached_nondecrease {runs runs' : assemble.Runs E} {next last : U64}
    (run : assemble.Runs.reached eR eM runs next = ok (last, runs')) : next.val ≤ last.val := by
  unfold assemble.Runs.reached at run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨⟨cursor, _⟩, _⟩, hcursor, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  rw [← (Prod.mk.inj (ok_inj run)).1]
  unfold assemble.reached at hcursor
  obtain ⟨⟨last', used⟩, hlp, hcursor⟩ := bind_ok_inv hcursor
  simp only [uncurry_apply_pair] at hcursor
  obtain ⟨⟨_, _⟩, -, hcursor⟩ := bind_ok_inv hcursor
  simp only [uncurry_apply_pair] at hcursor
  rw [← (Prod.mk.inj (Prod.mk.inj (ok_inj hcursor)).1).1]
  exact reached_loop_nondecrease _ _ _ _ _ last' used (Nat.le_refl _) hlp

/-- `join_early_held` and the delayed ACK: it owes an ACK and keeps the ACK bookkeeping, unless the
held runs reach the kept FIN (`KeptFin`), which `arrive_fin` takes and leaves the state
(`TcpLayerTopCloseArriveTextSpec.arrive_fin_fresh`); `stay` excludes that join: no FIN kept, or the
row (open, before the peer's FIN, edge within `LIMIT`) keeps its state. -/
theorem join_early_held_ack {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c')
    (stay : ¬ TcpLayerArrive.KeptFin c ∨
      ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ c.recv.fin = false ∧
        c.recv.edge.val ≤ seq.LIMIT.val ∧ c'.state = c.state)) :
    AckKeep c c' ∧ c'.ack_owed = true := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨last, runs⟩, hr, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_inv h
  have fields : AckKeep c row ∧ row.ack_owed = true ∧
      row.recv_cold.early_fin = c.recv_cold.early_fin ∧ row.recv.edge = c.recv.edge ∧
      row.recv.fin = c.recv.fin ∧ row.recv.next.val ≤ last.val := by
    split at hrow
    · simp only [lift, bind_ok] at hrow
      iterate 2 (obtain ⟨_, -, hrow⟩ := bind_ok_inv hrow)
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ row hrow
      exact ⟨AckKeep.refl _, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    · rw [← ok_inj hrow]
      exact ⟨AckKeep.refl _, rfl, rfl, rfl, rfl, reached_nondecrease eR eM hr⟩
  split at h
  · rename_i detected
    simp only [Bool.and_eq_true, decide_eq_true_eq, fields.2.2.1, fields.2.2.2.1] at detected
    have marker : last = c.incarnation.recv_cold.early_fin := detected.1
    have edge : last.val < c.incarnation.recv.edge.val := detected.2
    rcases stay with noKept | ⟨open_, fresh, edgeLim, same⟩
    · rw [marker] at edge
      exact False.elim (noKept ⟨by rw [← marker]; exact reached_nondecrease eR eM hr, edge⟩)
    · have rowState : row.state = c.state := fields.1.2.2.2.2
      have bound : row.recv.next.val < seq.LIMIT.val :=
        Nat.lt_of_le_of_lt fields.2.2.2.2.2 (Nat.lt_of_lt_of_le edge edgeLim)
      have moved := (TcpLayerTopCloseArriveTextSpec.arrive_fin_fresh iR iM eR eM
        (by rw [rowState]; exact open_) (fields.2.2.2.2.1.trans fresh) bound h).2.2
      exact False.elim (moved (same.trans rowState.symm))
  · rw [← ok_inj h]
    exact ⟨fields.1, fields.2.1⟩

/-- `text_taken` (RFC 9293 section 3.8.6.3, RFC 5681 section 4.2): it counts
the segment, owes an ACK now when the delay is zero or a segment was already
unacknowledged, else arms the delayed-ACK timer at `now + ack_delay_ms`
(capped below FAR) when it is not running. -/
theorem text_taken_arm {c d : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok d) :
    d.now = c.now ∧ d.ack_delay_ms = c.ack_delay_ms ∧ d.state = c.state ∧
    d.recv.next = c.recv.next ∧
    (c.ack_owed = true → d.ack_owed = true) ∧
    (d.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ d.timers.ack ≠ seq.FAR ∧
        d.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    0 < d.recv.unacknowledged.val ∧
    (0 < c.recv.unacknowledged.val → d.ack_owed = true) ∧
    (d.ack_owed = true ∨ d.timers.ack ≠ seq.FAR) := by
  obtain ⟨ao, unack, ackT, w, hd, hun, hao, hdue, -, hnew⟩ :=
    TcpLayerTopHandshakeSynRecvSpecs.text_taken_spec iR iM eR eM c
  have himm : 0 < c.recv.unacknowledged.val → d.ack_owed = true := by
    intro hpos
    unfold arrive.Conn.text_taken at h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← ok_inj h]
    · rename_i hcond
      exfalso
      apply hcond
      have hv := sat_add_u8_val c.recv.unacknowledged 1#u8
      have h1 : (1#u8).val = 1 := rfl
      have hmax : U8.max = 255 := by scalar_tac
      have hge : core.num.U8.saturating_add c.recv.unacknowledged 1#u8 >= 2#u8 := by
        show (2#u8).val ≤ (core.num.U8.saturating_add c.recv.unacknowledged 1#u8).val
        rw [hv, h1, hmax]
        have h2 : (2#u8).val = 2 := rfl
        rw [h2]; omega
      simp [hge]
  rw [h] at hd
  obtain rfl := ok_inj hd
  refine ⟨rfl, rfl, rfl, rfl, hao, ?_, ?_, himm, ?_⟩
  · by_cases hq : ackT = c.timers.ack
    · exact Or.inl hq
    · exact Or.inr (hnew hq)
  · show 0 < unack.val
    rw [hun]
    have : U8.max = 255 := by scalar_tac
    omega
  · rcases hdue with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1

/-- `take_text` and the delayed ACK: it keeps the clock, the delay and the
state; an ACK owed stays owed; the delayed-ACK timer stays or, when it was
not running, is armed at `now + ack_delay_ms`; a running timer still has an
unacknowledged segment; and when RCV.NXT moves, an ACK is owed or the timer
was armed (`text_taken`, or `join_early_held`, or `hold_early`). `hU` is
`RowMatchesInc.ack_timer_unacked` of the row it starts from. -/
theorem take_text_arm {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (stay : ¬ TcpLayerArrive.KeptFin c ∨
      ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧ c.recv.fin = false ∧
        c.recv.edge.val ≤ seq.LIMIT.val ∧ c'.state = c.state))
    (hU : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val)
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    c'.now = c.now ∧ c'.ack_delay_ms = c.ack_delay_ms ∧ c'.state = c.state ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := hold_early_ack iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]
    refine ⟨a3, a4, a5, fun _ => a6, Or.inl (by rw [a1]), ?_, fun hn => absurd a7 hn⟩
    intro hne; rw [a2]; rw [a1] at hne; exact hU hne
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]
      exact ⟨rfl, rfl, rfl, fun _ => rfl, Or.inl rfl, hU, fun hn => absurd rfl hn⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c2', hc2', h'⟩ := bind_ok_inv h
      have takenState : c'.state = c1.state := by
        rw [← (Prod.mk.inj (ok_inj h')).2]
        exact (text_taken_arm iR iM eR eM hc2').2.2.1
      have h1 : AckKeep c c1 ∧ (c.ack_owed = true → c1.ack_owed = true) := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨AckKeep.refl _, id⟩
        · iterate 4 (obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1)
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := write_uncovered_ack iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨next, hnext, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : AckKeep c c3 ∧ (c.ack_owed = true → c3.ack_owed = true) := by
            split at hc3
            · rw [← ok_inj hc3]
              exact ⟨⟨a1, a2, a3, a4, a5⟩, fun hh => by rw [← hh]; exact a6⟩
            · have frame := TcpLayerArrive.write_uncovered_frame iR iM eR eM _ c2 _ _ hc2
              have cold := TcpLayerArrive.write_uncovered_recv_cold iR iM eR eM _ c2 _ _ hc2
              have nextLower : c.recv.next.val ≤ next.val := by
                have sum := TcpLayerArrive.add_ok _ _ _ hnext
                change next.val = c2.recv.next.val + _ at sum
                have cursor : c2.recv.next = c.recv.next := frame.1
                rw [cursor] at sum
                omega
              have c1eq : c1 = c3 := by
                rw [← (Prod.mk.inj (ok_inj hc1)).1]
              have stay2 : ¬ TcpLayerArrive.KeptFin { c2 with incarnation.recv.next := next } ∨
                  (({ c2 with incarnation.recv.next := next } : conn.Conn B E).state = .Established ∨
                    ({ c2 with incarnation.recv.next := next } : conn.Conn B E).state = .FinWait1 ∨
                    ({ c2 with incarnation.recv.next := next } : conn.Conn B E).state = .FinWait2) ∧
                  ({ c2 with incarnation.recv.next := next } : conn.Conn B E).recv.fin = false ∧
                  ({ c2 with incarnation.recv.next := next } : conn.Conn B E).recv.edge.val ≤
                    seq.LIMIT.val ∧
                  c3.state = ({ c2 with incarnation.recv.next := next } : conn.Conn B E).state := by
                have edge : c2.recv.edge = c.recv.edge := frame.2.2.2.1
                have state2 : c2.state = c.state := frame.2.2.2.2
                have fin2 : c2.recv.fin = c.recv.fin := frame.2.2.1
                rcases stay with noKept | ⟨open_, fresh, edgeLim, same⟩
                · refine Or.inl ?_
                  rintro ⟨lower, upper⟩
                  apply noKept
                  change c2.recv_cold = c.recv_cold at cold
                  change next.val ≤ c2.recv_cold.early_fin.val at lower
                  change c2.recv_cold.early_fin.val < c2.recv.edge.val at upper
                  rw [cold] at lower
                  rw [cold, edge] at upper
                  exact ⟨nextLower.trans lower, upper⟩
                · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
                  · show c2.state = _ ∨ c2.state = _ ∨ c2.state = _
                    rw [state2]; exact open_
                  · show c2.recv.fin = false
                    rw [fin2]; exact fresh
                  · show c2.recv.edge.val ≤ _
                    rw [edge]; exact edgeLim
                  · show c3.state = c2.state
                    rw [state2, ← c1eq, ← takenState]; exact same
              obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ := join_early_held_ack iR iM eR eM hc3 stay2
              exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩,
                fun _ => b6⟩
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact h3
      rw [← (Prod.mk.inj (ok_inj h')).2]
      obtain ⟨t1, t2, t3, -, t5, t6, t7, t8, t9⟩ := text_taken_arm iR iM eR eM hc2'
      obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6⟩ := h1
      have ek : c1.timers.ack = c.timers.ack := by rw [k1]
      refine ⟨t1.trans k3, t2.trans k4, t3.trans k5, fun hh => t5 (k6 hh), ?_,
        fun _ => t7, ?_⟩
      · rcases t6 with e | ⟨e1, e2, e3⟩
        · exact Or.inl (e.trans ek)
        · refine Or.inr ⟨by rw [← ek]; exact e1, e2, ?_⟩
          rw [e3]; show min (c1.now.val + c1.ack_delay_ms.val) _ = _; rw [k3, k4]
      · intro _
        by_cases hf : c.timers.ack = seq.FAR
        · rcases t9 with e | e
          · exact Or.inl e
          · exact Or.inr (by rw [hf]; exact e)
        · exact Or.inl (t8 (by show 0 < c1.recv.unacknowledged.val; rw [k2]; exact hU hf))

/-- `reset` on a row outside SYN-RECEIVED closes it (RFC 9293 section
3.10.7.4: the connection is aborted; no saved TIME-WAIT and no LISTEN to
return to). `reset` reads the state only to tell SYN-RECEIVED apart. -/
theorem reset_closed_of_ne {c d : conn.Conn B E} (hst : c.state ≠ .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM c = ok d) : d.state = .Closed := by
  have hst' : c.incarnation.state ≠ .SynReceived := hst
  have e := TcpLayerArrive.reset_state iR iM eR eM c d h
  change d.incarnation.state = .Closed
  rw [e]
  unfold TcpLayerArrive.resetStateAfter
  split
  · exfalso; apply hst'; assumption
  · exfalso; apply hst'; assumption
  · rfl

/-- `reset` on an ESTABLISHED row closes it (`reset_closed_of_ne`). -/
theorem reset_closed {c d : conn.Conn B E} (hst : c.state = .Established)
    (h : arrive.Conn.reset iR iM eR eM c = ok d) : d.state = .Closed :=
  reset_closed_of_ne iR iM eR eM (by rw [hst]; intro h; cases h) h

/-- `reset` leaves no row ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: CLOSED, LISTEN or a restored
TIME-WAIT (`TcpLayerArrive.resetStateAfter`). -/
theorem reset_not_open {c d : conn.Conn B E} (h : arrive.Conn.reset iR iM eR eM c = ok d) :
    ¬ (d.state = .Established ∨ d.state = .FinWait1 ∨ d.state = .FinWait2) := by
  have e := TcpLayerArrive.reset_state iR iM eR eM c d h
  have notOpen : ∀ st : conn.State, (st = .Closed ∨ st = .Listen ∨ st = .TimeWait) →
      ¬ (st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2) := by
    rintro st (rfl | rfl | rfl) (h0 | h0 | h0) <;> cases h0
  have restored : ∀ o : Option conn.Incarnation,
      (o.map (fun saved => TcpLayerTier1.restoredTimeWaitState saved c.now)).getD .Closed = .Closed ∨
      (o.map (fun saved => TcpLayerTier1.restoredTimeWaitState saved c.now)).getD .Closed =
        .Listen ∨
      (o.map (fun saved => TcpLayerTier1.restoredTimeWaitState saved c.now)).getD .Closed =
        .TimeWait := by
    intro o
    cases o with
    | none => exact Or.inl rfl
    | some sv =>
      simp only [Option.map_some, Option.getD_some]
      unfold TcpLayerTier1.restoredTimeWaitState
      split
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  change ¬ (d.incarnation.state = _ ∨ d.incarnation.state = _ ∨ d.incarnation.state = _)
  rw [e]
  apply notOpen
  unfold TcpLayerArrive.resetStateAfter
  dsimp only
  split
  · split
    · exact restored _
    · exact Or.inr (Or.inl rfl)
  · split
    · exact restored _
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- `arrive_text` and the delayed ACK on a row in a state that takes text
(ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2: `arrive_text`'s state match) and a
segment without FIN that does not close the row: the facts of `take_text_arm`
(`note_urgent` and the text stage's other branches keep the bookkeeping;
an ACK owed stays owed). -/
theorem arrive_text_arm_open {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (stay : ¬ TcpLayerArrive.KeptFin c ∨
      (c.recv.fin = false ∧ c.recv.edge.val ≤ seq.LIMIT.val ∧ c'.state = c.state))
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (hU : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state ≠ .Closed) :
    c'.now = c.now ∧ c'.ack_delay_ms = c.ack_delay_ms ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) := by
  have hne : c.state ≠ .SynReceived := by
    rcases hst with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s0, tt⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ : s0 = c.incarnation.state ∧ tt = true := by
    rcases hst with e | e | e <;> change c.incarnation.state = _ at e <;> rw [e] at hsb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb) <;> exact ⟨e.symm, rfl⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : AckKeep c c1 ∧ c1.ack_owed = c.ack_owed ∧ c1.recv.next = c.recv.next := by
    split at hc1
    · obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ := note_urgent_ack iR iM eR eM hc1
      exact ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩
    · rw [← ok_inj hc1]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6, k7⟩ := h1
  have k1' : c1.timers.ack = c.timers.ack := by rw [k1]
  have hU1 : c1.timers.ack ≠ seq.FAR → 0 < c1.recv.unacknowledged.val := by
    rw [k1', k2]; exact hU
  have noStage : ¬ TcpLayerArrive.KeptFin c → ¬ TcpLayerArrive.KeptFin c1 := by
    intro noKept
    split at hc1
    · have edge := (TcpLayerArrive.note_urgent_frame iR iM eR eM _ c1 _ _ hc1).2.1
      have marker := TcpLayerArrive.note_urgent_early_fin iR iM eR eM _ c1 _ _ hc1
      unfold TcpLayerArrive.KeptFin at *
      change c1.incarnation.recv.next = c.incarnation.recv.next at k7
      rw [k7, edge, marker]
      exact noKept
    · rw [← ok_inj hc1]
      exact noKept
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  -- The row the text stage leaves is the row `arrive_text` returns, or `reset` of it.
  have tailState : c'.state = c2.state ∨
      ¬ (c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2) := by
    obtain ⟨bf, hbf, h⟩ := bind_ok_inv h
    rw [TcpLayerArrive.has_fin, hfinF] at hbf
    obtain rfl := ok_inj hbf
    obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hc3
    obtain rfl := ok_inj hc3
    split at h
    · exact Or.inr (reset_not_open iR iM eR eM h)
    · rw [← ok_inj h]; exact Or.inl rfl
  have k8 : c1.recv.fin = c.recv.fin ∧ c1.recv.edge = c.recv.edge := by
    split at hc1
    · have frame := TcpLayerArrive.note_urgent_frame iR iM eR eM _ c1 _ _ hc1
      exact ⟨frame.2.2.2.2.1, frame.2.1⟩
    · rw [← ok_inj hc1]; exact ⟨rfl, rfl⟩
  have stage1 : ¬ TcpLayerArrive.KeptFin c1 ∨
      ((c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2) ∧ c1.recv.fin = false ∧
        c1.recv.edge.val ≤ seq.LIMIT.val ∧ c2.state = c1.state) := by
    rcases stay with noKept | ⟨fresh, edgeLim, same⟩
    · exact Or.inl (noStage noKept)
    · refine Or.inr ⟨by rw [k5]; exact hst, by rw [k8.1]; exact fresh,
        by rw [k8.2]; exact edgeLim, ?_⟩
      rcases tailState with e | e
      · rw [← e, same, k5]
      · exact absurd (by rw [same]; exact hst) e
  have h2 : c2.now = c1.now ∧ c2.ack_delay_ms = c1.ack_delay_ms ∧
      (c1.ack_owed = true → c2.ack_owed = true) ∧
      (c2.timers.ack = c1.timers.ack ∨
        (c1.timers.ack = seq.FAR ∧ c2.timers.ack ≠ seq.FAR ∧
          c2.timers.ack.val = min (c1.now.val + c1.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
      (c2.timers.ack ≠ seq.FAR → 0 < c2.recv.unacknowledged.val) ∧
      (c2.recv.next ≠ c1.recv.next → c2.ack_owed = true ∨ c2.timers.ack ≠ c1.timers.ack) ∧
      c2.state = c1.state := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := take_text_arm iR iM eR eM (by
          rcases stage1 with n | ⟨a, b, d, e⟩
          · exact Or.inl n
          · exact Or.inr ⟨a, b, d, by rw [(Prod.mk.inj (ok_inj hc2)).1]; exact e⟩) hU1 hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨t1, t2, t4, t5, t6, t7, t3⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨rfl, rfl, id, Or.inl rfl, hU1, fun hn => absurd rfl hn, rfl⟩
    · split at hc2
      · obtain ⟨⟨b2, _⟩, hb, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have hmono : c1.ack_owed = true → b2 = true := by
          intro ha
          split at hb
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hb); exact ha
          · obtain ⟨_, -, hb⟩ := bind_ok_inv hb
            obtain ⟨b5, hb5, hb⟩ := bind_ok_inv hb
            obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hb)
            split at hb5
            · exact (ok_inj hb5).symm
            · rw [← ok_inj hb5]; exact ha
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨rfl, rfl, hmono, Or.inl rfl, hU1, fun hn => absurd rfl hn, rfl⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨rfl, rfl, id, Or.inl rfl, hU1, fun hn => absurd rfl hn, rfl⟩
  have h2st : c2.state = c1.state := h2.2.2.2.2.2.2
  obtain ⟨bf, hbf, h⟩ := bind_ok_inv h
  rw [TcpLayerArrive.has_fin, hfinF] at hbf
  obtain rfl := ok_inj hbf
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hc3
  obtain rfl := ok_inj hc3
  split at h
  · exfalso
    exact hst' (reset_closed_of_ne iR iM eR eM (by rw [h2st, k5]; exact hne) h)
  · rw [← ok_inj h]
    obtain ⟨t1, t2, t3, t4, t5, t6, -⟩ := h2
    refine ⟨t1.trans k3, t2.trans k4, fun hh => t3 (by rw [k6]; exact hh), ?_, t5, ?_⟩
    · rcases t4 with e | ⟨e1, e2, e3⟩
      · exact Or.inl (e.trans k1')
      · exact Or.inr ⟨by rw [← k1']; exact e1, e2, by rw [e3, k3, k4]⟩
    · intro hn
      rcases t6 (by rw [k7]; exact hn) with e | e
      · exact Or.inl e
      · exact Or.inr (by rw [← k1']; exact e)

/-- `arrive_text_arm_open` on an ESTABLISHED row that the run leaves
ESTABLISHED. -/
theorem arrive_text_arm {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (stay : ¬ TcpLayerArrive.KeptFin c ∨ (c.recv.fin = false ∧ c.recv.edge.val ≤ seq.LIMIT.val))
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (hU : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state = c.state) :
    c'.now = c.now ∧ c'.ack_delay_ms = c.ack_delay_ms ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) :=
  arrive_text_arm_open iR iM eR eM hst
    (stay.imp id (fun ⟨fresh, edgeLim⟩ => ⟨fresh, edgeLim, hst'⟩)) hfinF hU h
    (by rw [hst']; rcases hst with e | e | e <;> rw [e] <;> intro hh <;> cases hh)

end TextArm

section SliceArm

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The delayed ACK on the slice's run (RFC 9293 section 3.8.6.3, RFC 5681
section 4.2): for the row `c'` it leaves from `c`, an ACK `c` owed is owed
and flagged in `owes`; the delayed-ACK timer is `c`'s or, when `c`'s was not
running, newly armed at `now + ack_delay_ms`; a running timer still has an
unacknowledged segment; and when RCV.NXT moved, an ACK is owed and flagged,
or the timer was newly armed. `arrive_ack_with` leaves the delayed-ACK timer
as it was (`arrive_ack_with_sync_total_persist_spec`). -/
theorem go_slice_arm (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.state = c.state ∧
    (c'.ack_owed = true → c'.owes = true) ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = false := by rw [← hfl]; exact hfin
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, -, hackk, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hack_timer : c2.timers.ack = c.timers.ack :=
    hackk (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh) (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -, -, -, -, -, -, -, -, -, -, h2delay, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hfa⟩ := hin2 hrange
  have h2ack : c2.ack_owed = c.ack_owed :=
    bool_cases (fun h => (hfa.1 h).2.2.2.1) (fun h =>
      ((hfa.2 h).2.2.2 (hkf1.not_finWait1 hlift h)
        (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh) (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)).2.2.2.1)
  -- `heard`, `note_timestamp` and the ECN steps keep the delayed-ACK bookkeeping.
  obtain ⟨c3', hc3', hc3eq, -, h3ack, -, -⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.ack_owed = c2.ack_owed ∧ c3.ack_delay_ms = c2.ack_delay_ms := by
    rw [hc3eq]; exact ⟨rfl, rfl⟩
  have h43 : c4.ack_owed = c3.ack_owed ∧ c4.ack_delay_ms = c3.ack_delay_ms ∧
      c4.timers = c3.timers := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by
            change c3.recv.next.val < seq.LIMIT.val
            have receive : c3.recv = c.recv := by rw [hc3eq]; exact h2recv
            rw [receive]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl⟩
  have h54 : c5.ack_owed = c4.ack_owed ∧ c5.ack_delay_ms = c4.ack_delay_ms ∧
      c5.timers = c4.timers := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl⟩
  have e5ack : c5.ack_owed = c.ack_owed := by rw [h54.1, h43.1, h3.1, h2ack]
  have e5delay : c5.ack_delay_ms = c.ack_delay_ms := by rw [h54.2.1, h43.2.1, h3.2, h2delay]
  have e5timer : c5.timers.ack = c.timers.ack := by rw [h54.2.2, h43.2.2, h3ack, hack_timer]
  have e5unack : c5.recv.unacknowledged = c.recv.unacknowledged := by rw [h5recv]
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hU5 : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val := by
    rw [e5timer, e5unack]; exact hm.ack_timer_unacked hft hnss
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hrunsMin := hruns
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hfin'
  obtain ⟨h6st, a3, a4, a5, a6⟩ : c6.state = c.state ∧
      (c5.ack_owed = true → c6.ack_owed = true) ∧
      (c6.timers.ack = c5.timers.ack ∨
        (c5.timers.ack = seq.FAR ∧ c6.timers.ack ≠ seq.FAR ∧
          c6.timers.ack.val = min (c5.now.val + c5.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
      (c6.timers.ack ≠ seq.FAR → 0 < c6.recv.unacknowledged.val) ∧
      (c6.recv.next ≠ c5.recv.next → c6.ack_owed = true ∨ c6.timers.ack ≠ c5.timers.ack) := by
    rcases hgeometry with hnoKept | ⟨kept, position, textPosition, liftedStart, textStart,
      inOrder, hasText, cap⟩ | third
    · have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
        change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val)
        rw [h5recv, stageFin]
        exact hnoKept
      obtain ⟨c6', hc6', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
        (by rw [h5st]; exact hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom)
        (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
        (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
      rw [hc6] at hc6'
      obtain rfl := TcpLayerArrive.ok_inj hc6'
      dsimp only [ArriveTextOpenPost] at hpost
      obtain ⟨heq, -⟩ := hpost
      have h6st : c6.state = c.state := by rw [heq]; exact h5st
      obtain ⟨-, -, a3, a4, a5, a6⟩ := arrive_text_arm iR iM eR eM (by rw [h5st]; exact hest) (Or.inl noKept) hfin' hU5 hc6 (h6st.trans h5st.symm)
      exact ⟨h6st, a3, a4, a5, a6⟩
    · -- A retained FIN and in-order text that stops before the FIN's run: the row stays
      -- ESTABLISHED (`arrive_text_inorder_keeps_pending_fin`), so the held runs do not join the FIN.
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      have stops : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE
          c5 sg textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
        rw [h5recv, stageRing, stageRuns, stageFin]
        exact cap
      have mask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
        (hc5a hA) hc5b
      obtain ⟨-, -, -, -, -, -, h6st, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
          (by rw [h5st]; exact hest) mask (by rw [stageRing]; exact hwf)
          (by rw [stageRuns, h5recv, stageRing]; exact hrunsMin)
          (by rw [h5recv]; exact hrfin) keptC5 (by rw [h5recv]; exact hedge)
          (by rw [h5recv]; exact liftedStart) textStart (by rw [h5recv]; exact inOrder)
          (by rw [h5recv]; exact hasText) hfin0 hbytes hc6 (Or.inr stops)
      obtain ⟨-, -, a3, a4, a5, a6⟩ := arrive_text_arm iR iM eR eM (by rw [h5st]; exact hest)
        (Or.inr ⟨by rw [h5recv]; exact hrfin, by rw [h5recv]; exact Nat.le_of_lt hedge⟩)
        hfin' hU5 hc6 h6st
      exact ⟨h6st.trans h5st, a3, a4, a5, a6⟩
    · obtain ⟨-, shape, -, -⟩ := kept_fin_empty_text lwB h5recv (by rw [h5st]; exact hest) hle hedge
        hsyn0 hfin0 (by rw [stageRing]; exact hwf) hrfin third hc6
      have st6 : c6.state = c5.state := by rw [shape]
      have ack6 : c6.ack_owed = c5.ack_owed := by rw [shape]
      have tack6 : c6.timers.ack = c5.timers.ack := by rw [shape]
      have unack6 : c6.recv.unacknowledged = c5.recv.unacknowledged := by rw [shape]
      have next6 : c6.recv.next = c5.recv.next := by rw [shape]
      exact ⟨st6.trans h5st, fun h => by rw [ack6]; exact h, Or.inl tack6,
        fun h => by rw [unack6]; exact hU5 (by rw [← tack6]; exact h), fun h => absurd next6 h⟩
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  have howes : c6.ack_owed = true → (c6.owes || tailOwes c6 u) = true := by
    intro ha; simp [tailOwes, ha]
  refine ⟨h6st, howes, fun hh => a3 (by rw [e5ack]; exact hh), ?_, a5, ?_⟩
  · rcases a4 with e | ⟨e1, e2, e3⟩
    · exact Or.inl (e.trans e5timer)
    · exact Or.inr ⟨by rw [← e5timer]; exact e1, e2, by rw [e3, h5now, e5delay]⟩
  · intro hn
    rcases a6 (by rw [h5recv]; exact hn) with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [← e5timer]; exact e)

end SliceArm

section SliceArmHost

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralProcEvs
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- The ACK clauses of `ProcRowOk` for the processed row of the slice: the
delayed-ACK deadline of every received segment that needs an ACK
(`ack_deadline_armed`, RFC 9293 section 3.8.6.3: within 500 ms, or owed now)
and the delayed-ACK timer's unacknowledged segment (`ack_timer_unacked`),
for the row `c'` the run leaves and the record's new last log with the
arrival. The arrival's own entry: when it moves RCV.NXT (`needsAck`),
`arrive_text` owes the ACK or arms the timer at `now + ack_delay_ms`
(`go_slice_arm`), and `ack_delay_ms ≤ 200` (`RowsInv.slot_wf`). The older
entries keep the deadline `DueInv` gave them. -/
theorem goStep_slice_ack_armed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l) (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (m : RecvMore) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c).toList) samp
    let inc' := procInc inc [Entry.received x m]
    let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m]
    (∀ idx rx, inc'.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc'.agreed (inc'.proto.take idx) rx = true →
      (∀ k tx, idx < k → inc'.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc'.agreed (inc'.proto.take idx) rx tx = false) →
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent ∧
      ((c'.ack_owed = true ∧ c'.owes = true) ∨
       (c'.ack_owed = true ∧ (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
         (AckDeferredBelow l' (slotRecordId at_ c') rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s'.clock.val)) ∨
       (c'.timers.ack ≠ seq.FAR ∧ c'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))) ∧
    (HasFourTuple c'.state → c'.state ≠ .SynSent → c'.timers.ack ≠ seq.FAR →
      0 < c'.recv.unacknowledged.val) := by
  intro x inc' l'
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hdelay : c.ack_delay_ms.val ≤ 200 := hwf.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -, -, -, -, -,
    -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ :=
    go_slice_arm (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle
      (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd
      hbytes
  -- RCV.NXT after the text stage, against the log with the arrival.
  obtain ⟨c5, c6, -, -, -, hx, hcl, hncl⟩ := goStep_slice_recv_tail hRows hslot hmatch0 env hrecv
    hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp hsamp
  obtain ⟨-, hrcv6, -, -, -, -, -, -⟩ := hx
  have h6open : c6.state ≠ .Closed := by
    intro h0
    have e := hcl h0
    rw [e, h0] at a0
    rcases hest with e' | e' | e' <;> rw [e'] at a0 <;> cases a0
  obtain ⟨u, -, hc'⟩ := hncl h6open
  have early : c'.early = c6.early := by rw [hc']
  have hrecv' : c'.recv = c6.recv := by rw [hc']
  have hx6 : openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c).toList) samp = x := by
    show _ = openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c).toList) samp
    rw [early]
  rw [hx6] at hrcv6
  obtain ⟨rs', hrs', hrs'n, -⟩ := hrcv6
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show (procInc inc [Entry.received x m]).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : inc'.agreed = inc.agreed := rfl
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hst' : c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent := by
    rw [a0]
    exact ⟨TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closed hest,
      TcpLayerTopDataGeneralGoTakesText.TakesText.ne_listen hest,
      TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest⟩
  refine ⟨?_, fun _ _ => a4⟩
  intro idx rx hidx hneed hnoack
  rw [hproto] at hidx hneed hnoack
  rw [hagr] at hneed hnoack
  refine ⟨hst'.1, hst'.2.1, hst'.2.2, ?_⟩
  by_cases hlt : idx < inc.proto.length
  · -- An older entry keeps its deadline.
    rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneed hnoack
    have hnoack' : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
      intro k tx hk hkt
      have hk' : k < inc.proto.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hkt
        cases hkt
      apply hnoack k tx hk
      rw [List.getElem?_append_left hk']; exact hkt
    obtain ⟨-, -, -, hd⟩ := hDue.ack_deadline_armed at_ c inc idx rx hact hidx hneed hnoack'
    rcases hd with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ht, hlt'⟩
    · exact Or.inl ⟨a2 ha, a1 (a2 ha)⟩
    · exact Or.inl ⟨a2 ha, a1 (a2 ha)⟩
    · rcases a3 with e | ⟨e1, -⟩
      · exact Or.inr (Or.inr ⟨by rw [e]; exact ht, by rw [e]; exact hlt'⟩)
      · exact absurd e1 ht
  · -- The arrival itself.
    have hidx' : idx = inc.proto.length := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hidx
      cases hidx
    subst hidx'
    rw [List.getElem?_append_right (Nat.le_refl _)] at hidx
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq]
      at hidx
    subst hidx
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hneed
    -- `needsAck`: RCV.NXT moved.
    have hmoved : c'.recv.next ≠ c.recv.next := by
      intro heq
      have hrs := env.rcv
      have hrsn := env.rcv_next
      have hstep : receiveState inc.agreed (inc.proto ++ [.received x]) =
          receiveStep inc.agreed (receiveState inc.agreed inc.proto) (inc.proto, .received x) := by
        unfold receiveState
        rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append]
        rfl
      unfold needsAck at hneed
      rw [hrs] at hneed hstep
      rw [hstep] at hrs'
      simp only [receiveStep] at hrs'
      cases hq : receiveArrival inc.agreed inc.proto (some rs) x with
      | none => rw [hq] at hneed; simp at hneed
      | some q =>
        rw [hq] at hneed hrs'
        simp only [Option.map_some, Option.some.injEq] at hrs'
        subst hrs'
        simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at hneed
        have h1 := hneed.2
        rw [hrsn] at h1
        have h2 : q.next = UInt32.ofNat c'.recv.next.val := by
          rw [hrecv']; exact hrs'n
        rw [h2, heq] at h1
        simp [rxRcvNxt, TcpProtoSpec.SendStream.lt32_self] at h1
    rcases a5 hmoved with e | e
    · exact Or.inl ⟨e, a1 e⟩
    · rcases a3 with e' | ⟨-, e2, e3⟩
      · exact absurd e' e
      · refine Or.inr (Or.inr ⟨e2, ?_⟩)
        rw [e3]
        show _ < c.now.val + ackDelayMs
        unfold ackDelayMs
        omega

end SliceArmHost

section SliceRow

theorem connRtoU64_val_far {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    (TcpLayerTopCloseSpec.connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val :=
  TcpLayerTopCloseArriveSpec.connRtoU64_val_far c

/-- The retransmission deadline now + RTO, saturating at `seq.FAR`, that
`handle_ece` arms (RFC 3168 section 6.1.2, cwnd at one segment) is finite,
or `seq.FAR` lies within now + max(1000, RTO). -/
theorem rto_deadline_armed {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) ≠ seq.FAR ∨
      seq.FAR.val ≤ c.now.val + max 1000 c.rtt.rto.val := by
  by_cases hfin : core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) = seq.FAR
  · right
    have hv := congrArg UScalar.val hfin
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, connRtoU64_val_far] at hv
    have := Nat.le_max_right 1000 c.rtt.rto.val
    omega
  · exact Or.inl hfin

/-- Saturating a bounded RTO puts the current clock in its upper half. -/
theorem rto_deadline_near_max {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (rtoBound : row.rtt.rto.val ≤ 60000)
    (saturated : core.num.U64.saturating_add row.now (TcpLayerTopCloseSpec.connRtoU64 row) = seq.FAR) :
    seq.FAR.val / 2 ≤ row.now.val :=
  rto_clock_near_max rtoBound ((rto_deadline_armed row).resolve_left (fun finite => finite saturated))

theorem ack_rto_armed_at_host {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {oldClock newClock : U64} (armed : TcpLayerTopCloseArriveAckSpec.AckRtoArmed before after)
    (prior : EcnHoldClock before oldClock)
    (four : HasFourTuple before.state) (live : before.state ≠ .TimeWait)
    (rtoBound : before.rtt.rto.val ≤ 60000)
    (clockMono : oldClock.val ≤ newClock.val)
    (beforeClock : before.now.val ≤ newClock.val) (afterClock : after.now.val ≤ newClock.val) :
    after.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock after newClock := by
  rcases armed with finite | allocated | ⟨held, source⟩
  · exact Or.inl finite
  · exact Or.inr (Or.inl (allocated.trans (Nat.add_le_add_right afterClock _)))
  · refine Or.inr (Or.inr ⟨held, ?_⟩)
    rcases source with ⟨oldHeld, oldFar⟩ | oldAllocation
    · exact (prior four live oldHeld oldFar).trans clockMono
    · exact (rto_deadline_near_max rtoBound oldAllocation).trans beforeClock

theorem ack_hold_source_at_host {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {oldClock newClock : U64} (source : TcpLayerTopCloseArriveAckSpec.AckHoldSource before after)
    (prior : EcnHoldClock before oldClock)
    (four : HasFourTuple before.state) (live : before.state ≠ .TimeWait)
    (beforeRto : before.rtt.rto.val ≤ 60000) (afterRto : after.rtt.rto.val ≤ 60000)
    (clockMono : oldClock.val ≤ newClock.val)
    (beforeClock : before.now.val ≤ newClock.val) (afterClock : after.now.val ≤ newClock.val) :
    EcnHoldClock after newClock := by
  intro _ _ held far
  rcases source held far with original | allocated
  · rcases original with ⟨oldHeld, oldFar⟩ | oldAllocation
    · exact (prior four live oldHeld oldFar).trans clockMono
    · exact (rto_deadline_near_max beforeRto oldAllocation).trans beforeClock
  · exact (rto_clock_near_max afterRto allocated).trans afterClock

#print axioms rto_deadline_armed

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopFrame (Fld rowMatchesInc_ofFields)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

end SliceRow

end TcpLayerTopDataGeneralGo
