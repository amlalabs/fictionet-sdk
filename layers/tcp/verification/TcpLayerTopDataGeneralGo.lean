import TcpLayerTopDataGeneralProcHost
import TcpLayerTopDataGeneralClassifyRun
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
import TcpLayerTopCloseArriveSpec
import TcpLayerTopCloseArriveSyncSpec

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
  `RecvMore`) are named hypotheses. `GoStep`, `goStep_slice_take` and
  `goStep_slice_procRowOk` take the decode `Tcp.take_general` runs on
  `bytes`; `segRel_of_take` gives `SegRel` and the payload bounds from it.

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
* `goStep_slice_procRowOk`: `ProcRowOk` from those, with every other clause
  a named premise.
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
        ∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true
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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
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
  · rw [hhdr, hh0, hurg]
    exact UInt16.toNat_ofNat_of_lt' (by simpa using decoded.fields.urgent.hBounds)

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

section GoTail

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)

private theorem stamps_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match c.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = c.agreed.stamps ∧ b = (match c.agreed.stamps with | .On => true | .Off => false) := by
  cases hst : c.agreed.stamps <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); exact ⟨e.1.symm, by simp [e.2]⟩)

private theorem ecn_match_eq {B E : Type} (c : conn.Conn B E) (e : conn.Ecn) (b : Bool)
    (h : (match c.agreed.ecn with
          | conn.Ecn.Off => (ok (conn.Ecn.Off, false) : Result (conn.Ecn × Bool))
          | conn.Ecn.On => ok (conn.Ecn.On, true)) = ok (e, b)) :
    e = c.agreed.ecn ∧ (b = true ↔ c.agreed.ecn = .On) := by
  cases hst : c.agreed.ecn <;> simp only [hst] at h <;>
    (have e' := Prod.mk.inj (ok_inj h); refine ⟨e'.1.symm, ?_⟩; rw [← e'.2]; simp)

private theorem step_match_eq (step : arrive.Step) (b : Bool)
    (h : (match step with
          | arrive.Step.Go => (ok true : Result Bool)
          | arrive.Step.Drop => ok false
          | arrive.Step.Reset _ => ok false) = ok b) :
    (b = true ↔ step = .Go) := by
  cases step <;> simp only at h <;> rw [← ok_inj h] <;> simp

private theorem ite_t {α : Type} {p : Bool} {a b : α} (h : p = true) :
    (if p = true then a else b) = a := by rw [h]; rfl

private theorem ite_f {α : Type} {p : Bool} {a b : α} (h : p = false) :
    (if p = true then a else b) = b := by rw [h]; rfl

private theorem cond_false_of (P acc syn ack urg w0 e1 e2 : Bool)
    (hp : P = false)
    (hgo : acc = true ∨ ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = true) :
    (P || (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true))) = false := by
  subst hp
  revert hgo
  cases acc <;> cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;>
    decide

/-- ECN is on (`agreed.ecn`). -/
def ecnB (e : conn.Ecn) : Bool := match e with | .On => true | .Off => false

private theorem ecn_bool_eq {e : conn.Ecn} {b : Bool} (h : b = true ↔ e = .On) : b = ecnB e := by
  cases b <;> cases e
  · rfl
  · exact absurd rfl (fun hh => Bool.false_ne_true (h.mpr hh))
  · exact absurd (h.mp rfl) (fun hh => by cases hh)
  · rfl

private theorem state_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match c.state with
          | conn.State.Closed => (ok (conn.State.Closed, true) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b)) :
    s = c.state ∧ (b = true ↔ c.state = .Closed) := by
  cases hst : c.state <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem fin_match_eq {B E : Type} (c : conn.Conn B E) (f : conn.Fin) (b : Bool)
    (h : (match c.send.fin with
          | conn.Fin.None => (ok (conn.Fin.None, true) : Result (conn.Fin × Bool))
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (c.send.fin, false)) = ok (f, b)) :
    f = c.send.fin ∧ b = (match c.send.fin with | .None => true | _ => false) := by
  cases hst : c.send.fin <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem resend_match_eq {B E : Type} (c : conn.Conn B E) (r : conn.Resend) (b : Bool)
    (h : (match c.resend with
          | conn.Resend.No => (ok (conn.Resend.No, true) : Result (conn.Resend × Bool))
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b)) :
    r = c.resend ∧ b = (match c.resend with | .No => true | _ => false) := by
  cases hst : c.resend <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

private theorem ka_match_eq {B E : Type} (c : conn.Conn B E) (k : conn.KeepAlive) (b : Bool)
    (h : (match c.keep_alive_owed with
          | conn.KeepAlive.No => (ok (conn.KeepAlive.No, false) : Result (conn.KeepAlive × Bool))
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (k, b)) :
    k = c.keep_alive_owed ∧ b = (match c.keep_alive_owed with | .Owed => true | .No => false) := by
  cases hst : c.keep_alive_owed <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

/-- What raises `owes` at the end of the `Go` tail, from the row `c` and its
`unsent()` value `u`: an ACK owed, unsent octets, a FIN queued or sent, a
resend owed, a keep-alive owed, or our SYN not sent. -/
def tailOwes {B E : Type} (c : conn.Conn B E) (u : U64) : Bool :=
  c.ack_owed || decide (u.val > 0) ||
    (match c.send.fin with | .None => false | _ => true) ||
    (match c.resend with | .No => false | _ => true) ||
    (match c.keep_alive_owed with | .Owed => true | .No => false) ||
    decide (c.send.next = c.send.iss)

/-- The ECN state the `Go` tail leaves on row `c` before the text: `<CWR>`
clears `ece_owed` when ECN is on. -/
def tailEcn {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : conn.EcnState :=
  if ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr then { c.ecn with ece_owed := false }
  else c.ecn

theorem tail_ecn_echo_negotiated {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg)
    (echo : TcpLayerTopCloseArriveSpec.EchoNegotiated c.agreed c.ecn) :
    TcpLayerTopCloseArriveSpec.EchoNegotiated c.agreed (tailEcn c sg) := by
  simp only [tailEcn]
  split
  · intro owed
    cases owed
  · exact echo

theorem tail_ecn_cwr_clear {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg)
    (echo : TcpLayerTopCloseArriveSpec.EchoNegotiated c.agreed c.ecn)
    (cwr : (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr = true) :
    (tailEcn c sg).ece_owed = false := by
  cases ecn : c.agreed.ecn
  · simpa only [tailEcn, ecn, ecnB, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using echo.off ecn
  · simp [tailEcn, ecn, ecnB, cwr]

/-- The `Go` tail of `arrive_open_general_with` on a segment without `<RST>`
or SYN, with `<ACK>`, past the first checks, whose ACK check answered `Go`
from `c2`: `heard`, then `note_timestamp` when the segment is acceptable and
Timestamps are on, then the ECN steps (`<CWR>` clears `ece_owed`; an IP CE
mark sets it when ECN is on), then `arrive_text`. On an acceptable segment
the run ends with `owes` raised by `tailOwes`, unless the text closed the
row. -/
theorem aogw_go_tail {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (isAcc = true → reply = .None ∧
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) := by
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  split at h
  next hc => exact absurd hc (Bool.eq_false_iff.mp hcond)
  obtain ⟨⟨c1', sh⟩, hsy, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [ite_f hsyn] at hsy
  have e1 := Prod.mk.inj (ok_inj hsy)
  have hc1 : c1' = c := e1.1.symm
  obtain rfl : sh = false := e1.2.symm
  rw [hc1] at h
  try rw [ite_f (rfl : false = false)] at h
  obtain ⟨⟨step, c2'⟩, hstep, h⟩ := bind_ok_inv h
  rw [hgo] at hstep
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (ok_inj hstep)
  subst hs1 hs2
  simp only [uncurry_apply_pair] at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj hb6
  try rw [ite_t (rfl : true = true)] at h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
  obtain ⟨⟨e0, b7⟩, he0, h⟩ := bind_ok_inv h
  obtain ⟨rfl, hb7⟩ := ecn_match_eq c4 e0 b7 he0
  simp only [uncurry_apply_pair] at h
  obtain ⟨b8, hb8, h⟩ := bind_ok_inv h
  rw [has_cwr] at hb8
  obtain rfl := ok_inj hb8
  obtain ⟨es, hes, h⟩ := bind_ok_inv h
  obtain ⟨b9, hb9, h⟩ := bind_ok_inv h
  obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
  obtain ⟨c6, hc6, h⟩ := bind_ok_inv h
  obtain ⟨c7, hc7, h⟩ := bind_ok_inv h
  have hb7' : b7 = ecnB c4.agreed.ecn := ecn_bool_eq hb7
  have hb9' : b9 = ecnB c4.agreed.ecn := by
    cases hx : c4.agreed.ecn <;> simp only [hx] at hb9 <;> exact (ok_inj hb9).symm
  have hes' : es = tailEcn c4 sg := by
    rw [hb7'] at hes
    unfold tailEcn
    cases hc : (ecnB c4.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr)
    · rw [ite_f hc] at hes; exact (ok_inj hes).symm
    · rw [ite_t hc] at hes; exact (ok_inj hes).symm
  subst hes'
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW', hacc, hc3, fun hA hS => ?_, fun hA => ?_,
    fun hce he => ?_, fun hce => ?_, hc6, fun hA => ?_⟩
  · rw [ite_t hA] at hc4
    obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
    obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
    simp only [uncurry_apply_pair] at hc4
    change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
      arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
    rw [hS] at hc4
    exact hc4
  · cases hI : isAcc
    · rw [hI] at hc4; exact (ok_inj hc4).symm
    · have hS := hA hI
      rw [ite_t hI] at hc4
      obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
      obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
      simp only [uncurry_apply_pair] at hc4
      change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
        arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
      rw [hS] at hc4
      exact (ok_inj hc4).symm
  · rw [hb9', ite_t (show (ce && ecnB c4.agreed.ecn) = true by rw [hce, he]; rfl)] at hc5
    exact hc5
  · have hoff : (ce && ecnB c4.agreed.ecn) = false := by
      cases hce' : ce
      · rfl
      · rw [hce hce']; rfl
    rw [hb9', ite_f hoff] at hc5
    exact (ok_inj hc5).symm
  · rw [ite_t hA] at hc7
    obtain rfl := ok_inj hc7
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
    cases hb : b10
    · rw [hb] at hb10 h
      try rw [ite_f (rfl : false = false)] at h
      have hncl : c6.state ≠ .Closed := fun hh => Bool.false_ne_true (hb10.mpr hh)
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨⟨f, b11⟩, hf, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨r, b12⟩, hrr, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ka, b13⟩, hka, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, hb11⟩ := fin_match_eq c6 f b11 hf
      obtain ⟨rfl, hb12⟩ := resend_match_eq c6 r b12 hrr
      obtain ⟨rfl, hb13⟩ := ka_match_eq c6 ka b13 hka
      have hcnd : ((((((c6.ack_owed || decide (i1 > 0#u64)) || decide ¬ b11 = true) ||
          decide ¬ b12 = true) || b13) || decide (c6.send.next = c6.send.iss))) = tailOwes c6 i1 := by
        rw [hb11, hb12, hb13]; unfold tailOwes
        cases c6.send.fin <;> cases c6.resend <;> cases c6.keep_alive_owed <;> simp
      refine ⟨?_, fun hc => absurd hc hncl, fun _ => ⟨i1, hi1, ?_⟩⟩
      · split at h <;> exact (Prod.mk.inj (ok_inj h)).1.symm
      · split at h
        next hc =>
          rw [hcnd] at hc
          rw [hc, Bool.or_true]
          exact (Prod.mk.inj (ok_inj h)).2.symm
        next hc =>
          rw [hcnd] at hc
          rw [Bool.eq_false_iff.mpr hc, Bool.or_false]
          exact (Prod.mk.inj (ok_inj h)).2.symm
    · rw [hb] at hb10 h
      try rw [ite_t (rfl : true = true)] at h
      have hcl : c6.state = .Closed := hb10.mp rfl
      have e := Prod.mk.inj (ok_inj h)
      exact ⟨e.1.symm, fun _ => e.2.symm, fun hn => absurd hcl hn⟩

/-- The receive path can set the echo only in the negotiated branch.
The other branch preserves the invariant through the CWR update. -/
theorem go_tail_echo_negotiated {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {before after : conn.Conn B E} {sg : arrive.Seg} {ce : Bool}
    (echo : TcpLayerTopCloseArriveSpec.EchoRow before)
    (marked : ce = true → before.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { before with ecn := { tailEcn before sg with ece_owed := true } } = ok after)
    (unmarked : (ce = true → before.agreed.ecn = .Off) →
      after = { before with ecn := tailEcn before sg }) :
    TcpLayerTopCloseArriveSpec.EchoRow after := by
  by_cases acceptMark : ce = true ∧ before.agreed.ecn = .On
  · obtain ⟨_, actual, _⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { before with ecn := { tailEcn before sg with ece_owed := true } }
    have same := Result.ok_injective ((marked acceptMark.1 acceptMark.2).symm.trans actual)
    rw [same]
    exact ⟨fun _ => acceptMark.2, echo.2⟩
  · rw [unmarked (fun ceMarked => by
        cases hp : before.agreed.ecn
        · rfl
        · exact False.elim (acceptMark ⟨ceMarked, hp⟩))]
    exact ⟨tail_ecn_echo_negotiated before sg echo.1, echo.2⟩

/-- TIME-WAIT records the ACK window without changing the echo fields. -/
theorem time_wait_ack_echo_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c row : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {step : arrive.Step}
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (step, row))
    (state : c.state = .TimeWait) (una : c.send.una.val < seq.LIMIT.val)
    (recv : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (echo : TcpLayerTopCloseArriveSpec.EchoRow c) :
    (step = .Drop ∨ step = .Go) ∧ row.state = .TimeWait ∧ row.recv = c.recv ∧
      TcpLayerTopCloseArriveSpec.EchoRow row := by
  obtain ⟨ack, _, _, _, actual, drop, go⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec iR iM eR eM
      c seg sack sackLen state una recv shift
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans actual))
  by_cases bad : ack.val < c.send.una.val - c.send.max_window.val ∨ ack.val > c.send.max.val
  · obtain ⟨rfl, rfl⟩ := drop bad
    exact ⟨Or.inl rfl, state, rfl, echo⟩
  · obtain ⟨rfl, _, _, held, taken⟩ := go bad
    by_cases update : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · obtain ⟨_, _, _, _, _, rfl⟩ := taken update
      exact ⟨Or.inr rfl, state, rfl, echo⟩
    · obtain rfl := held update
      exact ⟨Or.inr rfl, state, rfl, echo⟩

/-- TIME-WAIT ignores arriving text and may renew the timer for a repeated
FIN. Neither branch alters the live or saved echo. -/
theorem time_wait_text_echo {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c row : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok row)
    (state : c.state = .TimeWait) (fin : c.recv.fin = true)
    (recv : c.recv.next.val < seq.LIMIT.val)
    (echo : TcpLayerTopCloseArriveSpec.EchoRow c) :
    TcpLayerTopCloseArriveSpec.EchoRow row := by
  obtain ⟨_, actual, plain, restarted⟩ :=
    TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec iR iM eR eM
      c seg bytes (Or.inr (Or.inr (Or.inr state))) fin recv
  obtain rfl := Result.ok_injective (run.symm.trans actual)
  cases flag : ((seg.flags &&& arrive.FIN) != 0#u8)
  · obtain rfl := plain flag
    exact echo
  · obtain ⟨_, rfl, _⟩ := (restarted flag).1 state
    exact echo

open TcpLayerTopCloseArriveSpec (EchoNegotiated EchoRow) in
/-- Every ACK-bearing general arrival to a TIME-WAIT row preserves the
congestion echo property, including a processed CWR and a repeated FIN. -/
theorem time_wait_arrive_ack_echo {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c row : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sackLen ce = ok (reply, row))
    (state : c.state = .TimeWait) (fin : c.recv.fin = true)
    (una : c.send.una.val < seq.LIMIT.val) (base : 4294967296 ≤ c.recv.next.val)
    (recv : c.recv.next.val < seq.LIMIT.val) (shift : c.agreed.send_shift.val ≤ 14)
    (window : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (text : seg.text.val ≤ 65535) (ackFlag : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (echo : EchoRow c) : EchoRow row := by
  have ns : c.state ≠ .SynReceived := by rw [state]; intro h; cases h
  have challengeEcho (sent : Bool) (limit : conn.ChallengeLimit) :
      let challenged := { c with ack_owed := if sent then true else c.ack_owed, challenge := limit }
      EchoRow (if challenged.ack_owed then { challenged with owes := true } else challenged) := by
    intro challenged
    cases challenged.ack_owed <;> exact echo
  let length := seg.text.val +
    (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
    (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
  let paws :=
    if ((seg.flags &&& arrive.RST) != 0#u8) then false
    else match c.agreed.stamps, seg.stamps with
      | .On, some (v, _) =>
        TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
        decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
      | _, _ => false
  let acc := TcpLayerAcceptable.layerOk c.recv.next.val (c.recv.edge.val - c.recv.next.val)
    seg.seq.val length
  have produced := TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec
      iR iM eR eM c seg bytes sack sackLen ce ns base recv window text (by
    intro _ _ _ _
    obtain ⟨_, _, actualStep, after, ackRun, _, _⟩ :=
      TcpLayerTopCloseArriveSyncSpec.arrive_ack_with_tw_spec iR iM eR eM
        c seg sack sackLen state una recv shift
    obtain ⟨ackStep, afterState, afterRecv, _⟩ :=
      time_wait_ack_echo_frame iR iM eR eM ackRun state una recv shift echo
    have noReset : ∀ r, actualStep ≠ .Reset r := by
      intro r reset
      rcases ackStep with h | h <;> rw [h] at reset <;> cases reset
    refine ⟨actualStep, after, ackRun, noReset _, noReset, fun _ => ⟨?_, ?_⟩⟩
    · rw [afterRecv]
      exact recv
    · intro staged stagedState stagedRecv _ _ _ _ _
      obtain ⟨final, actual, _, _⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec
        iR iM eR eM staged seg bytes (Or.inr (Or.inr (Or.inr (stagedState.trans afterState))))
        (by rw [stagedRecv, afterRecv]; exact fin) (by rw [stagedRecv, afterRecv]; exact recv)
      exact ⟨final, actual⟩)
  obtain ⟨lifted, _, _, actual, reset, missing, rejected, passed⟩ := produced
  let allow : Bool :=
    decide (c.recv.edge.val - c.recv.next.val = 0) &&
      (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
      ((decide (lifted.val = c.recv.next.val) &&
        (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
       (decide (lifted.val = c.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))
  rw [(Prod.mk.inj (Result.ok_injective (run.symm.trans actual))).2]
  by_cases rst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · obtain ⟨pos, _, _, rstRun, exactRst, inWindow, outside⟩ :=
      TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec iR iM eR eM c seg.seq ns recv window
    rw [Result.ok_injective ((reset rst).symm.trans rstRun)]
    by_cases here : pos = c.recv.next
    · obtain ⟨_, shaped, _, _⟩ := exactRst here
      rw [shaped]
      exact ⟨echo.1, TcpLayerTopCloseArriveSpec.reopen_none_echo
        TcpLayerTopCloseSpec.reopenState_NONE_eq⟩
    · by_cases inside : c.recv.next.val < pos.val ∧
          pos.val < c.recv.next.val + (c.recv.edge.val - c.recv.next.val)
      · obtain ⟨sent, limit, shaped, _⟩ := inWindow here inside
        rw [shaped]
        exact challengeEcho sent limit
      · rw [outside here inside]
        exact echo
  · have noRst := Bool.eq_false_iff.mpr rst
    by_cases noStamp : c.agreed.stamps = .On ∧ seg.stamps = none
    · rw [missing noRst noStamp.1 noStamp.2]
      exact echo
    by_cases blocked : paws = true ∨ (acc = false ∧ allow = false)
    · obtain ⟨byPaws, byWindow⟩ := rejected noRst noStamp blocked
      cases paused : paws
      · obtain ⟨_, actual, renewed, same⟩ := TcpLayerTopCloseArriveSpec.time_wait_again_spec iR iM eR eM
          { c with owes := true, ack_owed := true } seg.flags seg.seq seg.text recv text
        rw [Result.ok_injective ((byWindow paused).symm.trans actual)]
        by_cases duplicate : c.state = .TimeWait ∧
            ((seg.flags &&& arrive.FIN) != 0#u8) = true ∧ ((seg.flags &&& arrive.SYN) != 0#u8) = false ∧
            c.recv.fin = true ∧ ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
              pos.val + seg.text.val + 1 = c.recv.next.val
        · obtain ⟨_, shaped, _⟩ := renewed duplicate
          rw [shaped]
          exact echo
        · rw [same duplicate]
          exact echo
      · rw [byPaws paused]
        exact echo
    have noPaws : paws = false := Bool.eq_false_iff.mpr (fun h => blocked (Or.inl h))
    have admissible : acc = true ∨ allow = true := by
      cases ha : acc
      · cases hw : allow
        · exact False.elim (blocked (Or.inr ⟨ha, hw⟩))
        · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨onSyn, _, onAck⟩ := passed noRst noStamp noPaws admissible
    by_cases syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨_, synRun, sent, limit, shaped, _⟩ :=
        TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec iR iM eR eM c seg ns recv
      rw [(Prod.mk.inj (Result.ok_injective ((onSyn syn).symm.trans synRun))).2, shaped]
      exact challengeEcho sent limit
    · obtain ⟨_, _, ackRun, outcome⟩ := onAck (Bool.eq_false_iff.mpr syn) ackFlag
      have ackFrame := time_wait_ack_echo_frame iR iM eR eM ackRun state una recv shift echo
      rcases outcome with dropped | continued
      · rw [dropped.2]
        exact ackFrame.2.2.2
      · obtain ⟨_, heardRow, stamped, textRow, finalText, heard, stamps, mark, textRun, stagedState, stagedRecv,
          _, _, _, _, _, finish⟩ := continued
        have afterHeard := TcpLayerTopCloseArriveSpec.heard_echo iR iM eR eM heard ackFrame.2.2.2
        let shouldStamp : Bool :=
          acc && (match heardRow.agreed.stamps with | .On => true | .Off => false)
        have afterStamps : EchoRow stamped := by
          change (if shouldStamp then _ else _) at stamps
          cases updated : shouldStamp
          · rw [ite_f updated] at stamps
            rw [stamps]
            exact afterHeard
          · rw [ite_t updated] at stamps
            exact TcpLayerTopCloseArriveSpec.note_timestamp_echo iR iM eR eM stamps afterHeard
        let enabled : Bool := match stamped.agreed.ecn with | .On => true | .Off => false
        let clears : Bool := enabled && ((seg.flags &&& arrive.CWR) != 0#u8)
        let ec := if clears then { stamped.ecn with ece_owed := false } else stamped.ecn
        have heldEcho : EchoNegotiated stamped.agreed ec := by
          dsimp only [ec]
          cases clears
          · exact afterStamps.1
          · intro owed
            cases owed
        let needsEcho : Bool := ce && enabled
        have afterMark : EchoRow textRow := by
          dsimp only at mark
          change (if needsEcho then _ else _) at mark
          cases marked : needsEcho
          · rw [ite_f marked] at mark
            rw [mark]
            exact ⟨heldEcho, afterStamps.2⟩
          · rw [ite_t marked] at mark
            have negotiated : stamped.agreed.ecn = conn.Ecn.On := by
              cases he : stamped.agreed.ecn <;> simp [needsEcho, enabled, he] at marked ⊢
            obtain ⟨_, shaped, _, _⟩ := mark
            rw [shaped]
            exact ⟨fun _ => negotiated, afterStamps.2⟩
        have textEcho := time_wait_text_echo iR iM eR eM textRun
          (stagedState.trans ackFrame.2.1)
          (by rw [stagedRecv, ackFrame.2.2.1]; exact fin)
          (by rw [stagedRecv, ackFrame.2.2.1]; exact recv) afterMark
        have finalFrame (needAck owe : Bool) :
            let acked := if needAck then { finalText with ack_owed := true } else finalText
            EchoRow (if owe then { acked with owes := true } else acked) := by
          cases needAck <;> cases owe <;> exact textEcho
        dsimp only at finish
        rw [finish]
        exact finalFrame _ _

end GoTail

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

/-- What the steps of the `Go` tail before the text keep of an ESTABLISHED
row: the receiving side, the urgent bookkeeping the text stage reads, the
state, the agreement, the generation, the ends, the clock, the reports, the
deferred bit, the negative advice owed, `owes`, the reset owed, the
retransmission limits and the timestamp offset. -/
def StageKeep (c c' : conn.Conn B E) : Prop :=
  c'.recv = c.recv ∧
  c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled ∧
  c'.recv_cold.consumed = c.recv_cold.consumed ∧
  c'.state = .Established ∧ c'.agreed = c.agreed ∧
  c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now ∧ c'.reports = c.reports ∧
  (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
  c'.owes = c.owes ∧ c'.reset = c.reset ∧
  c'.retrans.r1_ms = c.retrans.r1_ms ∧ c'.retrans.r2_ms = c.retrans.r2_ms ∧
  c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
  c'.send_cold.ts_offset = c.send_cold.ts_offset

/-- User settings read by the row's settings invariant. -/
def receiveSettings {B E : Type} (row : conn.Conn B E) :=
  (row.nagle, row.cc.algorithm, row.retrans.r1_ms, row.retrans.r2_ms,
    row.user_timeout_ms, row.keep_alive_ms, row.reports.enabled, row.tos, row.hop_limit, row.opened)

/-- On an ESTABLISHED row (`OpenEnv`), the ACK check answering `Go`, `heard`,
the Timestamps step of an acceptable segment and the ECN steps keep what
`StageKeep` lists. -/
theorem go_stage_rx_with_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : c.state = .Established)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with ecn := tailEcn c4 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c ∧ c5.karn = c2.karn := by
  -- The ACK check.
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
  obtain ⟨-, hdef2, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, hnow2, hends2, hagr2, -, -,
    h_nagle2, -, -, -, -, -, h_opened2, -, -, -, hreset2, h_ka2, h_ut2, -, -, -, hgen2,
    h_tos2, h_hop2, -, hrc2, h_alg2, -, hr1_2, hr2_2,
    hr2s_2, -, hadv2, -, -, -, -, htso2, -, -, hhas2, hwindow2, hfa⟩ := hin hrange
  have hfa' : c2.state = c.state ∧ c2.reports = c.reports ∧ c2.owes = c.owes :=
    bool_cases (fun h => ⟨(hfa.1 h).2.1, (hfa.1 h).2.2.2.2.1, (hfa.1 h).2.2.1⟩) (fun h =>
      have hh := (hfa.2 h).2.2.2 (by rw [hest]; intro hh; cases hh)
        (by rw [hest]; intro hh; cases hh) (by rw [hest]; intro hh; cases hh)
      ⟨hh.2.1, hh.2.2.2.2.1, hh.2.2.1⟩)
  have hst2 := hfa'.1
  have hdef2' : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef2, hst2, hest]
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3 : c3.recv = c.recv ∧ c3.recv_cold = c.recv_cold ∧ c3.state = .Established ∧
      c3.agreed = c.agreed ∧ c3.generation = c.generation ∧ c3.ends = c.ends ∧ c3.now = c.now ∧
      c3.reports = c.reports ∧
      (c3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c3.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧ c3.owes = c.owes ∧
      c3.reset = c.reset ∧ c3.retrans.r1_ms = c.retrans.r1_ms ∧ c3.retrans.r2_ms = c.retrans.r2_ms ∧
      c3.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
      c3.send_cold.ts_offset = c.send_cold.ts_offset := by
    rw [hc3eq]
    exact ⟨hrecv2, hrc2, by rw [← hest]; exact hst2, hagr2, hgen2, hends2, hnow2, hfa'.2.1, hdef2',
      hadv2, hfa'.2.2, hreset2, hr1_2, hr2_2, hr2s_2, htso2⟩
  have hk3 : StageKeep c c3 ∧ c3.has_rx_ack_window = true ∧ c3.last_rx_ack_window = sg.window ∧
      receiveSettings c3 = receiveSettings c ∧ c3.karn = c2.karn := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h3
    refine ⟨⟨a1, by rw [a2], by rw [a2], a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16⟩, by rw [hc3eq]; exact hhas2, by rw [hc3eq]; exact hwindow2, ?_,
      by rw [hc3eq]⟩
    rw [hc3eq]
    change receiveSettings c2 = receiveSettings c
    unfold receiveSettings
    rw [h_nagle2, h_alg2, hr1_2, hr2_2, h_ut2, h_ka2, hfa'.2.1, h_tos2, h_hop2, h_opened2]
  -- The Timestamps step.
  have hk4 : StageKeep c c4 ∧ c4.has_rx_ack_window = true ∧ c4.last_rx_ack_window = sg.window ∧
      receiveSettings c4 = receiveSettings c ∧ c4.karn = c2.karn := by
    cases hs : c3.agreed.stamps
    · rw [hc4b hs]; exact hk3
    · have hrun := hc4a hs
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [h3.1]; exact env.next_lim)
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
  · obtain ⟨mask, hm, hmask⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
      { c4 with ecn := { tailEcn c4 sg with ece_owed := true } }
    rw [hc5a hce.1 hce.2] at hm
    obtain rfl := TcpLayerArrive.ok_inj hm
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩,
      hhas4, hwindow4, hsettings4, hkarn4⟩ := hk4
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by rw [← a10]; exact hmask, a11, a12, a13, a14,
      a15, a16, a17⟩, hhas4, hwindow4, hsettings4, hkarn4⟩
  · have hoff : ce = true → c4.agreed.ecn = .Off := by
      intro hc
      cases he : c4.agreed.ecn
      · rfl
      · exact absurd ⟨hc, he⟩ hce
    rw [hc5b hoff]
    exact hk4

theorem go_stage_rx (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c3 c4 c5 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (hest : c.state = .Established)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : c3.agreed.stamps = .Off → c4 = c3)
    (hc5a : ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with ecn := tailEcn c4 sg }) :
    StageKeep c c5 ∧ c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
      receiveSettings c5 = receiveSettings c := by
  obtain ⟨hk, hseen, hwindow, hset, _⟩ :=
    go_stage_rx_with_karn lwB lwE env hest hgo hc3 hc4a hc4b hc5a hc5b
  exact ⟨hk, hseen, hwindow, hset⟩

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

/-- `RcvSyncAt`, `RecvBufAt` and `RecvEarlyAt` read only the receiving side
and the urgent bookkeeping of the row. -/
theorem rx_clauses_congr (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {r1 r2 : conn.Conn B E} (hr : r1.recv = r2.recv)
    (hu : r1.recv_cold.urgent_signaled = r2.recv_cold.urgent_signaled)
    (hc : r1.recv_cold.consumed = r2.recv_cold.consumed) (a : Agreed) (p : List Event) (dl : Nat) :
    (RcvSyncAt lwE r1 a p ↔ RcvSyncAt lwE r2 a p) ∧
    (RecvBufAt lwB r1 a p dl ↔ RecvBufAt lwB r2 a p dl) ∧
    (RecvEarlyAt lwB lwE r1 a p ↔ RecvEarlyAt lwB lwE r2 a p) := by
  unfold RcvSyncAt RecvBufAt RecvEarlyAt ringByteAt
  rw [hr, hu, hc]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The slice of `GoStep` on an ESTABLISHED row before the peer's FIN: a
segment without RST, SYN or FIN, with ACK, acceptable (`rxVerd` is
`.accept`), whose ACK check answered `Go`. The run's text stage
(`arrive_text` from the row `c5` the ACK, Timestamps and ECN steps left)
gives the decision `.process` with the out-of-order positions `c6` holds,
the CE mark taken when ECN is on and RTT sample `samp`; that decision meets
`RecvOk`, `c6` meets the receive-side clauses against the log with the
arrival appended, and the run ends in `c'` as `aogw_go_tail` reads it. -/
theorem go_slice_recv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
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
          (boardSeqs (boardOf (lwE.view c6.recv.early.rows) c6.recv.early.len)) samp;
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
  obtain ⟨hkeep, hwindow⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  obtain ⟨hrep, hcl, hncl⟩ := htail hA
  refine ⟨c5, c6, hc6, hkeep, hwindow, ?_, hrep, hcl, hncl⟩
  -- The text stage.
  intro x
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons inc.agreed inc.proto
    (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hearly5 : RecvEarlyAt lwB lwE c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.recv.early.rows) c.recv.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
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
  obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpost⟩ :=
    TcpLayerTopDataGeneralGoTextOpen.text_open_accept lwB lwE (c := c5) (x := x)
      (Or.inl h5st) (by rw [h5recv]; exact hrfin) hseg hbytes hdata hsyn hfin
      (by show rxVerd c arv.segment = .accept; exact hverd) rfl
      (by show rxRcvNxt c = _; rw [h5recv]; rfl)
      (by show rxRcvWnd c = _; rw [h5recv]; rfl) rfl env.peer_syn hestL
      (by rw [h5recv]; exact hwf) (by rw [h5recv]; exact hruns)
      (by rw [h5recv]; exact hroom) (by rw [h5recv]; exact env.next_lo)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact env.wnd_le)
      (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hnot) hrcv5 hbuf5 hearly5 hc6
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
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inl hin))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack ce hce
    hce_back (hm.ecn_sync hft).2.2.1 _ samp hact hrq (hsamp _)

/-- The urgent report from the actual text stage, carried through the final
write to `owes`, with the endpoint meaning of its exact remaining count. -/
theorem go_slice_text_urgent (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c5 c6 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {bytes : Slice U8} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hk : StageKeep c c5) (hpost : ArriveTextOpenPost lwB lwE c5 c6 sg bytes)
    (hseg : SegRel sg x.seg) (hurgp : x.seg.header.urgent.toNat = sg.urgent.val)
    (hact : x.d.action = .process)
    (hest_after : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (htail : c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      c' = { c6 with owes := c6.owes || tailOwes c6 u }) :
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
    let dl := (receivedStream (entries inc.log)).length
    (∀ n, optUrg = some n →
      established inc.agreed (inc.proto ++ [.received x]) = true ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧ dl < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ dl) || decide (v < uOff)) = true ∧ n = uOff - dl) ∧
    (established inc.agreed (inc.proto ++ [.received x]) = true →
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro h; cases h
  have hrecv5 : c5.recv = c.recv := hk.1
  have hsig5 : c5.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := hk.2.1
  have hreports5 : c5.reports = c.reports := hk.2.2.2.2.2.2.2.2.1
  have hfloor := hm.rx_urgent_floor hft hnss hrfin
  have hbuf := hm.recv_buf_bytes hft hnss
  have hnext : c5.recv.next.val = c5.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
    rw [hrecv5]
    simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
  have hfin : (peerFinSeq inc.agreed inc.proto).isNone = true := by
    obtain ⟨r, _, _, _, _, hp, _⟩ := hm.rcv_sync hft hnss
    rw [hrfin] at hp
    cases h : peerFinSeq inc.agreed inc.proto <;> simp_all
  have hu := TcpLayerTopDataGeneralGoTextUrg.text_urgent_open lwB lwE hpost hseg hurgp hact
    (by rw [env.phase]; intro h; cases h) hest_after hfin
    (by rw [hrecv5]; exact hnxt) hnext
    (by rw [hrecv5]; exact hbuf.1)
    (by unfold RxUrgentAt; rw [hrecv5, hsig5]; exact hm.rx_urgent_sync hft hnss hrfin)
    (by rw [hrecv5]; exact hfloor.1)
    (by rw [hsig5]; exact hfloor.2)
  obtain ⟨hur, hok, hnew, hsome, hnone, hlo, hsignal⟩ := hu
  have hstate6 : c6.state = .Established := by rw [hpost.1]; exact hk.2.2.2.1
  obtain ⟨u, _, hfinal⟩ := htail (by rw [hstate6]; intro h; cases h)
  dsimp only
  refine ⟨hok, hnew, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hr : c'.reports = c.reports := by rw [hfinal]; exact (hnone hn).trans hreports5
    exact ⟨hr, congrArg conn.Reports.pending hr, by unfold rowPendingReports; rw [hr]⟩
  · intro n hn
    obtain ⟨hr, hv⟩ := hsome n hn
    unfold UrgentSet
    rw [hfinal]
    change c6.reports.pending = true ∧ c6.reports.close = c.reports.close ∧
      c6.reports.icmp = c.reports.icmp ∧ c6.reports.r1 = c.reports.r1 ∧
      c6.reports.urgent = true ∧ c6.reports.urgent_remaining.val = n
    rw [hr, hreports5]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hv⟩
  · rw [hfinal]; exact hur
  · rw [hfinal]; exact hlo
  · rw [hfinal]; exact hsignal

#print axioms go_slice_text_urgent

/-- The row clauses of `ProcOut` with no urgent report, for the row `c'` the
slice's run leaves (`go_slice_recv`): a segment without URG leaves the
generation, the ends, the state (ESTABLISHED), the clock, the reports, the
deferred bit and the negative advice owed of `c` as they were. -/
theorem go_slice_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c5 c6 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {t : Nat}
    (hk : StageKeep c c5) (hpost : ArriveTextOpenPost lwB lwE c5 c6 sg bytes)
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
  have hst6 : c6.state = .Established := by rw [heq]; exact h5st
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
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -, -, -, -, -,
    -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨c5, c6, h6, hk, hwindow, hx, -, hcl, hncl⟩ :=
    go_slice_recv config.receive_bytes key net (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle (by have := hedge; omega) hrecv hseg hdisc hce hce_back
      hrst hsyn hack hgo hrun (hRows.syn_una_iss_sync at_ c hslot hft).2 hest hrfin hfin hverd
      hbytes hdata samp hsamp
  exact ⟨c5, c6, h6, hk, hwindow, hx, hcl, hncl⟩

end SliceHost

/-! ## The burst of the slice with SEG.ACK = SND.UNA: the endpoint log and the host's reading -/

section SliceTrace

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A processed arrival whose SEG.ACK is SND.UNA leaves SND.UNA where it was. -/
theorem sndState_una_snoc_rx_at_una (a : Agreed) (p : List Event) (x : Rx)
    (hak : x.seg.header.ack = (sndState a p).una) :
    (sndState a (p ++ [.received x])).una = (sndState a p).una := by
  rw [TcpLayerTopDataUserHelpers.sndState_snoc]
  unfold sndStep
  simp only
  split
  · simp only [hak, TcpProtoSpec.SendStream.lt32_self, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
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
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss hsyn hfin]
    simp only [hempty, hack_una, hwindow', beq_self_eq_true, Bool.and_true, bne_iff_ne]
    exact hne
  have hold_count : dupAcks inc.agreed (entries inc.log) = 2 := by
    have h := (hm.cong_sync hft hest).2.2.2.2.1 (by omega : c.congestion.duplicate_acks.val < 3)
    exact h.symm.trans hcount
  have huna' := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hack_una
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
    have := hrto h
    omega
  have hno_episode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep => exact (hfast (hrec.mpr (Or.inr (by rw [h]; rfl)))).elim
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [sndState_una_snoc_rx_at_una _ _ _ hak, TcpProtoSpec.SendStream.lt32_self]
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
    obtain ⟨hnonzero, hstartEq, _, _, hlt, _, hspan⟩ := hp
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


open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec in
/-- The actual successful ACK check exposes the prepared row and the duplicate
outcome when the ACK advances no bytes. -/
theorem go_slice_duplicate_ack_outcome (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c after : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs) (established : c.state = .Established)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (unadvanced : ack.val ≤ c.send.una.val) :
    ∃ (mw : U64) (before : conn.Conn B E),
      mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
      (do
        let initial := { c with send := { c.send with max_window := mw } }
        let prepared ← if (sack_len > 0#u8) &&
            (match c.agreed.sack with | .Off => false | .On => true) then
          arrive.Conn.ingest_sack_blocks iR iM eR eM initial sack sack_len
          else ok initial
        if (match c.agreed.ecn with | .Off => false | .On => true) &&
            ((seg.flags &&& arrive.ECE) != 0#u8) then
          arrive.Conn.handle_ece iR iM eR eM prepared
          else ok prepared) = ok before ∧
      before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
      before.karn = c.karn ∧ before.cc.algorithm = c.cc.algorithm ∧
      before.send_cold = c.send_cold ∧ EceAckFrame c.congestion before.congestion ∧
      AckDuplicateOutcome before after seg ack
        ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, row, selected, actualLift, outside, _, _, _, _, _, _, _, duplicate, _⟩ :=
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
  exact duplicate (by rw [established]; intro h; cases h)
    (by rw [established]; intro h; cases h) (by rw [established]; intro h; cases h)
    inRange (Nat.not_lt_of_ge unadvanced)

#print axioms go_slice_duplicate_ack_outcome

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
    (hbefore_send : before.send_cold = c.send_cold)
    (hbefore_alg : before.cc.algorithm = c.cc.algorithm)
    (hframe : EceAckFrame c.congestion before.congestion)
    (hdup : ((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) = true)
    (hguard : DuplicateFirstGuard before seg.window)
    (hout : AckDuplicateOutcome before after seg ack ece) :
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
    lastAck inc.agreed (proj tr) = false →
    timeWait inc.agreed (proj tr) = false →
    c.congestion.mss.val ≤ sendMssNow net.version inc.agreed (proj tr) →
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (tr ++ rest) inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (tr ++ rest) inc.start.isReopened := by
  dsimp only
  intro htr hnp htime hend hrst hab hla htw hmss
  obtain ⟨hmss0, hrecover, hrecovery, hcount, hcw, hss⟩ := hframe
  have hguards := hguard
  obtain ⟨_, _, hnotfast, htwo, hcovered⟩ := hguards
  rw [hrecovery] at hnotfast
  rw [hcount] at htwo
  rw [hrecover, hbefore_una] at hcovered
  have hflight : c.send.una.val < c.send.max.val := by
    have h := hdup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : before.send.una.val < before.send.max.val := h.2
    simpa only [hbefore_una, hbefore_max] using hlt
  obtain ⟨hol, hthree, hnor, hpnone, hflightLog, hprev⟩ :=
    third_duplicate_ack_loss_trigger lwB lwE (m := m) (optUrg := optUrg) env hm hft hest
      hflight htwo hact hack hsyn hfin hempty huna hseen hwindow hnotfast hcovered
  obtain ⟨_, _, _, _, _, _, hmss1, hthreshold, hwindow1, _⟩ := hout.2.2.2.1 hdup hguard
  have hsmss : after.congestion.mss = c.congestion.mss := hmss1.trans hmss0
  have ⟨pc, hpc, hpcw, hpss, _⟩ := (hm.cong_sync hft hest).1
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
        isCubic before.cc.algorithm := by
    rw [hsplit, hpAlg, (TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed
      tcpEndpointConfig (entries inc.log) x m hact hsyn hm.not_ended).2.1,
      hm.settings_sync.2.1, hbefore_alg]
    cases c.cc.algorithm <;> rfl
  have hthreshold' := hthreshold
  rw [← hctxAlg, hbefore_una, hbefore_max, ← hflightLog, ← hmss1] at hthreshold'
  refine TcpLayerTopDataProcBurst.loss_detected_burst_ok (optCong := some _)
    (emitCwndRed := reduced) htr hnp htime hend hrst hab hla htw
    ⟨hol, Or.inl hthree, fun _ => hnor⟩ ?_ (fun _ => ⟨_, rfl, hthreshold'⟩) ?_
  · intro v hv
    cases hv
    refine ⟨⟨pc, hprevCong, hthreshold', ?_⟩, ?_⟩
    · exact hwindow1.imp (fun h => h.trans (hcw.trans_eq hpcw.symm))
        (fun h => by simpa only [hmss1] using h)
    · simpa only [hsmss] using hmss
  · dsimp only
    intro hp
    rcases hp with hactive | ⟨_, prev, hprev_eq, hstart, _⟩
    · simp [hpnone] at hactive
    have hcap : PrevLossCap before = true := by
      simpa only [PrevLossCap, hbefore_una, hbefore_send] using hprev prev hprev_eq hstart
    obtain ⟨hcw1, hss1, hlim⟩ := hout.2.2.2.2 hdup hguard hcap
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
      cases hAlg : isCubic before.cc.algorithm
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
    (hdup : ((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) = true)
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
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with ecn := tailEcn c4 sg })
    (hpost : ArriveTextOpenPost lwB lwE c5 c6 sg bytes)
    (htail : c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      row = { c6 with owes := c6.owes || tailOwes c6 u }) :
    row.karn = c2.karn := by
  obtain ⟨hk, _, _, _, hstage⟩ := go_stage_rx_with_karn lwB lwE env hest hgo hc3 hc4a hc4b hc5a hc5b
  have hstate : c6.state = .Established := by rw [hpost.1]; exact hk.2.2.2.1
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
    (hdup : ((((ack = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) = true)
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
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hurg_ok : ∀ n, optUrg = some n →
      established inc.agreed (inc.proto ++ [.received x]) = true ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : established inc.agreed (inc.proto ++ [.received x]) = true →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una)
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true :=
    (hm.agreed_sync hft hnss).2.2.2.2.2 hestL
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hm.state_sync hft).2.2.1
    rw [hest] at h; exact h
  have hV := TcpLayerTopDataProcRecvOk.validTraceUntimed_snoc_process_open htr.2.2.2.2.1
    hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hnla env.time_wait hports rfl
    (fun last hl => entry_time_le_proj htime last (List.mem_of_getLast? hl)) hsyn hsettled hrecv
  have huna := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hak
  have hnoy : ∀ y, outstanding (sndState inc.agreed inc.proto) y = true →
      lt32 y (sndState inc.agreed (inc.proto ++ [Event.received x])).una = true → False := by
    intro y hout hlt
    rw [huna, not_lt32_una_of_outstanding lwB lwE env y hout] at hlt
    cases hlt
  have hburst := TcpLayerTopDataProcBurst.proc_rx_react_burst_ok (optRtt := none) (optUrg := optUrg)
    (optCong := none) (emitCwndRed := false) htr hm.no_pending_obl hact hm.not_ended htime hV
    hlocal hret hm.no_abort_call
    (fun h => by
      have h2 : phase inc.agreed inc.proto = .start := h
      rw [env.phase] at h2; cases h2)
    (fun _ _ _ _ _ _ ⟨y, _, hout, hlt⟩ => (hnoy y hout hlt).elim)
    (fun _ _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩ => (hnoy y hout hlt).elim)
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
is SND.UNA (no octet newly acknowledged, so no RTT sample, congestion step or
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
    (hurg : x.seg.header.flags.urg = false)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened := by
  have h := go_slice_trace_urgent (optUrg := none) rb key net lwB lwE env hm hest hiu htr
    hrecv hact hsyn (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hak hports htime hlocal hret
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
    (hurg_ok : ∀ n, optUrg = some n →
      established inc.agreed (inc.proto ++ [.received x]) = true ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : established inc.agreed (inc.proto ++ [.received x]) = true →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una)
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
  have htr' := go_slice_trace_urgent rb key net lwB lwE env hm hest hiu htr hrecv hact hsyn hurg_ok hurg_new hak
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

/-- `ProcOut.reads` for the slice with SEG.ACK = SND.UNA and no URG: the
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
    (hurg : x.seg.header.flags.urg = false)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una)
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
    hnet hrecv hact hsyn (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hak hports htimeH hlocal hret hfits hdispatch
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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
      StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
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
      hrfin hfin hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.recv.early = c6.recv.early := by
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
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 hest hrfin hk
      hx.2.2.2.2.2 hseg hurgp rfl hx.2.2.2.2.1 rfl hncl
  obtain ⟨hreads, hnp⟩ := go_slice_reads_urgent config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) hR hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn
    hurg_ok hurg_new (by show arv.segment.header.ack = _; rw [hak, env.snd_una])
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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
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
            ∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
              tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) →
      ProcRowOk mem laws config key s' l' at_ c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hfin hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.recv.early = c6.recv.early := by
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
    go_slice_row (bufLaw laws) (runsLaw laws) (t := t) hk hx.2.2.2.2.2 hurg' hncl (by rw [hnow])
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hreads, hnp⟩ := go_slice_reads config.receive_bytes key net (bufLaw laws) (runsLaw laws) hR
    hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn hurg
    (by show arv.segment.header.ack = _; rw [hak, env.snd_una]) (hports _) htimeH hlocal hret
    hfits hdispatch
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened := by
    rw [show inc' = procInc inc [Entry.received x m] from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp
  refine ⟨hrecvx, hnp', fun hacks hok => ?_⟩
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
      ok := hok }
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
clock `t`, in `ProcOut.acks`'s strict form: the log before meets
`AckDeadlinesOkCalls` (`hack0`) and every owed ACK of it whose deadline has
passed at `t` was sent before its deadline (`hfresh`); the new arrival's own
deadline is still ahead (`x.t = t`). -/
theorem ackDeadlines_snoc_rx_at_t
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p : List Event} {x : Rx} {t : Nat}
    (hack0 : AckDeadlinesOkCalls l nm a p)
    (hfresh : ∀ idx r, p[idx]? = some (.received r) → needsAck a (p.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      ∃ k tx, idx < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (p.take idx) r tx = true)
    (hxt : x.t = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [Event.received x]) ∧
    ∀ idx r, (p ++ [Event.received x])[idx]? = some (.received r) →
      needsAck a ((p ++ [Event.received x]).take idx) r = true → r.t + ackDelayMs ≤ t →
      ∃ k tx, idx < k ∧ k < (p ++ [Event.received x]).length ∧
        (p ++ [Event.received x])[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((p ++ [Event.received x]).take idx) r tx = true := by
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
      obtain ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ := hfresh i r hri hna hge'
      exact Or.inl ⟨k, tx, hik, hk_lt, by rw [List.getElem?_append_left hk_lt]; exact hkp,
        hkt, hacks⟩
  · intro idx r hri hna hle
    by_cases hi_lt : idx < p.length
    · rw [List.getElem?_append_left hi_lt] at hri
      rw [htake_lt idx hi_lt] at hna ⊢
      obtain ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ := hfresh idx r hri hna hle
      exact ⟨k, tx, hik, by simp; omega, by rw [List.getElem?_append_left hk_lt]; exact hkp,
        hkt, hacks⟩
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) :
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
        ∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true := by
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let inc' := TcpLayerTopDataGeneralGoLog.procInc inc [Entry.received x m]
    let l' := l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ c) inc.pair x m]
    (tcpHostForm config.receive_bytes key).Recoverable l t →
      AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        ∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true := by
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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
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
      (ProcRowOk mem laws config key s' l' at_ c' inc' →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  obtain ⟨c5, c6, h6, hk, hearly, hread⟩ := goStep_slice_urgent_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hurgp hak hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, htail⟩ := hread
  have hst6 : c6.state = .Established := by rw [hpost.1]; exact hk.2.2.2.1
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
  refine ⟨hrecvx, hnp, fun hok => ?_⟩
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
      ok := hok }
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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  obtain ⟨c5, c6, h6, hk, he, hx⟩ := goStep_slice hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hurg hak hce_back hbytes hdata hnet m hlocal hret samp hsamp hports hfits hdispatch
  refine ⟨c5, c6, h6, hk, he, ?_⟩
  intro x inc' t l'
  exact ⟨hx.1, hx.2.1,
    fun hok => hx.2.2 (go_slice_acks hrel hR hRows hcs_nm hmatch0 hnow hfresh) hok⟩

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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]) :=
    fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hfits.1, hfits.2.1⟩
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hnd : discardsSyn arv = false := by
    cases h0 : discardsSyn arv
    · rfl
    · rw [h0] at hdisc; cases hdisc
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hact (by rw [hest]; trivial) arv hnd
  exact goStep_slice_fresh hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hurg hak hce_back hbytes hdata hnet m hlocal hret samp hsamp (fun q => hports q) hfits hdispatch hfresh

end SliceTake

section TextTsFrame

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem refresh_ts_at {c c' : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  exact ⟨rfl, rfl⟩

private theorem arm_idle_ts_at {c c' : conn.Conn B E} (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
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
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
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
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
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
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.record_sack_recent at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem hold_early_ts_at {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {pos : U64}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes pos = ok c') :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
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
      obtain ⟨⟨_, added⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases added with
      | none => rw [← ok_inj h]; exact h1
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        have h2 := record_sack_recent_ts_at iR iM eR eM hc2
        have h3 := refresh_ts_at iR iM eR eM h
        exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩

private theorem join_early_held_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    have h2 := refresh_ts_at iR iM eR eM h
    exact ⟨h2.1, h2.2⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl⟩

private theorem text_taken_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.text_taken iR iM eR eM c = ok c') :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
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

private theorem take_text_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    {pos : U64} {w : Bool}
    (h : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (w, c')) :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c'.reopen = c.reopen := by
  unfold arrive.Conn.take_text at h
  split at h
  · obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
    have h1 := hold_early_ts_at iR iM eR eM hc1
    rw [← (Prod.mk.inj (ok_inj h)).2]; exact h1
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rw [← (Prod.mk.inj (ok_inj h)).2]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have h1 : c1.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧ c1.reopen = c.reopen := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨rfl, rfl⟩
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          have h2 := write_uncovered_ts_at iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : c3.recv_cold.ts_recent_at = c2.recv_cold.ts_recent_at ∧
              c3.reopen = c2.reopen := by
            split at hc3
            · rw [← ok_inj hc3]; exact ⟨rfl, rfl⟩
            · have hj := join_early_held_ts_at iR iM eR eM hc3
              exact ⟨hj.1, hj.2⟩
          rw [← (Prod.mk.inj (ok_inj hc1)).1]
          exact ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      have h2 := text_taken_ts_at iR iM eR eM hc2
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩


private theorem arrive_fin_ts_at {c c' : conn.Conn B E}
    (h : arrive.Conn.arrive_fin iR iM eR eM c = ok c') :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      c'.reopen.from_tw = c.reopen.from_tw := by
  have hetw : ∀ (x y : conn.Conn B E) (t : U64), conn.Conn.enter_time_wait iR iM eR eM x t = ok y →
      y.recv_cold.ts_recent_at = x.recv_cold.ts_recent_at ∧ y.reopen.from_tw = x.reopen.from_tw := by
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

/-- `arrive_text` keeps the time TS.Recent was recorded
(`recv_cold.ts_recent_at`) unless it ends in TIME-WAIT: only the restore of
a saved TIME-WAIT incarnation in `reset` writes it, and that restore leaves
the row in TIME-WAIT. -/
theorem arrive_text_ts_at {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c') :
    c'.state = .TimeWait ∨ c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : c1.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by
    split at hc1
    · exact (note_urgent_ts_at iR iM eR eM hc1).1
    · rw [← ok_inj hc1]
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : c2.recv_cold.ts_recent_at = c1.recv_cold.ts_recent_at := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        have h3 := take_text_ts_at iR iM eR eM hc3
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact h3.1
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : c3.recv_cold.ts_recent_at = c2.recv_cold.ts_recent_at := by
    split at hc3
    · split at hc3
      · exact (arrive_fin_ts_at iR iM eR eM hc3).1
      · rw [← ok_inj hc3]
    · rw [← ok_inj hc3]
  split at h
  · unfold arrive.Conn.reset at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · left
      unfold arrive.Conn.restore_time_wait at h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hs1
      rw [← ok_inj h]
    · right
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
      have h4 : c4.recv_cold.ts_recent_at = c3.recv_cold.ts_recent_at := by
        split at hc4
        · unfold arrive.Conn.listen_again at hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
          simp only [lift, bind_ok] at hc4
          rw [← ok_inj hc4]
        · obtain ⟨c_cl, hc_cl, hc4⟩ := bind_ok_inv hc4
          have hcl : c_cl.recv_cold.ts_recent_at = c3.recv_cold.ts_recent_at := by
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
      rw [← ok_inj h, h5.1, h4, h3, h2, h1]
  · right; rw [← ok_inj h, h3, h2, h1]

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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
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
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, h5agr, -, -, h5now, -, -, -⟩ := hkeep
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
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2] at hm5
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.recv.early.rows) c.recv.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨c6', hc6', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
    (Or.inl h5st) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [h5recv]; exact hwf) (by rw [h5recv]; exact hruns) (by rw [h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hnot) hbytes
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost] at htake
  obtain ⟨-, -, -, -, hn_ge, hn_le, -⟩ := htake
  have h6st : c6.state = .Established := by rw [heq]; exact h5st
  have h6at : c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at := by
    rcases arrive_text_ts_at iR iM eR eM hc6 with h | h
    · rw [h6st] at h; cases h
    · exact h
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; intro hh; cases hh)
  -- The fields of `c'`, against `c`.
  have hcagr : c6.agreed = c.agreed := by rw [heq]; exact h5agr
  have hcnow : c6.now = c.now := by rw [heq]; exact h5now
  have hcedge : c6.recv.edge = c.recv.edge := by rw [heq]; dsimp only; rw [h5recv]
  have hcnext : c.recv.next.val ≤ c6.recv.next.val := by
    have h := hn_ge; rw [← h5recv]; exact h
  have hctsb : c6.send_cold.ts_bytes = c.send_cold.ts_bytes := by
    rw [heq]; dsimp only; rw [h54.2.2.2, h43, h3tsb]
  have hctsat : c6.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by
    rw [heq]; dsimp only; rw [h54.2.2.2, h43, h3tsat]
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
  have hheard : alive.Conn.heard iR iM eR eM c2 c2.now = alive.Conn.arm_idle iR iM eR eM
      { c2 with keep_alive_owed := .No, probes_unanswered := 0#u8, last_heard := c2.now, keep_alive_from := c2.now } := by
    unfold alive.Conn.heard
    rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok]
    simp only [hon, ↓reduceIte]
  rw [hheard] at hrun
  obtain ⟨ka, ut, idle1, w, harm, hmin, -, -, -, -, hka, hut, hutv, hidle⟩ :=
    TcpLayerTopHandshakeStatusSet.arm_idle_full_spec iR iM eR eM
      { c2 with keep_alive_owed := .No, probes_unanswered := 0#u8, last_heard := c2.now, keep_alive_from := c2.now }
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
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
    c'.now = c.now ∧ c'.state = .Established ∧
    c'.timers.time_wait = c.timers.time_wait ∧ c'.reopen.tw_at_far = c.reopen.tw_at_far ∧
    (c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∨
     c'.timers = c.timers) ∧
    -- the send side as `arrive_ack_with` left it, and with SEG.ACK = SND.UNA its
    -- fields the row bounds read as they were
    c'.send = c2.send ∧ c'.send.iss = c.send.iss ∧ c'.send.max = c.send.max ∧
    c'.send.buffer = c.send.buffer ∧ c'.send.fin = c.send.fin ∧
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
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, h5agreed, -, -, h5now, -, -, -⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, hpersist, -, htwk, hwin2, hsame, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  -- SEG.ACK lifts to SND.UNA.
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; unfold seq.CYCLE at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; omega
  have hackv : ack.val = c.send.una.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    rw [hackv]
    have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
    have he : sg.ack.val = c.send.una.val % 4294967296 := by
      have h1 := hseg.ack
      rw [hak] at h1
      have h2 := congrArg UInt32.toNat h1
      simp at h2
      omega
    exact (TcpLayerAcceptable.at_next c.send.una.val sg.ack.val hU hw).mpr he
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    rw [hackv]; exact ⟨Nat.sub_le _ _, env.una_le_max⟩
  obtain ⟨-, -, -, -, h2rtt, -, -, -, -, h2iss, h2una, h2max, h2next, -, h2recv, h2now, -, -, -,
    -, -, h2idle, -, -, -, -, -, -, -, -, -, h2kam, h2utm, h2lh, h2kaf, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2fa⟩ := hin2 hrange
  have hnlt : ¬ c.send.una.val < ack.val := by omega
  have h2una' : c2.send.una = c.send.una := by rw [h2una]; simp [hnlt]
  have h2next' : c2.send.next = c.send.next := by rw [h2next]; simp [hnlt]
  have hne1 : c.state ≠ .FinWait1 := by rw [hest]; intro hh; cases hh
  have hne2 : c.state ≠ .Closing := by rw [hest]; intro hh; cases hh
  have hne3 : c.state ≠ .LastAck := by rw [hest]; intro hh; cases hh
  have h2fk : c2.send.fin = c.send.fin ∧ c2.keep_alive_owed = c.keep_alive_owed := by
    obtain ⟨hF, hT⟩ := h2fa
    exact bool_cases (fun h => ⟨(hF h).2.2.2.2.2.1, (hF h).2.2.2.2.2.2⟩)
      (fun h => ⟨((hT h).2.2.2 hne1 hne2 hne3).2.2.2.2.2.1,
        ((hT h).2.2.2 hne1 hne2 hne3).2.2.2.2.2.2⟩)
  have h2buf : c2.send.buffer = c.send.buffer := (hwin2 hrange).2.2.2 hnlt
  obtain ⟨s_rtt, s_ro, s_urg, s_rt, s_us, s_ps, s_os, s_off, -⟩ := hsame hne1 hne2 hne3 hrange hnlt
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
      c4.now = c3.now ∧ c4.reopen = c3.reopen ∧ IdleView c3 c4 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [h3.2.2.2]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  -- The ECN steps.
  have h54 : c5.rtt_config = c4.rtt_config ∧ c5.timers = c4.timers ∧ c5.send = c4.send ∧
      c5.reopen = c4.reopen ∧ IdleView c4 c5 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  -- The text stage.
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) =
      c.recv.edge.val := by clear h3wake; omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.recv.early.rows) c.recv.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨c6', hc6', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
    (Or.inl h5st) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [h5recv]; exact hwf) (by rw [h5recv]; exact hruns) (by rw [h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hnot) hbytes
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
  dsimp only [TakeTextBytesPost] at htake
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h6rt, h6tw, h6per, h6idl, h6wake, -⟩ := htake
  have h6st : c6.state = .Established := by rw [heq]; exact h5st
  have v56 : IdleView c5 c6 := by
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      h6idl, h6rt, rfl, rfl, rfl⟩
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; intro hh; cases hh)
  have e6 : c6.rtt_config = c5.rtt_config ∧ c6.send = c5.send ∧ c6.now = c5.now := by
    rw [heq]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h2tw, h2twf, h2wake⟩ :=
    htwk (by rw [hest]; intro hh; cases hh) (by rw [hest]; intro hh; cases hh)
  refine ⟨?_, ?_, ?_, ?_, ?_, h6st, ?_, ?_, ?_, ?_⟩
  rotate_left 8
  · have v : IdleView c3 { c6 with owes := c6.owes || tailOwes c6 u } :=
      ((h43.2.2.2.2.2.trans h54.2.2.2.2).trans v56).trans
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨v3rtt, v3ro, v3ret, v3os, v3id, v3kam, v3utm⟩ := v3
    have vs : ({ c6 with owes := c6.owes || tailOwes c6 u } : conn.Conn B E).send = c2.send := v.send.trans h3.2.1
    refine ⟨vs, by rw [vs]; exact h2iss, by rw [vs]; exact h2max, by rw [vs]; exact h2buf,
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
  · show c6.reopen.tw_at_far = _
    have e3 : c3.reopen = c2.reopen := by rw [hc3eq]
    rw [show c6.reopen = c5.reopen by rw [heq], h54.2.2.2.1, h43.2.2.2.2.1, e3]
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
    rw [h']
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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s.clock c' ∧
    (c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.reopen.tw_at_far =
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
      (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hak hbytes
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
  · intro htw; rw [hst] at htw; cases htw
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
      obtain ⟨⟨_, added⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := h1
      cases added with
      | none =>
        rw [← ok_inj h]
        exact ⟨⟨a1, a2, a3, a4, a5⟩, a6, hn1⟩
      | some idx =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6, b7⟩ := record_sack_recent_ack iR iM eR eM hc2
        obtain ⟨⟨d1, d2, d3, d4, d5⟩, d6, d7⟩ := refresh_ack iR iM eR eM h
        exact ⟨⟨d1.trans (b1.trans a1), d2.trans (b2.trans a2), d3.trans (b3.trans a3),
          d4.trans (b4.trans a4), d5.trans (b5.trans a5)⟩, d6.trans (b6.trans a6),
          d7.trans (b7.trans hn1)⟩

theorem join_early_held_ack {c c' : conn.Conn B E}
    (h : arrive.Conn.join_early_held iR iM eR eM c = ok c') :
    AckKeep c c' ∧ c'.ack_owed = true := by
  unfold arrive.Conn.join_early_held at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨h1, h2, -⟩ := refresh_ack iR iM eR eM h
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩, h2⟩
  · rw [← ok_inj h]; exact ⟨AckKeep.refl _, rfl⟩

private theorem sat_add_u8_val' (a b : U8) :
    (core.num.U8.saturating_add a b).val = min (a.val + b.val) U8.max := by
  unfold core.num.U8.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U8 = U8.max := by scalar_tac
  rw [hmax]
  change min U8.max (a.val + b.val) % 2 ^ UScalarTy.U8.numBits = min (a.val + b.val) U8.max
  have hlt : min U8.max (a.val + b.val) < 2 ^ UScalarTy.U8.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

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
      have hv := sat_add_u8_val' c.recv.unacknowledged 1#u8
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
      have h1 : AckKeep c c1 ∧ (c.ack_owed = true → c1.ack_owed = true) := by
        split at hc1
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨_, _⟩, -, hc1⟩ := bind_ok_inv hc1
          simp only [uncurry_apply_pair] at hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact ⟨AckKeep.refl _, id⟩
        · obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c2, hc2, hc1⟩ := bind_ok_inv hc1
          obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := write_uncovered_ack iR iM eR eM hc2
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨_, -, hc1⟩ := bind_ok_inv hc1
          obtain ⟨c3, hc3, hc1⟩ := bind_ok_inv hc1
          have h3 : AckKeep c c3 ∧ (c.ack_owed = true → c3.ack_owed = true) := by
            split at hc3
            · rw [← ok_inj hc3]
              exact ⟨⟨a1, a2, a3, a4, a5⟩, fun hh => by rw [← hh]; exact a6⟩
            · obtain ⟨⟨b1, b2, b3, b4, b5⟩, b6⟩ := join_early_held_ack iR iM eR eM hc3
              exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩,
                fun _ => b6⟩
          rw [← (Prod.mk.inj (ok_inj hc1)).1]; exact h3
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      obtain ⟨t1, t2, t3, -, t5, t6, t7, t8, t9⟩ := text_taken_arm iR iM eR eM hc2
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

/-- `reset` on an ESTABLISHED row closes it (RFC 9293 section 3.10.7.4: the
connection is aborted; no saved TIME-WAIT and no LISTEN to return to). -/
theorem reset_closed {c d : conn.Conn B E} (hst : c.state = .Established)
    (h : arrive.Conn.reset iR iM eR eM c = ok d) : d.state = .Closed := by
  unfold arrive.Conn.reset at h
  rw [hst] at h
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
  obtain ⟨c_cl, hc_cl, hc4⟩ := bind_ok_inv hc4
  have hcl : c_cl.state = .Closed := by
    unfold arrive.Conn.close_row at hc_cl
    obtain ⟨_, -, hc_cl⟩ := bind_ok_inv hc_cl
    simp only [lift, bind_ok] at hc_cl
    obtain ⟨⟨_, _⟩, -, hc_cl⟩ := bind_ok_inv hc_cl
    rw [← ok_inj hc_cl]
  obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
  obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
  obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
  obtain ⟨_, -, hc4⟩ := bind_ok_inv hc4
  obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hc5
  rw [← ok_inj h, ← ok_inj hc4]
  exact hcl

/-- `arrive_text` and the delayed ACK on an ESTABLISHED row and a segment
without FIN that leaves the row ESTABLISHED: the facts of `take_text_arm`
(`note_urgent` and the text stage's other branches keep the bookkeeping;
an ACK owed stays owed). -/
theorem arrive_text_arm {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (hst : c.state = .Established)
    (hfinF : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false)
    (hU : c.timers.ack ≠ seq.FAR → 0 < c.recv.unacknowledged.val)
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hst' : c'.state = .Established) :
    c'.now = c.now ∧ c'.ack_delay_ms = c.ack_delay_ms ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    (c'.timers.ack = c.timers.ack ∨
      (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
        c'.timers.ack.val = min (c.now.val + c.ack_delay_ms.val) (seq.FAR.val - 1))) ∧
    (c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.recv.next ≠ c.recv.next → c'.ack_owed = true ∨ c'.timers.ack ≠ c.timers.ack) := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨s0, tt⟩, hsb, h⟩ := bind_ok_inv h
  rw [hst] at hsb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsb)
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
      exact ⟨⟨a1, a2, a3, a4, a5.trans hst.symm⟩, a6, a7⟩
    · rw [← ok_inj hc1]; exact ⟨⟨rfl, rfl, rfl, rfl, hst.symm⟩, rfl, rfl⟩
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6, k7⟩ := h1
  have k1' : c1.timers.ack = c.timers.ack := by rw [k1]
  have hU1 : c1.timers.ack ≠ seq.FAR → 0 < c1.recv.unacknowledged.val := by
    rw [k1', k2]; exact hU
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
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
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := take_text_arm iR iM eR eM hU1 hc3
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
    have hcl := reset_closed iR iM eR eM (by rw [h2st, k5, hst]) h
    rw [hcl] at hst'; cases hst'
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.state = .Established ∧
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
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, hackk, -⟩ :=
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
    hackk (by rw [hest]; intro hh; cases hh) (by rw [hest]; intro hh; cases hh)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -, -, -, -, -, -, -, -, -, -, h2delay, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hfa⟩ := hin2 hrange
  have h2ack : c2.ack_owed = c.ack_owed :=
    bool_cases (fun h => (hfa.1 h).2.2.2.1) (fun h =>
      ((hfa.2 h).2.2.2 (by rw [hest]; intro hh; cases hh)
        (by rw [hest]; intro hh; cases hh) (by rw [hest]; intro hh; cases hh)).2.2.2.1)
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
            have : c3.recv = c.recv := by rw [hc3eq]; exact h2recv
            rw [this]; exact env.next_lim)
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
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2] at hm5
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hU5 : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val := by
    rw [e5timer, e5unack]; exact hm.ack_timer_unacked hft hnss
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.recv.early.rows) c.recv.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hfin'
  obtain ⟨c6', hc6', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
    (Or.inl h5st) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [h5recv]; exact hwf) (by rw [h5recv]; exact hruns) (by rw [h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hnot) hbytes
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -⟩ := hpost
  have h6st : c6.state = .Established := by rw [heq]; exact h5st
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := arrive_text_arm iR iM eR eM h5st hfin' hU5 hc6 h6st
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; intro hh; cases hh)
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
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
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp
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
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hdelay : c.ack_delay_ms.val ≤ 200 := hwf.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -, -, -, -, -,
    -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ :=
    go_slice_arm (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle
      (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  -- RCV.NXT after the text stage, against the log with the arrival.
  obtain ⟨c5, c6, -, hk, -, hx, -, hncl⟩ := goStep_slice_recv hRows hslot hmatch0 env hrecv hseg
    hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata samp hsamp
  have hk5 := hk
  obtain ⟨-, -, -, h5st, -⟩ := hk5
  obtain ⟨-, hrcv6, -, -, -, hpost⟩ := hx
  have h6st : c6.state = .Established := by
    dsimp only [ArriveTextOpenPost] at hpost; rw [hpost.1]; exact h5st
  obtain ⟨u, -, hc'⟩ := hncl (by rw [h6st]; intro hh; cases hh)
  have hrecv' : c'.recv = c6.recv := by rw [hc']
  have hx6 : openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp = x := by
    show _ = openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp
    rw [hrecv']
  rw [hx6] at hrcv6
  obtain ⟨rs', hrs', hrs'n, -⟩ := hrcv6
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show (procInc inc [Entry.received x m]).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : inc'.agreed = inc.agreed := rfl
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hst' : c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent := by
    rw [a0]; exact ⟨(by intro hh; cases hh), (by intro hh; cases hh), (by intro hh; cases hh)⟩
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
    (TcpLayerTopCloseSpec.connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val := by
  unfold TcpLayerTopCloseSpec.connRtoU64
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hcast_far : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits, hfar]
  by_cases hgt : c.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < c.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val := hgt
      omega
    simp only [hgt, ↓reduceIte]; omega
  · have hlev : c.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ ((UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val) := hgt
      omega
    simp only [hgt, ↓reduceIte]
    rw [UScalar.cast_val_eq]
    have h64 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by simp [UScalarTy.numBits]
    rw [h64, Nat.mod_eq_of_lt (by omega)]
    omega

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

#print axioms rto_deadline_armed

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopFrame (Fld rowMatchesInc_ofFields)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- `ProcRowOk` of the processed row on the same-ACK slice (`goStep_slice_take`'s
branch with SEG.ACK = SND.UNA), from the clauses this module proves and the
rest as named premises (`h_*`, each the clause's body for `c'`, `inc'`, `l'`).
Proved here: `RowMatchesInc.ts_sync` (`go_slice_ts_sync`),
`RowMatchesInc.snd_sync` (`go_snd_sync`, with the send shift from `HostReads`,
`snd_shift_of_slot`) and
`ack_timer_unacked` inside `slot_wf`'s match (`goStep_slice_ack_armed`); the
timer clauses `persist_floor`, `persist_at_una`, `time_wait_exact`,
`rtt_min_floor` from the supplied actual receive certificate; `time_wait_only` and
`timers_wake_eq` (`go_slice_keep` and the old row's `NotBeforeInv`);
`active_open_syn_due` (the row stays ESTABLISHED); `ack_deadline_armed`
(`goStep_slice_ack_armed`); `syn_una_iss_sync` (the send side kept) and
`send_max_le_buf` from its actual source certificate; `rto_floor` (the retransmission timer kept, or armed by
`handle_ece` at now + RTO); `user_timeout_valid`, `idle_positive_and_eligible`
and `idle_deadlines_exact` (idle off: kept; idle on: `heard` re-arms);
`from_tw_clear` (the reopen state kept, and an ESTABLISHED row is not
reopened); `unacked_rto_armed` (the old log's earliest outstanding octet,
`go_earliestOutstanding`, and the old row's `DueInv` clause with the timer
kept, or `rto_deadline_armed` with it armed by `handle_ece`, under `hclk`,
`hnow'` and `hready`); the retransmission half of `zwp_armed`
(SND.UNA < SND.NXT: octets outstanding, so `unacked_rto_armed`); in `slot_wf` the keep-alive and user-timeout bounds, the idle
setting, the RTO range, and the keep-alive, SND.UNA, outstanding, last-heard
and probe times (kept or set to now).
`hfields` is every other field of the processed row's
match, and `h_slot_wf` is the rest of `slot_wf` given that match. -/
theorem goStep_slice_procRowOk {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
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
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (m : RecvMore)
    -- the record's new last log
    (hx : x = openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc [Entry.received x m])
    (hl' : l' = l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    -- the fields of the processed row's match other than `ts_sync`, `ack_timer_unacked`
    -- and `snd_sync`
    (hfields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    -- the other clauses of `ProcRowOk`
    (h_gen_mono : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
    g.val ≤ c'.generation.val)
    (h_cold_mask_sound : ColdMaskSound c')
    (h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None)
    (h_live_no_close_report : c'.state ≠ .Closed →
    c'.reports.close = conn.CloseReport.None)
    (h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv.buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (h_retrans_limits_wf : c'.retrans.r1_ms = 3000#u64 ∧
    c'.retrans.r2_syn_ms = 180000#u64 ∧
    (c'.retrans.r2_ms = seq.FAR ∨ 3000 < c'.retrans.r2_ms.val))
    (h_ts_offset_sync : HasFourTuple c'.state →
    let net := match c'.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    c'.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
        (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296)
    (h_receive_shift_sync : HasFourTuple c'.state →
    c'.agreed.receive_shift.val =
      (match c'.state, c'.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0))
    (h_pre_sync_clean : (c'.state = .Closed →
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .Listen →
      c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
    (c'.state = .SynSent →
      c'.recv.fin = false ∧ c'.recv.buffer.len = 0#usize ∧
      c'.send.max.val ≤ c'.send.iss.val + 1 ∧
      c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      c'.recv.early.len = 0#usize))
    (h_rto_range : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000)
    (h_timers :
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s.clock c' ∧
      (c'.state = .TimeWait →
        c'.timers.time_wait.val =
          min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.reopen.tw_at_far =
          decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
      (1000 ≤ c'.rtt_config.minimum.val ∧
        c'.rtt_config =
          { granularity := 1#u64, initial_rto := 1000#u64,
            minimum := 1000#u64, maximum := some 60000#u64 }))
    (h_send_max_le_buf : c'.send.max.val ≤ textStart c' + c'.send.buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (h_slot_wf : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' →
      RingWf (bufLaw laws) c'.recv.buffer ∧
      RingWf (bufLaw laws) c'.send.buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv.buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send.buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.recv.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) c'.recv.early c'.recv.next.val
        (min c'.recv.edge.val
          (c'.recv.next.val +
            (((bufLaw laws).view c'.recv.buffer.storage).length - c'.recv.buffer.len.val))) ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.challenge.limit.val ∧
      (c'.state = .Closed →
        c'.owes = (match c'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
        c'.timers.wake = seq.FAR ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      (c'.state = .Listen →
        c'.timers.wake = seq.FAR ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
        c'.generation.val > 0) ∧
      (HasFourTuple c'.state →
        seq.CYCLE.val ≤ c'.send.iss.val ∧
        c'.send.iss.val ≤ c'.send.una.val ∧
        c'.send.una.val ≤ c'.send.next.val ∧
        c'.send.next.val ≤ c'.send.max.val ∧
        c'.send.max.val < seq.LIMIT.val ∧
        c'.send.max.val - c'.send.una.val ≤ 1073741826 ∧
        c'.send.window.val ≤ 1073741824 ∧
        c'.send.max_window.val ≤ 1073725440 ∧
        c'.agreed.send_shift.val ≤ 14 ∧
        c'.agreed.receive_shift.val ≤ 14 ∧
        seq.CYCLE.val ≤ c'.recv.irs.val ∧
        c'.recv.irs.val ≤ c'.recv.next.val ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
        c'.recv.edge.val < seq.LIMIT.val - 1 ∧
        (RttProofs.config c'.rtt_config).Valid ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        TxChecksumAndMtuOk c' ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
          (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send.buffer.len.val) ∧
          (at'.val < c'.send.una.val → c'.send.buffer.len.val = 0)) ∧
        c'.recv.edge.val - c'.recv.next.val ≤
          ((bufLaw laws).view c'.recv.buffer.storage).length - c'.recv.buffer.len.val ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
          c'.generation.val > 0))
    (h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
    RowReadyOrDeferred c')
    -- for `unacked_rto_armed`: the host clock does not go back, the row's clock is at
    -- most the host's, and a row ready to send or deferred stays so
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hready : RowReadyOrDeferred c → RowReadyOrDeferred c')
    -- the persist half of `zwp_armed` (SND.UNA = SND.NXT)
    (h_zwp_persist : ∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
    0 < c'.send.buffer.len.val →
    c'.send.una = c'.send.next →
      RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_fin_queued_progress : c'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred c' ∨
    c'.send.una.val < c'.send.max.val ∨
    c'.timers.persist ≠ seq.FAR ∨
    seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_fin_queued_ready : c'.send.fin = conn.Fin.Queued →
    c'.send.una = c'.send.max → c'.send.buffer.len = 0#usize →
    RowReadyOrDeferred c')
    (h_unsent_progress : HasFourTuple c'.state →
    c'.state ≠ .SynSent →
    0 < c'.send.buffer.len.val →
    c'.send.una = c'.send.max →
    RowReadyOrDeferred c' ∨
    c'.timers.persist ≠ seq.FAR ∨
    seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)
    (h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true)
    (h_pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened →
    c'.reports.pending = true ∧ s'.reports_owed = true) :
    ProcRowOk mem laws config key s' l' at_ c' inc' := by
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, o_rlo, o_rhi, o_kaf, o_us,
    o_os, o_lh, -, -, -, hroom, o_ps, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have o_kam := hwf.2.2.2.2.2.2.2.2.2.2.1
  have o_utm := hwf.2.2.2.2.2.2.2.2.2.2.2.1
  have o_iff := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rw [hest]; intro hh; cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  obtain ⟨t1, t2, t3, t4⟩ := h_timers
  have hts := go_slice_ts_sync (bufLaw laws) (runsLaw laws) (l' := l') (nm' := slotRecordId at_ c')
    (bts := bts)
    env hmatch0 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle (by have := hedge; omega) hseg hrst hsyn hack
    hgo hrun hest hrfin hfin hverd hbytes (ce && ecnOn c)
    (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp m
  obtain ⟨a1, a2⟩ := goStep_slice_ack_armed (s' := s') hRows hDue hslot hcs_nm hmatch0 env hrecv
    hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hfin hverd hce_back hbytes hdata samp hsamp
    m
  obtain ⟨-, -, k_una, k_next, k_now, h'st, h'tw, h'twf, h'wake, hsend, k_iss, k_max, k_buf, k_fin, k_rtt,
    k_ro, -, k_rt, k_us, k_ps, k_os, k_idle, k_kam, k_utm, k_off, k_on, _⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hrfin
      hfin hverd hak hbytes o_kam o_utm o_iff o_os
  -- SND.UNA is past the ISS: an ESTABLISHED row has its SYN acknowledged.
  have hsa : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    have hle0 := env.iss_le_una
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
    rcases hne heq with h | h | h | h <;> rw [hest] at h <;> cases h
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (Or.inl hest)
    (by rw [hcs_nm]; simp) hmatch0 hsa env.una_le_max
  -- The clock clauses of `slot_wf`: SND.UNA's, the outstanding, keep-alive, last-heard and
  -- probe times are at most now; the RTO is in range.
  have w_kaf : c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val := by
    rw [k_now]
    cases hid : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e1, e2⟩ := k_off hid
      rw [e1, e2]; exact ⟨o_kaf, o_lh⟩
    | On =>
      obtain ⟨-, e1, e2, -⟩ := k_on hid
      rw [e1, e2]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have w_us : c'.retrans.una_since.val ≤ c'.now.val := by
    rw [k_now]; rcases k_us with h | h <;> rw [h]; exact o_us
  have w_os : c'.outstanding_since.val ≤ c'.now.val := by
    rw [k_now]; rcases k_os with h | h <;> rw [h]; exact o_os
  have w_ps : c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val := by
    rw [k_now]
    rcases k_ps with h | h
    · rw [h]; exact o_ps
    · exact Or.inl h
  -- The idle clauses.
  have hidl_dl := hNB.idle_deadlines_exact at_ c hslot
  have hidle_cl : (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c')) := by
    cases hid : c.idle with
    | Off =>
      obtain ⟨e_idle, e_ka, e_ut, e_kao, -, -⟩ := k_off hid
      obtain ⟨d_min, d_kao, d_off, -⟩ := hidl_dl
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hid
      have hfar_idle : c'.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [e_idle, d_min, f_ka, f_ut, Nat.min_self]
      refine ⟨fun hne => absurd (e_ut.trans f_ut) hne, fun hne => absurd hfar_idle hne,
        ⟨by rw [hfar_idle, e_ka, e_ut, f_ka, f_ut, Nat.min_self], fun _ => e_kao.trans f_kao,
          fun _ => ⟨e_ka.trans f_ka, e_ut.trans f_ut, e_kao.trans f_kao⟩,
          fun hon => by rw [k_idle, hid] at hon; cases hon⟩⟩
    | On =>
      obtain ⟨e_kao, -, -, hcl⟩ := k_on hid
      exact ⟨hcl.ut_valid, hcl.idle_pos,
        ⟨hcl.idle_min, fun _ => e_kao, (fun hoff => by rw [k_idle, hid] at hoff; cases hoff),
          fun _ => ⟨hcl.ka_exact, hcl.ut_exact⟩⟩⟩
  have hfar60 : 60000 < seq.FAR.val := by unfold seq.FAR; decide
  subst hx hinc' hl'
  -- `unacked_rto_armed`: the earliest outstanding octet is the old log's
  -- (`go_earliestOutstanding`), so the old row's `DueInv` clause gives SND.UNA < SND.MAX and,
  -- with the retransmission timer kept, its arming; `handle_ece` arming it at now + RTO
  -- gives `rto_deadline_armed`.
  have h_unacked_rto_armed : ∀ t0, TcpProtoSpec.earliestOutstanding
      (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m]).agreed
      (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m]).proto =
        some t0 →
      c'.send.una.val < c'.send.max.val ∧
      (RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) := by
    intro t0 ht0
    obtain ⟨heq, -⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
      (bufLaw laws) (runsLaw laws) env hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
      (by rw [h'st]; trivial) k_iss k_una k_max
    rw [heq] at ht0
    obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ c inc t0 hact ht0
    refine ⟨by rw [k_una, k_max]; exact hlt, ?_⟩
    rcases k_rt.1 with hk | hk
    · rcases hdisj with h | h | h
      · exact Or.inl (hready h)
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (by rw [k_rtt]; omega))
    · rcases rto_deadline_armed c with h | h
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (by rw [k_rtt]; omega))
  -- the retransmission half of `zwp_armed`: with SND.UNA < SND.NXT (≤ SND.MAX, within
  -- 2^30 + 2) octets are outstanding, so `unacked_rto_armed` applies.
  have h_zwp_rto : c'.send.una.val < c'.send.next.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val := by
    intro hlt
    obtain ⟨-, -, -, w_nm, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    obtain ⟨heq, hold⟩ := TcpLayerTopDataGeneralGoAckSndRow.go_earliestOutstanding (m := m)
      (x := openRx c c.now.val bts arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
      (bufLaw laws) (runsLaw laws) env hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
      (by rw [h'st]; trivial) k_iss k_una k_max
    rw [k_una, k_next] at hlt
    have hne : (UInt32.ofNat c.send.una.val != UInt32.ofNat c.send.max.val) = true := by
      rw [bne_iff_ne, ne_eq]
      intro h
      have h2 := congrArg UInt32.toNat h
      simp only [UInt32.toNat_ofNat'] at h2
      have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
      rw [h32] at h2
      have := env.flight_le
      omega
    rw [hne] at hold
    simp only [↓reduceIte] at hold
    exact (h_unacked_rto_armed _ (heq.trans hold)).2
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m])
      (slotRecordId at_ c') c'
      (procInc inc [Entry.received
        (openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp) m]) := by
    apply rowMatchesInc_ofFields
    intro f
    by_cases hf1 : f = .ts_sync
    · subst hf1; exact hts
    · by_cases hf2 : f = .ack_timer_unacked
      · subst hf2; exact a2
      · by_cases hf3 : f = .snd_sync
        · subst hf3
          dsimp only [Fld.holds]
          exact TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (bufLaw laws) (runsLaw laws) env
            hmatch0 hest hsa hshift hseg hsyn hack rfl rfl hgo hsend
        · exact hfields f hf1 hf2 hf3
  exact {
    gen_mono := h_gen_mono
    cold_mask_sound := h_cold_mask_sound
    live_no_reset := h_live_no_reset
    live_no_close_report := h_live_no_close_report
    est_fin_none := fun _ => by rw [k_fin]; exact hRows.est_fin_none at_ c hslot hest
    rx_shift_eq := h_rx_shift_eq
    retrans_limits_wf := h_retrans_limits_wf
    syn_una_iss_sync := fun _ => by
      refine ⟨(fun h => by rw [h'st] at h; rcases h with h | h <;> cases h), fun h => ?_⟩
      rw [k_una, k_iss] at h
      rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 h with h1 | h1 | h1 | h1 <;>
        rw [hest] at h1 <;> cases h1
    ts_offset_sync := h_ts_offset_sync
    receive_shift_sync := h_receive_shift_sync
    pre_sync_clean := h_pre_sync_clean
    send_max_le_buf := fun _ => h_send_max_le_buf
    slot_wf := by
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w14, w15, w16⟩ := h_slot_wf hmatch'
      refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, by rw [k_kam]; exact o_kam,
        by rw [k_utm]; exact o_utm, by rw [k_idle, k_kam, k_utm]; exact o_iff, w14, w15,
        fun hft' => ?_⟩
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        x25, x26, x27, x28, x30⟩ := w16 hft'
      exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
        h_rto_range.1, h_rto_range.2, w_kaf.1, w_us, w_os, w_kaf.2,
        x25, x26, x27, x28, w_ps, x30⟩
    rto_floor := fun hne => by
      rcases k_rt.1 with h | h
      · rw [h] at hne ⊢
        obtain ⟨t, ht, hfl⟩ := hNB.rto_floor at_ c inc hact hne
        exact ⟨t, by rw [k_now]; exact ht, by rw [k_rtt]; exact hfl⟩
      · refine ⟨c'.now.val, Nat.le_refl _, ?_⟩
        rw [h, k_rtt, k_now, TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
          connRtoU64_val_far]
        omega
    persist_floor := t1
    persist_at_una := t2.clock_mono hclk
    time_wait_exact := t3
    time_wait_only := fun _ => by
      obtain ⟨a, b⟩ := hNB.time_wait_only at_ c hslot (by rw [hest]; intro hh; cases hh)
      exact ⟨h'tw.trans a, h'twf.trans b⟩
    user_timeout_valid := hidle_cl.1
    idle_positive_and_eligible := hidle_cl.2.1
    idle_deadlines_exact := hidle_cl.2.2
    rtt_min_floor := t4
    timers_wake_eq := by
      rcases h'wake with h | h
      · exact h
      · rw [h]; exact hNB.timers_wake_eq at_ c hslot
    owed_conn_replies := h_owed_conn_replies
    active_open_syn_due := fun hss => by rw [h'st] at hss; cases hss
    ack_deadline_armed := a1
    unacked_rto_armed := h_unacked_rto_armed
    zwp_armed := fun b hb hlen => ⟨h_zwp_persist b hb hlen, h_zwp_rto⟩
    fin_queued_progress := h_fin_queued_progress
    fin_queued_ready := h_fin_queued_ready
    unsent_progress := h_unsent_progress
    pending_reset_tracked := h_pending_reset_tracked
    pending_report_pullable := h_pending_report_pullable
    from_tw_clear := by
      rw [k_ro]
      cases hf : c.reopen.from_tw
      · rfl
      · have := (hRows.reopen_saved_sync at_ c inc hact hf).1
        rw [hest] at this; cases this }

end SliceRow

end TcpLayerTopDataGeneralGo
