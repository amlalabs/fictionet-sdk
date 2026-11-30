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

/-! # TcpLayerTopDataGeneralGo: the statement: ProcOut, the arrival step from it, SegRel from the decode, GoStep -/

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

end TcpLayerTopDataGeneralGo
