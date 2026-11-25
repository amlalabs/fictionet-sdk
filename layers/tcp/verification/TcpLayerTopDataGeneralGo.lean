import TcpLayerTopDataGeneralProcHost
import TcpLayerTopDataGeneralClassify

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

`arrive_process_step_rel_of_out`: `ProcOut` with no queued report gives the
host step.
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
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)}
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
      at_ row row' init inc x m rest inc' none)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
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
      Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (init := init)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal ?_
    (by simp) (fun n hn => by simp [Function.update, hn]) hout.reads hout.carried hout.syns
    hout.acks hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hout.gen hout.ends hout.not_closed hout.not_listen
    (by rw [hs'_clk, ← hclk_t]; exact hout.now_le) hout.deferred (hout.reports_none rfl)
    hout.advice hout.ok
  intro e he r hr
  obtain ⟨n, hn, -⟩ := hout.rest_reports e he r hr
  cases hn

/-- The row-level half of an open-row arrival that passed the ACK check. The
row `c` in slot `at_` (already stepped to the call's clock `t`) is in
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK
(`OpenEnv`); the segment `sg` decodes to `arv.segment`, is not a SYN the
host ignores and does not cross a SYN,ACK; it passed RFC 7323's checks
(no PAWS rejection, no missing TSopt), carries <ACK> without <RST> or
<SYN>; `arrive_ack_with` answered `Go` and `arrive_open_general_with` left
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
    SegRel sg arv.segment →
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
