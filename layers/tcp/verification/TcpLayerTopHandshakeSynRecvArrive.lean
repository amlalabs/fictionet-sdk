import TcpLayerTopHandshakeSynRecvFrontStep
import TcpLayerTopHandshakeSynRecvEndNextCases
import TcpLayerTopHandshakeSynRecvSettle
import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeSynRecvClose

/-! # Phase 1 (`Handshake`), SYN-RECEIVED arrival: the arrival obligation

RFC 9293 section 3.10.7.4 in SYN-RECEIVED. The front half of the arrival
(`SynRecvFront`, `synRecv_front`) follows the host from `Takes::arrive` to the
row's `arrive_open_with`; `SynRecvFront.take_spec` reads the selected-row take
(`take_general_synReceived_spec`) on it. This module joins that take to the
host steps of the SYN-RECEIVED arms and gives `ArriveObl`.

* `synRecv_arriveObl_of_row`: a transport arrival whose take answers
  `.Row at_` with a host `s'` in `TcpTopRel` after `[ev]`, on time, meets
  `ArriveObl` (the `.Done` answer, no reply to the IP layer).
* `take_synRecv_toListen_keep`: the passive SYN-RECEIVED row that returns to
  LISTEN (fourth check, a SYN in the window, `listen_again`) with no other
  row listening on an overlapping bound: the actual take answers `.Row at_`
  with the LISTEN row written back, the slot's other rows and the host's
  queues as they were.
* `take_synRecv_toListen_keep_step_rel`: that take, and
  `arrive_toListen_listen_step_rel` for the host after it.
* `arrive_transport_synRecv_toListen_keep`: `ArriveObl` for it.
* `take_synRecv_toListen_close`, `take_synRecv_toListen_close_step_rel`,
  `arrive_transport_synRecv_toListen_close`: the same return to LISTEN when
  another row listens on an overlapping bound of the port: `settle_listen`
  closes the row in place (`close_row`), and `arrive_toListen_close_step_rel`
  gives the host step.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvEndNextDefs (endEv)
open TcpLayerTopHandshakeSynRecvSettle (ListenConflict)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvArrive

open TcpLayerArrive (ok_inj)

/-! ## The arrival obligation from the selected row's host step -/

/-- A transport arrival whose take answers `.Row at_` with a host in
`TcpTopRel` after the events `es`, at the arrival's time and on time: the
arrival is `.Done` and meets `ArriveObl`. -/
theorem synRecv_arriveObl_of_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (at_ : Usize) (es : List (CallsEv Msg))
    (htake_arr : ∀ (r : Arrived) (s'' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s'') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s''))
    (htake : (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Row at_, s'))
    (hrel' : TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]))
    (hat : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) es)
    (htime : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  refine ⟨.Done, s', htake_arr _ _ htake, trivial, Or.inl ⟨es, ?_, hat, htime, ?_, ?_⟩⟩
  · simpa only [answer, List.append_nil] using hrel'
  · intro he
    cases he
  · intro value he
    cases he

#print axioms synRecv_arriveObl_of_row

/-! ## A passive row back to LISTEN, no other listener -/

/-- The actual take on a segment that sends a passive SYN-RECEIVED row back to
LISTEN (`arrive_open_with` answers no reply and `listenRow`), with no other
row listening on an overlapping bound of the port (`settle_listen` keeps the
row): `.Row at_`, the LISTEN row written back at `at_`, the other rows and the
host's fields as they were but the clock. -/
theorem take_synRecv_toListen_keep {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (hrel : TcpTopRel mem laws config key s l h)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (wr : Bool)
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hroom : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (rs : conn.ReopenState)
    (hrun : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, listenRow { row with now := eff } rs))
    (hno : ¬ ListenConflict mem s at_ row.ends.local_port row.bound) :
    (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) =
      ok (.Row at_, { s2 with rows := back2 (some (listenRow { row with now := eff } rs)) }) := by
  set row' := listenRow { row with now := eff } rs with hrow'
  let sb : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some row') }
  -- `settle_listen` keeps the row: no other slot listens on an overlapping bound.
  have hslot_b : SlotSome mem sb at_ row' := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by rw [F.back_count]; exact hn, hlt, F.back_at row'⟩
  have hno_b : ¬ ListenConflict mem sb at_ row'.ends.local_port row'.bound := by
    rintro ⟨j, r, hj, ⟨n, hn, hlt, hr⟩, hl, hp, hb⟩
    apply hno
    refine ⟨j, r, hj, ⟨n, ?_, hlt, ?_⟩, hl, hp, hb⟩
    · rw [← F.back_count row']; exact hn
    · rw [← F.back_other row' j hj]; exact hr
  have hsettle : Tcp.settle_listen mem sb at_ = ok (false, sb) :=
    TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec laws sb at_ row' hslot_b hno_b
  have hSettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem sb at_ { row with now := eff } row' sb :=
    ⟨fun _ => ⟨false, hsettle⟩, fun _ => rfl⟩
  have hm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun hc => absurd rfl hc.2⟩
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have H := F.take_spec hsr wr present ecr hmarks (fun _ => hwr)
  have htake := ((H.2 hroom .None row' 0#u8 none sb hrun hm hSettle).1 rfl)
  -- The report flag: a live row's pending report is already owed by the host.
  have hrep : (row'.reports.pending || sb.reports_owed) = sb.reports_owed := by
    change (row.reports.pending || s2.reports_owed) = s2.reports_owed
    rw [F.reports_owed]
    cases hr : s.reports_owed with
    | false => rw [hrel.host_queue.reports_owed_sound hr at_ row hslot]; rfl
    | true => exact Bool.or_true _
  rw [hrep] at htake
  exact htake

#print axioms take_synRecv_toListen_keep

/-- The passive SYN-RECEIVED row's return to LISTEN through the actual take:
the take answers `.Row at_`, and the host after it is in `TcpTopRel` with the
arrival's event, at its time and on time (`arrive_toListen_listen_step_rel`). -/
theorem take_synRecv_toListen_keep_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (wr : Bool)
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hroom : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (rs : conn.ReopenState)
    (hrs : rs.from_tw = false ∧ rs.tw_at_far = false)
    (hrun : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, listenRow { row with now := eff } rs))
    (hno : ¬ ListenConflict mem s at_ row.ends.local_port row.bound)
    -- The receiver's decision: the arrival returns the record to LISTEN.
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    let s' : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some (listenRow { row with now := eff } rs)) }
    (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, s') ∧
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev s'
  have htake := take_synRecv_toListen_keep hrel F hslot hsr wr hwr hroom rs hrun hno
  refine ⟨htake, ?_⟩
  have hn : row.now.val ≤ eff.val := by
    rw [F.eff_eq]
    exact Nat.le_trans (hrel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
  have hclk' : s'.clock = eff := F.clock2
  exact TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_listen_step_rel (s' := s') rs
    hrel hR hRows hNB hDue hslot hsr hop htw hcs_nm hm hact hxt hb hfits hretRoute hdispatch hrecv
    (by rw [hclk']; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn F.reports_owed F.advice_owed
    F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _)
    eff hn (by rw [hclk']) (F.back_at _) hrs
    (TcpLayerTopHandshakeSynRecvSettle.no_conflict_both s at_ row hno)

#print axioms take_synRecv_toListen_keep_step_rel

/-- `ArriveObl` for a segment that returns a passive SYN-RECEIVED row to
LISTEN, no other row listening on an overlapping bound. -/
theorem arrive_transport_synRecv_toListen_keep {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (htake_arr : ∀ (r : Arrived) (s'' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s'') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s''))
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (wr : Bool)
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hroom : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (rs : conn.ReopenState)
    (hrs : rs.from_tw = false ∧ rs.tw_at_far = false)
    (hrun : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, listenRow { row with now := eff } rs))
    (hno : ¬ ListenConflict mem s at_ row.ends.local_port row.bound)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨htake, hrel', hat, htime⟩ := take_synRecv_toListen_keep_step_rel hrel hR hRows hNB hDue F
    hslot hsr hop htw hcs_nm hm wr hwr hroom rs hrs hrun hno hact hxt hb hfits hretRoute hdispatch hrecv
  exact synRecv_arriveObl_of_row proto dg net bytes syns ce at_ _ htake_arr htake hrel' hat htime

#print axioms arrive_transport_synRecv_toListen_keep

/-! ## A passive row back to LISTEN, closed: another row listens -/

/-- The actual take on a segment that sends a passive SYN-RECEIVED row back to
LISTEN when another row listens on an overlapping bound of the port:
`settle_listen` closes the LISTEN row in place (`close_row`); `.Row at_`, the
closed row written back at `at_`, the other rows and the host's fields as they
were but the clock. -/
theorem take_synRecv_toListen_close {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (hrel : TcpTopRel mem laws config key s l h)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (wr : Bool)
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hroom : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (rs : conn.ReopenState)
    (hrun : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, listenRow { row with now := eff } rs))
    (hconflict : ListenConflict mem s at_ row.ends.local_port row.bound) :
    ∃ s' row2,
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (.Row at_, s') ∧
      arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (listenRow { row with now := eff } rs) = ok row2 ∧
      s'.clock = eff ∧ s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧
      s'.owed_len = s.owed_len ∧ s'.key = s.key ∧ s'.turn = s.turn ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row2) := by
  set row' := listenRow { row with now := eff } rs with hrow'
  let sb : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some row') }
  have hslot_b : SlotSome mem sb at_ row' := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by rw [F.back_count]; exact hn, hlt, F.back_at row'⟩
  have hyes_b : ListenConflict mem sb at_ row'.ends.local_port row'.bound := by
    obtain ⟨j, r, hj, ⟨n, hn, hlt, hr⟩, hl, hp, hb⟩ := hconflict
    refine ⟨j, r, hj, ⟨n, ?_, hlt, ?_⟩, hl, hp, hb⟩
    · rw [F.back_count row']; exact hn
    · rw [F.back_other row' j hj]; exact hr
  have hcl := TcpLayerTopCloseSpec.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row'
  obtain ⟨row2, hcl⟩ : ∃ row2, arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' = ok row2 := ⟨_, hcl⟩
  obtain ⟨back, hmut, hsettle⟩ := TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec laws sb at_
    row' row2 hslot_b hyes_b hcl
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 sb.rows at_ row' back hmut row2
  let s3 : Tcp M Bf Rn Rw Ow := { sb with rows := back (some row2) }
  have hSettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem sb at_ { row with now := eff } row' s3 :=
    ⟨fun _ => ⟨true, hsettle⟩, fun hn => absurd ⟨by rw [hsr], rfl⟩ hn⟩
  have hm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row' 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun hc => absurd rfl hc.2⟩
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have H := F.take_spec hsr wr present ecr hmarks (fun _ => hwr)
  have htake := ((H.2 hroom .None row' 0#u8 none s3 hrun hm hSettle).1 rfl)
  have hrep : (row'.reports.pending || s3.reports_owed) = s3.reports_owed := by
    change (row.reports.pending || s2.reports_owed) = s2.reports_owed
    rw [F.reports_owed]
    cases hr : s.reports_owed with
    | false => rw [hrel.host_queue.reports_owed_sound hr at_ row hslot]; rfl
    | true => exact Bool.or_true _
  rw [hrep] at htake
  refine ⟨s3, row2, htake, hcl, F.clock2, F.owed, F.owed_start, F.owed_len, F.key_eq, F.turn,
    F.reports_owed, F.advice_owed, F.deferred_mask, F.deferred_at,
    by rw [ecount]; exact F.back_count row', fun j hj => ?_, by rw [eread]; simp⟩
  rw [eread]; simp only [hj, ↓reduceIte]
  exact F.back_other row' j hj

#print axioms take_synRecv_toListen_close

/-- The passive SYN-RECEIVED row's return to LISTEN, closed in place, through
the actual take: the take answers `.Row at_`, and the host after it is in
`TcpTopRel` with the arrival's event, at its time and on time
(`arrive_toListen_close_step_rel`). -/
theorem take_synRecv_toListen_close_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (wr : Bool)
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hroom : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (rs : conn.ReopenState)
    (hrun : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, listenRow { row with now := eff } rs))
    (hconflict : ListenConflict mem s at_ row.ends.local_port row.bound)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    ∃ s', (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Row at_, s') ∧
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t ev
  obtain ⟨s', row2, htake, hcl, hclk, ho, hos, hol, hk, htu, hrp, had, hdm, hda, hcnt, hoth, hat⟩ :=
    take_synRecv_toListen_close hrel F hslot hsr wr hwr hroom rs hrun hconflict
  refine ⟨s', htake, ?_⟩
  exact TcpLayerTopHandshakeSynRecvClose.arrive_toListen_close_step_rel (s' := s') rs
    hrel hR hRows hNB hDue hslot hsr hop htw hcs_nm hm hact hxt hb hfits hretRoute hdispatch hrecv
    (by rw [hclk]; exact F.eff_eq) ho hos hol hk htu hrp had hdm hda hcnt hoth hat
    eff (by rw [hclk]) hconflict hcl

#print axioms take_synRecv_toListen_close_step_rel

/-- `ArriveObl` for a segment that returns a passive SYN-RECEIVED row to
LISTEN when another row listens on an overlapping bound of the port. -/
theorem arrive_transport_synRecv_toListen_close {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (htake_arr : ∀ (r : Arrived) (s'' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s'') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s''))
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (wr : Bool)
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hroom : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (rs : conn.ReopenState)
    (hrun : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, listenRow { row with now := eff } rs))
    (hconflict : ListenConflict mem s at_ row.ends.local_port row.bound)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨s', htake, hrel', hat, htime⟩ := take_synRecv_toListen_close_step_rel hrel hR hRows hNB hDue
    F hslot hsr hop htw hcs_nm hm wr hwr hroom rs hrun hconflict hact hxt hb hfits hretRoute
    hdispatch hrecv
  exact synRecv_arriveObl_of_row proto dg net bytes syns ce at_ _ htake_arr htake hrel' hat htime

#print axioms arrive_transport_synRecv_toListen_close

end TcpLayerTopHandshakeSynRecvArrive
