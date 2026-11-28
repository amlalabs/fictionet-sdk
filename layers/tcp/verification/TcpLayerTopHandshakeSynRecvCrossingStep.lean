import TcpLayerTopHandshakeSynRecvCrossingAgreed
import TcpLayerTopHandshakeSynRecvCrossingRowEce

/-! # The SYN-RECEIVED crossing SYN,ACK step (`SynRecvCrossingStepOk`)

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: the step of the
SYN-RECEIVED row that takes the first SYN,ACK crossing its SYN. Its two halves
are the record's log under the `Agreed` the crossing completes
(`TcpLayerTopHandshakeSynRecvCrossingAgreed.crossing_step_log`) and the
per-slot clauses of the row `crossing_syn_ack` leaves
(`TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run`),
both read under `a' := crossingAgreed inc.agreed c'`.

* `CrossingStepFacts`: the named inputs the two halves still take on the arm's
  run: the decoded Window Scale option against the segment's, the log facts of
  the awaited row (`AwaitedLog`), no send shift without scaling, the
  awaited-row reads where Timestamps turn on, and the ECN marking rule of the
  crossing decision.
* `synRecvCrossing_step`: the conclusion of `SynRecvCrossingStepOk` from the
  arm's premises and `CrossingStepFacts`.
* `SynRecvCrossingStepInputs`, `synRecvCrossingStepOk_of`,
  `synRecvCrossingArm_of`: the same over every arm run, and
  `SynRecvCrossingArm` from it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision SynRecvCrossingStepOk SynRecvCrossingLog)
open TcpLayerTopHandshakeSynRecvCrossingAgreed (AwaitedLog crossingAgreed)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvCrossingStep

/-- Named: the inputs the two halves of the step still take, for the row `row`
matched to its last log `inc` and the crossing decision `x`.

* `awaited`: the log facts of the row awaiting the crossing SYN,ACK, given that
  the log has counted no SYN,ACK of the peer (`AwaitedLog.no_synack`, which
  `synRecvCrossing_step` reads from `RowMatchesInc.syn_recv_awaited_no_synack`).
* `shiftOff`: no send shift without window scaling.
* `fresh`: on a row whose Timestamps turn on at the crossing, what the
  awaited row reads (the last ACK sent at RCV.NXT = IRS + 1, no data sent,
  the TS byte count unset, no timestamp state on the log, our SYNs carry
  TSopt).
* `mayMark`: the crossing decision opens no ECN marking the log did not. -/
structure CrossingStepFacts {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (x : Rx) : Prop where
  awaited : (peerSyns inc.proto).any (·.isSynAck) = false → AwaitedLog row inc.proto
  shiftOff : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0
  fresh : row.agreed.stamps = .Off → TcpLayerUser.connSynTimestampOffer row = true →
    row.last_ack_sent = row.recv.next ∧ row.recv.next.val = row.recv.irs.val + 1 ∧
    (∀ t, bytesSent inc.proto t = 0) ∧ row.send_cold.ts_bytes.val < 2147483648 ∧
    row.send_cold.ts_bytes_at.val ≤ row.now.val ∧ tsState inc.agreed inc.proto = none ∧
    (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true
  mayMark : ecnMayMark (inc.proto ++ [.received x]) = true → ecnMayMark inc.proto = true

/-- The conclusion of `SynRecvCrossingStepOk` on one arm run: with
`a' := crossingAgreed inc.agreed c'`, the log half from `crossing_step_log`
and the row half from `synRecvCrossing_procRowOk_of_run`, the latter reading
`Same` and the crossing test from the former. -/
theorem synRecvCrossing_step {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (hrep : TcpSegmentRfc.Rep decoded.options seg.options)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1))
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg.stamps decoded.options.window_scale = ok c')
    (facts : CrossingStepFacts row inc
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued)) :
    ∃ a' : Agreed,
      SynRecvCrossingLog mem config key l now cs (slotRecordId at_ row) init inc
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip
        (crossingInc inc a'
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip) ∧
      ProcRowOk mem laws config key
        { ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed }
        (l ++ [procEv (slotRecordId at_ row) inc.pair
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip])
        at_ c'
        (crossingInc inc a'
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip) := by
  have hws : decoded.options.window_scale.map (·.val) = seg.wsValues.head? := by
    rw [TcpSegmentRfc.wsValues_eq]
    exact hrep.ws
  have aw : AwaitedLog row inc.proto :=
    facts.awaited (hm.syn_recv_awaited_no_synack hsr crossing.awaited)
  obtain ⟨hcross, hsame, hlog⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingAgreed.crossing_step_log F hRel hR hRows hslot hsr hcs_nm hm
      hunicast hloc_eq hret hbelow_eq hnet_pair env hseg crossing hfin hws aw facts.shiftOff
  exact ⟨crossingAgreed inc.agreed c', hlog,
    TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run F hRel hRows hNB hslot hsr
      hcs_nm hm env hseg hgen crossing hfin rfl rfl rfl rfl env.paws hsame hcross hws facts.fresh
      facts.mayMark⟩

#print axioms synRecvCrossing_step

/-- Named: `CrossingStepFacts` on every run of the marked arm, under exactly
the premises `SynRecvCrossingStepOk` gives. -/
def SynRecvCrossingStepInputs : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA) →
    network_of srcA dstA = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    syns_of dg = ok syns →
    ce_of net dg = ok ce →
    segIn.facts.ce = ce →
    (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false →
    seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    SegRel sg seg →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1) →
    CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply →
    arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg.stamps decoded.options.window_scale = ok c' →
    (row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val) →
    CrossingStepFacts row inc
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued)

/-- `SynRecvCrossingStepOk` from its named inputs. -/
theorem synRecvCrossingStepOk_of (inputs : SynRecvCrossingStepInputs) : SynRecvCrossingStepOk := by
  unfold SynRecvCrossingStepOk
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn decoded
    seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c1 c' sack sack_len ce'
    F hRel hR hRows hNB hDue hslot hsr hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq hunicast
    hack_hdr hloc_eq hret hbelow_eq hnet_pair wr hrw hnot env hseg hrep hopen hce' hgen crossing hfin
    hchallenge
  exact synRecvCrossing_step F hRel hR hRows hNB hslot hsr hcs_nm hm hunicast hloc_eq hret hbelow_eq
    hnet_pair env hseg hrep hgen crossing hfin
    (inputs F hRel hR hRows hNB hDue hslot hsr hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq hunicast
      hack_hdr hloc_eq hret hbelow_eq hnet_pair wr hrw hnot env hseg hopen hce' hgen crossing hfin
      hchallenge)

#print axioms synRecvCrossingStepOk_of

/-- The dispatch's `SynRecvCrossingArm` from the step's named inputs. -/
theorem synRecvCrossingArm_of (inputs : SynRecvCrossingStepInputs) :
    TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArm :=
  TcpLayerTopHandshakeSynRecvCrossingArm.synRecv_crossing_arm (synRecvCrossingStepOk_of inputs)

#print axioms synRecvCrossingArm_of

end TcpLayerTopHandshakeSynRecvCrossingStep
