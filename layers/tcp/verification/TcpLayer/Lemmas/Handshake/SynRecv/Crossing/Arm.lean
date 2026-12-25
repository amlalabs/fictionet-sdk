import TcpLayer.Effect.Arrive.OpenTimerStep
import TcpLayer.Lemmas.Data.General.Go.Out
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Host.ArriveProcessStepRel
import TcpLayer.Lemmas.Data.General.Proc.Host.HandoffIssued
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Arrive.CrossingSynAck
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # The SYN-RECEIVED crossing SYN,ACK (`SynRecvCrossingArm`)

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: in a
simultaneous open, the SYN-RECEIVED row awaiting the peer's SYN,ACK takes the
first SYN,ACK crossing its own SYN (SEG.SEQ the peer's ISN, SEG.ACK covering
our SYN). Its duplicate SYN is answered with an ACK, outside the window or by
the challenge ACK the SYN check owes (RFC 5961 sections 4.2 and 7), and its
options complete the negotiation the crossed initial SYNs left open:
Timestamps when our SYN offered them and the peer's SYN did not, window
scaling when the peer's SYN carried none (`crossing_syn_ack`).

The run (`CrossingTimestampOutcome`) marks the row `Arrived` and changes only
what it owes (`NonProcRow`); `crossing_syn_ack` then settles the marker and
takes the options. The record's log takes the decision `crossingDecision`:
answered with an ACK, no CE mark honoured (the mark is read only on the
processing path past the ACK check), not throttled, with the SYN,ACK's TSval. Because the options can
turn Timestamps or window scaling on, the record's last log is read from then
on under another `Agreed`, as at the SYN-SENT crossing
(`TcpLayerTopHandshakeSynSentCrossingStep.crossingInc`).

* `crossing_syn_ack_arrived_frame`: `crossing_syn_ack` on an `Arrived` row
  keeps the record id, the four-tuple, the state, the clock, the reports, the
  retransmission state, what the row owes and the deferred bits of the cold
  mask, keeps the cold mask sound, and settles the marker.
* `crossing_final_frame`: the same of the final row against the row before
  the arrival.
* `crossingDecision`, `crossingDecision_tsVal`: the record's decision, with the
  SYN,ACK's TSval, the one the native run adopts.
* `SynRecvCrossingStepOk`: what is left of the step: an `Agreed` under which
  the record's last log, with the decision appended, is read
  (`SynRecvCrossingLog`: `HostReads`, the SYN option agreement and the ACK
  deadlines), and the per-slot clauses of the final row (`ProcRowOk`).
* `synRecv_crossing_arm`: `SynRecvCrossingArm` from it, through the host step
  `TcpLayerTopDataGeneralProcHost.arrive_process_step_rel` (which reads no
  action of the decision) and the host's take of the row (`synRecv_take_none`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome crossingMarked)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (NonProcRow owing)
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvCrossingArm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The native row -/

section native

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A cold-mask refresh changes only the mask, keeps its deferred bits and
leaves it sound. -/
theorem refresh_frame (x c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok c') :
    c' = { x with incarnation.cold_mask := c'.cold_mask } ∧ ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (x.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨-, sound⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM x c' h
  obtain ⟨mask, run, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [run] at h
  have e := ok_inj h
  subst e
  exact ⟨rfl, sound, deferred⟩

/-- The ECN choice of a settled crossing (RFC 3168 section 6.1.1: a host that
received a non-ECN-setup SYN,ACK does not set ECT): when its test holds ECN goes
off and no ECN-Echo is owed, otherwise both stay. Either way the Agreed changes
only in its ECN field and the ECN state only in its owed ECN-Echo. -/
theorem crossingSettled_ecn {B E : Type} (c : conn.Conn B E) (syn ece cwr : Bool) :
    let next := (TcpEffect.crossingSettled c syn ece cwr).incarnation
    next.agreed = { c.incarnation.agreed with ecn := next.agreed.ecn } ∧
      next.ecn = { c.incarnation.ecn with ece_owed := next.ecn.ece_owed } ∧
      (TcpEffect.crossingEcnOff syn ece cwr = true →
        next.agreed.ecn = .Off ∧ next.ecn.ece_owed = false) ∧
      (TcpEffect.crossingEcnOff syn ece cwr = false →
        next.agreed = c.incarnation.agreed ∧ next.ecn = c.incarnation.ecn) := by
  unfold TcpEffect.crossingSettled
  cases TcpEffect.crossingEcnOff syn ece cwr
  · exact ⟨rfl, rfl, nofun, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩

#print axioms crossingSettled_ecn

/-- `crossing_syn_ack` settles the crossing and updates ECN and the cold mask (a Window Scale
option on the crossed SYN,ACK is not taken: rfc/tcp/DEVIATIONS.md). The cold mask keeps its deferred bits and stays
sound. -/
theorem crossing_syn_ack_arrived_frame (c c' : conn.Conn B E) (sg : arrive.Seg)
    (arrived : c.incarnation.send_cold.crossing = .Arrived)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c sg = ok c') :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.state = c.state ∧ c'.now = c.now ∧
      c'.reports = c.reports ∧ c'.retrans = c.retrans ∧ c'.owes = c.owes ∧
      c'.ack_owed = c.ack_owed ∧ c'.reopen = c.reopen ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧ c'.incarnation.send_cold.crossing = .Settled := by
  obtain ⟨syn, ece, cwr, -, -, -, refresh⟩ :=
    TcpEffect.crossing_syn_ack_settled iR iM eR eM arrived h
  obtain ⟨e, sound, deferred⟩ := refresh_frame iR iM eR eM _ _ refresh
  exact ⟨(congrArg (·.generation) e).trans rfl, (congrArg (·.ends) e).trans rfl,
    (congrArg (·.state) e).trans rfl, (congrArg (·.now) e).trans rfl,
    (congrArg (·.reports) e).trans rfl, (congrArg (·.retrans) e).trans rfl,
    (congrArg (·.owes) e).trans rfl, (congrArg (·.ack_owed) e).trans rfl,
    (congrArg (·.reopen) e).trans rfl, deferred, sound,
    (congrArg (·.incarnation.send_cold.crossing) e).trans rfl⟩

#print axioms crossing_syn_ack_arrived_frame

end native

/-- The row the marked run leaves (`CrossingTimestampOutcome.row`, the marked
row with only what it owes changed), then `crossing_syn_ack`: against the row
`c` before the arrival. -/
theorem crossing_final_frame {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c1 c' : conn.Conn B E} {sg : arrive.Seg}
    (hrow : NonProcRow (crossingMarked c) c1)
    (hfin : arrive.Conn.crossing_syn_ack iR iM eR eM c1 sg = ok c') :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.state = c.state ∧ c'.now = c.now ∧
      c'.reports = c.reports ∧ c'.retrans = c.retrans ∧ c'.reopen = c.reopen ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧ c'.owes = c1.owes ∧ c'.ack_owed = c1.ack_owed := by
  have e := hrow.eq
  have arrived : c1.incarnation.send_cold.crossing = .Arrived :=
    (congrArg (·.incarnation.send_cold.crossing) e).trans rfl
  obtain ⟨g, en, st, nw, rp, rt, ow, ak, ro, df, snd, -⟩ :=
    crossing_syn_ack_arrived_frame iR iM eR eM c1 c' sg arrived hfin
  exact ⟨g.trans ((congrArg (·.generation) e).trans rfl), en.trans ((congrArg (·.ends) e).trans rfl),
    st.trans ((congrArg (·.state) e).trans rfl), nw.trans ((congrArg (·.now) e).trans rfl),
    rp.trans ((congrArg (·.reports) e).trans rfl), rt.trans ((congrArg (·.retrans) e).trans rfl),
    ro.trans ((congrArg (·.reopen) e).trans rfl), df.trans hrow.deferred, snd, ow, ak⟩

#print axioms crossing_final_frame

/-! ## The decision and what is left of the step -/

/-- The decision the record's log takes for the crossing SYN,ACK: answered with
an ACK, no CE mark honoured, no RTT sample, not throttled, with the TSval of
its first Timestamps option. The SYN,ACK is the peer's handshake SYN,ACK, so
its TSval is read whether or not Timestamps were on before it (RFC 7323
sections 3.2 and 4.3: TS.Recent is initialized from it). -/
def crossingDecision {B E : Type} (c : conn.Conn B E) (t : Nat) (bytes : Bytes) (arv : Arrival)
    (queued : List UInt32) : Rx :=
  let rx := openRx c t bytes arv .replyAck false queued none
  { rx with d.tsVal := (arv.segment.tsValues.map (·.1)).head? }

/-- The decision's TSval is the one the native run takes from the decoded
segment (`arrive.Seg.stamps`), which `crossing_syn_ack` adopts as TS.Recent. -/
theorem crossingDecision_tsVal {B E : Type} (c : conn.Conn B E) (t : Nat) (bytes : Bytes)
    (arv : Arrival) (queued : List UInt32) {sg : arrive.Seg} (hseg : SegRel sg arv.segment) :
    (crossingDecision c t bytes arv queued).d.tsVal = sg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
  show (arv.segment.tsValues.map (·.1)).head? = _
  rw [List.head?_map, ← hseg.stamps, Option.map_map]
  rfl

#print axioms crossingDecision_tsVal

variable {M Bf Rn Rw Ow : Type}

/-- The record's last log with the crossing decision appended, read under
`a'`: the host reads the new log, the SYN option agreement of the
non-crossing case (vacuous on a crossed log), and the record's ACK deadlines
after the event (the inputs `hR'`, `hsyns'` and `hack'` of
`arrive_process_step_rel`). -/
structure SynRecvCrossingLog (mem : memory.Memory M Bf Rn Rw Ow)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (l : List (CallsEv Msg)) (now : U64) (cs : Nat → List (Inc Msg)) (nm : Nat)
    (init : List (Inc Msg)) (inc : Inc Msg) (x : Rx) (m : RecvMore) (inc' : Inc Msg) : Prop where
  reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (l ++ [procEv nm inc.pair x m])) (Function.update cs nm (init ++ [inc']))
    (tcpCookieTags cookieKey)
  syns : TcpProtoSpec.crossingSyns inc'.proto = false →
    ∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty
  acks : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
    AckDeadlinesOkCalls (l ++ [procEv nm inc.pair x m]) nm inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow (l ++ [procEv nm inc.pair x m]) nm r

/-- Named: what is left of the crossing step past the host's own update. On
the marked run (the premises of `SynRecvCrossingArm`), some `Agreed` (the one
the crossing SYN,ACK's options complete, RFC 7323 sections 2.2 and 3.2) reads
the old log as before (`Same`) and
the record's last log with the decision appended (`SynRecvCrossingLog`), and
the row `crossing_syn_ack` leaves meets every per-slot clause at its slot
against that log (`ProcRowOk`) in the host state the take leaves. -/
def SynRecvCrossingStepOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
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
    SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l →
    DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    TcpLayerTopRowReads.RowReads deviceMtu row inc →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA) →
    network_of srcA dstA = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    syns_of dg = ok syns →
    TcpEffect.dgCe dg = ce →
    segIn.facts.ce = ce →
    ((match dg.delivery with | .Unicast => false | _ => true) ||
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
    SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    SegRel sg seg →
    TcpSegmentRfc.Rep decoded.options seg.options →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (reply, c') →
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1) →
    CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply →
    arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c' →
    (row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val) →
    ∃ a' : Agreed,
      TcpLayerTopAgreedSameBase.Same inc.agreed a' inc.proto ∧
      SynRecvCrossingLog mem config key cookieKey deviceMtu l now cs (slotRecordId at_ row) init inc
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a'
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip) ∧
      ProcRowOk mem laws config key cookieKey deviceMtu
        { ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed }
        (l ++ [procEv (slotRecordId at_ row) inc.pair
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip])
        at_ c'
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a'
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip)

/-! ## The arm -/

/-- The marked arm meets `ArriveObl` by its first disjunct: the host takes the
row `crossing_syn_ack` leaves, and the record's log takes the crossing
decision under the `Agreed` `SynRecvCrossingStepOk` names. -/
theorem synRecv_crossing_arm_taken (stepOk : (SynRecvCrossingStepOk cookieKey deviceMtu)) :
    (TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingTaken cookieKey deviceMtu) := by
  unfold TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingTaken
    TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArmWith
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn decoded
    seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c1 c' sack sack_len ce'
    F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hreads haddr hnet_of hbytes hsyns hce hce_eq hunicast
    hack_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hseg hrep hopen hce' hgen
    crossing hfin hchallenge
  obtain ⟨a', hsame, hlog, hok⟩ := stepOk F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hreads haddr hnet_of
    hbytes hsyns hce hce_eq hunicast hack_hdr hloc_eq hret hbelow_eq hnet_pair wr hrw
    hnot env hseg hrep hopen hce' hgen crossing hfin hchallenge
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hgen', hends', hst', hnow', hrep', hretr', -, hdef', -, -, -⟩ :=
    crossing_final_frame crossing.row hfin
  have hst'' : c'.state = .SynReceived := by rw [hst']; exact hsr
  have hreply := crossing.reply_none
  subst hreply
  -- The take writes the final row back.
  obtain ⟨sfT, htk, hobsT⟩ := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
  have harr := htake_arr _ _ htk
  -- The decision's host-side facts.
  obtain ⟨hxt, hb, -, -, -, -⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows
      hft hm hloc_eq hret hbelow_eq hnet_pair .replyAck false rs.queued none
  have hrepEq : c'.reports.pending = row.reports.pending := by rw [hrep']
  have timer : TcpEffect.TimerStep c' { row with now := eff } :=
    (TcpEffect.crossing_syn_ack_timer hfin).step (TcpEffect.arrive_open_general_with_timer hgen fun _ => env.una_iss)
  have timer := timer.at_now
  obtain ⟨hR1, hAt, hOT⟩ :=
    TcpLayerTopDataGeneralProcHost.arrive_process_step_rel (rest := []) (urg := none) (hs'_gen := F.generation) (hs'_ck := F.cookies2) (hs'_am := F.cookie_ack_mtu2) (hs'_dev := F.device_mtu2)
      (handoffIssued := fun _ => TcpLayerTopDataGeneralProcHost.iss_issued_of_sent hm hft (by
        obtain ⟨ack, -, past, within⟩ := crossing.covers
        have past' : row.send.iss.val < ack.val := past
        have within' : ack.val ≤ row.send.max.val := within
        omega))
      (pawsKept := hok.paws (by rw [hst'']; trivial) (by rw [hst'']; nofun))
      (agreedKept := fun _ => hsame)
      (takesFirst := fun none_ => by
        have seen := TcpLayerTopDataGeneralGo.peerSyn_of_row hft (by rw [hsr]; nofun) hm
        rw [none_] at seen; cases seen)
      (step := timer) (burst := ⟨[], TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries _ _ _ _, fun _ h0 => nomatch h0⟩)
      (closing := fun _ => TcpLayerTopInv.TwLive.of_ne (by rw [hst'']; intro h0; cases h0))
      (cs' := Function.update cs (slotRecordId at_ row)
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a'
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip]))
      (inc' := TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a'
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip)
      (x := crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued)
      (m := segIn.ip)
      (s' := { ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
        reports_owed := c'.reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft hcs_nm hm hxt hb
      (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0) (fun _ h0 => by cases h0)
      (by simp) (fun n hn => by simp [hn]) hlog.reads rfl hlog.syns hlog.acks
      (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn
      (by
        show (c'.reports.pending || s2.reports_owed) =
          (s.reports_owed || row.reports.pending || c'.reports.pending)
        rw [F.reports_owed, hrepEq]
        cases row.reports.pending <;> cases s.reports_owed <;> rfl)
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
      hgen' hends' (by rw [hst'']; intro h0; cases h0) (by rw [hst'']; intro h0; cases h0)
      (by
        show c'.now.val = s2.clock.val
        rw [hnow', F.clock2])
      hdef'
      (fun _ => ⟨hrepEq, by unfold rowPendingReports; rw [hrep']⟩)
      (fun _ h0 => by cases h0)
      (by rw [hretr'])
      hok
  exact ⟨_, _, harr, (TcpLayerFlow.tcpTopRel_of_flowsObs hobsT (hR1)), hAt, hOT⟩

theorem synRecv_crossing_arm (stepOk : (SynRecvCrossingStepOk cookieKey deviceMtu)) :
    (TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArm cookieKey deviceMtu) := by
  unfold TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArm
    TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArmWith
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn decoded
    seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c1 c' sack sack_len ce'
    F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hreads haddr hnet_of hbytes hsyns hce hce_eq hunicast
    hack_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hseg hrep hopen hce' hgen
    crossing hfin hchallenge
  exact (synRecv_crossing_arm_taken stepOk F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hreads
    haddr hnet_of hbytes hsyns hce hce_eq hunicast hack_hdr hloc_eq hret hbelow_eq hnet_pair
    htake_arr wr hrw hnot env hseg hrep hopen hce' hgen crossing hfin hchallenge).toArriveObl

#print axioms synRecv_crossing_arm

end TcpLayerTopHandshakeSynRecvCrossingArm
