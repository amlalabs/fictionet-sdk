import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.CrossingStepLog
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.RecvOkCrossing
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Arm.SynRecvCrossingProcRowOkOfArm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The SYN-RECEIVED crossing SYN,ACK step (`SynRecvCrossingStepOk`)

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: the step of the
SYN-RECEIVED row that takes the first SYN,ACK crossing its SYN. Its two halves
are the record's log under the `Agreed` the crossing completes
(`TcpLayerTopHandshakeSynRecvCrossingAgreed.crossing_step_log`) and the
per-slot clauses of the row `crossing_syn_ack` leaves
(`TcpLayerTopHandshakeSynRecvCrossingRowArm.synRecvCrossing_procRowOk_of_arm`),
both read under `a' := crossingAgreed inc.agreed c'`. Every input the two
halves take is read from the row's reads against its last log (`RowReads`).

* `awaitedLog_of_reads`: the log facts of the row awaiting the crossing
  SYN,ACK (`AwaitedLog`) and no send shift without window scaling, from
  `RowReads.awaited_open` (an active open's crossing log, the shift),
  `crossing_awaited` (no SYN,ACK of the peer), `awaited_syns` (the two initial
  SYNs) with `synrecv_max` (our SYN's span is SND.MAX - ISS),
  `RowMatchesInc.syn_recv_crossing_offer` (our SYNs' TSopt) and the log's
  SYN-RECEIVED phase (the peer's SYN processed).
* `synRecvCrossing_step`: the conclusion of `SynRecvCrossingStepOk` on one arm
  run.
* `synRecvCrossingStepOk`, `synRecvCrossingArm`: the same over every arm run,
  and the dispatch's `SynRecvCrossingArm`.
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
open TcpLayerTopRowReads (RowReads)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvCrossingStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The awaited row's log -/

private theorem foldl_segLen_init : ∀ (l : List Tx) (n : Nat),
    n ≤ l.foldl (fun n t => max n t.seg.segLen) n
  | [], _ => Nat.le_refl _
  | a :: l, n => by
    rw [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left n a.seg.segLen) (foldl_segLen_init l _)

private theorem foldl_segLen_ge : ∀ (l : List Tx) (n : Nat) {x : Tx}, x ∈ l →
    x.seg.segLen ≤ l.foldl (fun n t => max n t.seg.segLen) n
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, n, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right n x.seg.segLen) (foldl_segLen_init l _)
    · exact foldl_segLen_ge l _ h

/-- A SYN-RECEIVED log has processed a SYN of the peer. -/
private theorem peerSyn_isSome_of_phase {a : Agreed} {p : List Event}
    (h : phase a p = .synReceived) : (peerSyn p).isSome = true := by
  cases hps : peerSyn p with
  | some _ => rfl
  | none =>
    exfalso
    cases hE : established a p <;> cases hO : (ourSyns p).isEmpty <;>
      simp [phase, hps, hE, hO] at h

/-- **The awaited row's log facts, read from its reads.** An actively opened
SYN-RECEIVED row awaiting the crossing SYN,ACK (RFC 9293 section 3.10.7.3,
fourth check; RFC 7323 section 3.2): its log crossed the two initial SYNs, has
processed only the peer's initial SYN, sent our initial SYN first, counted no
SYN,ACK of the peer, carries the row's IRS and ISS with our SYN spanning
SND.MAX - ISS, and our SYNs offered Timestamps exactly as the row does; and
the row has no send shift without window scaling. -/
theorem awaitedLog_of_reads {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (reads : RowReads deviceMtu row inc)
    (hsr : row.state = .SynReceived) (haw : row.incarnation.send_cold.crossing = .Awaited)
    (hphase : phase inc.agreed inc.proto = .synReceived) :
    AwaitedLog row inc.proto ∧ (row.agreed.scaling = .Off → row.agreed.send_shift.val = 0) := by
  obtain ⟨⟨hpass, hproc, hfirst, hsent⟩, hshift⟩ := reads.awaited_open hsr haw
  obtain ⟨hnosa, -⟩ := reads.crossing_awaited hsr hpass haw
  obtain ⟨hpeer, hours⟩ := reads.awaited_syns hsr hpass haw
  have hmax := reads.synrecv_max hsr
  refine ⟨⟨?_, hpass, hproc, hfirst, hnosa, hpeer, ?_, ?_⟩, hshift⟩
  · unfold crossingSyns
    rw [Bool.and_eq_true]
    refine ⟨hsent, ?_⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (peerSyn_isSome_of_phase hphase)
    unfold peerSyn at hr
    have hmem := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact List.any_eq_true.mpr ⟨r, hmem, by simp [hproc r hmem hp.2, hp.2]⟩
  · intro o ho
    obtain ⟨hseq, hle⟩ := hours o ho
    refine ⟨hseq, Nat.le_antisymm hle ?_⟩
    have hi := List.find?_some ho
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hi
    have hoin : o ∈ (txs inc.proto).filter
        (fun t => t.seg.isSyn && t.seg.header.seq == o.seg.header.seq) := by
      rw [List.mem_filter]
      refine ⟨List.mem_of_find?_eq_some ho, ?_⟩
      simp [Segment.isSyn, hi.1]
    have hlen : 1 ≤ o.seg.segLen := by
      unfold Segment.segLen
      have hsyn : (if o.seg.header.flags.syn = true then 1 else 0) = 1 := by simp [hi.1]
      omega
    have hge := foldl_segLen_ge _ 0 hoin
    omega
  · exact hm.syn_recv_crossing_offer hsr
      (fun h => conn.Crossing.noConfusion (haw.symm.trans h)) hsent

#print axioms awaitedLog_of_reads

/-! ## The step -/

variable {M Bf Rn Rw Ow : Type}

/-- The conclusion of `SynRecvCrossingStepOk` on one arm run: with
`a' := crossingAgreed inc.agreed c'`, the log half from `crossing_step_log`
and the row half from `synRecvCrossing_procRowOk_of_arm`, the latter reading
`Same` and the crossing test from the former, both taking the awaited row's
facts from its reads. -/
theorem synRecvCrossing_step {mem : memory.Memory M Bf Rn Rw Ow}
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
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1))
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c')
    (reads : RowReads deviceMtu row inc) :
    ∃ a' : Agreed,
      TcpLayerTopAgreedSameBase.Same inc.agreed a' inc.proto ∧
      SynRecvCrossingLog mem config key cookieKey deviceMtu l now cs (slotRecordId at_ row) init inc
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip
        (crossingInc inc a'
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip) ∧
      ProcRowOk mem laws config key cookieKey deviceMtu
        { ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed }
        (l ++ [procEv (slotRecordId at_ row) inc.pair
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip])
        at_ c'
        (crossingInc inc a'
          (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            rs.queued) segIn.ip) := by
  obtain ⟨aw, hshift⟩ := awaitedLog_of_reads hm reads hsr crossing.awaited env.phase
  obtain ⟨hcross, hsame, hlog⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingAgreed.crossing_step_log F hRel hR hRows hslot hsr hcs_nm hm
      hunicast hloc_eq hret hbelow_eq hnet_pair env hseg crossing hfin aw hshift
  have hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none := by
    obtain ⟨_, _, _, traceOld⟩ := (hR.1 _ hm.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
    exact TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      traceOld.congestion_records
      (TcpLayerTopHandshakeSynRecvCrossingRowStep.established_false_of_sr env.phase)
  exact ⟨crossingAgreed inc.agreed c', hsame, hlog,
    TcpLayerTopHandshakeSynRecvCrossingRowArm.synRecvCrossing_procRowOk_of_arm (hnoCong := hnoCong) F hRel hRows hNB hDue hslot
      hsr hcs_nm hm env hseg hgen crossing hfin rfl rfl rfl rfl env.paws hsame hcross aw.active
      reads.awaited_quiet⟩

#print axioms synRecvCrossing_step

/-- `SynRecvCrossingStepOk`: every run of the marked arm, with the row's reads
against its last log. -/
theorem synRecvCrossingStepOk : (SynRecvCrossingStepOk cookieKey deviceMtu) := by
  unfold SynRecvCrossingStepOk
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn decoded
    seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c1 c' sack sack_len ce'
    F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hreads _ _ _ _ _ _ hunicast
    _ hloc_eq hret hbelow_eq hnet_pair _ _ _ env hseg _ _ _ hgen crossing hfin _
  exact synRecvCrossing_step F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hunicast hloc_eq hret hbelow_eq
    hnet_pair env hseg hgen crossing hfin hreads

#print axioms synRecvCrossingStepOk

/-- The dispatch's `SynRecvCrossingArm`. -/
theorem synRecvCrossingArm :
    TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArm cookieKey deviceMtu :=
  TcpLayerTopHandshakeSynRecvCrossingArm.synRecv_crossing_arm synRecvCrossingStepOk

theorem synRecvCrossingTaken :
    TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingTaken cookieKey deviceMtu :=
  TcpLayerTopHandshakeSynRecvCrossingArm.synRecv_crossing_arm_taken synRecvCrossingStepOk

#print axioms synRecvCrossingArm

end TcpLayerTopHandshakeSynRecvCrossingStep
