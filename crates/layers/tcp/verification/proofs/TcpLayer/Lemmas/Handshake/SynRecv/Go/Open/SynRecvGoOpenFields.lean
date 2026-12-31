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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.Row.AdvNoNewOfRow
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Open.SynRecvGoEcnSync
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Rtt
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Frame.ButKarn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)
open TcpLayerTopHandshakeSynRecvGoMatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoOpen

open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut tailEcnCe tailEcnCe_cwr ece_bit)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataProcBurst (optCwnd optEntry)

section Owed

variable {M B E Rw Ow : Type}

/-! # The open fields and the receive's reactions of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoOpen`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The ACK that establishes the connection covers everything sent: SND.UNA =
ISS and SND.MAX <= ISS + 1 before it (`RowReads.synrecv_max`).

* `synRecv_go_owed_sync`: `RowMatchesInc.owed_sync` of the processed row. The
  arrival enters ESTABLISHED, so a <SYN,ACK> still owed is owed as the ACK of
  the peer's SYN at RCV.NXT (`settleOwed`, `Reply.settled`); the old row owes
  that ACK (`RowReads.synack_ack`: our SYN,ACK has gone, SND.MAX = ISS + 1),
  and the run keeps an owed ACK (`synRecv_go_ack_armed`).
* `synRecv_go_ecn_native` and `synRecv_go_ecn_sync`: the ECN state of the ACK
  stage (`accept_ack` on `synAckedRow`, `accept_ack_ecn_walk`: RFC 3168
  section 6.1.2, at most one reduction per window) and the receive tail
  (`tailEcnCe`, RFC 3168 section 6.1.3), and `RowMatchesInc.ecn_sync` of the
  processed row by `adv_ecn_sync_row`, the old log having no congestion
  record.
* `synRecv_go_ecn_hold_clock`: `EcnHoldClock` of the processed row (a held
  deadline at `seq.FAR` was held so on the old row or allocated saturated).
* `synRecv_go_open_fields`: the fields `SynRecvGoOpenFields` names, against
  the log with `cwndReduced` exactly on a `handle_ece` cut.
-/

/-! ## `owed_sync` -/

/-- A SYN-RECEIVED row whose <SYN,ACK> has gone, read as `RowReads` says,
owes an ACK while the log owes a <SYN,ACK> none of which was sent. -/
theorem synAckOwed_of_reads {c : conn.Conn B E} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads deviceMtu c inc) (hst : c.state = .SynReceived)
    (hui : c.send.una = c.send.iss) (sentLt : c.send.iss.val < c.send.max.val) :
    Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      (ourSyns inc.proto).any (·.isSynAck) = false → c.ack_owed = true := by
  intro hr0 unsent
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hmaxne : c.send.max ≠ c.send.iss := by
    intro h
    have := congrArg UScalar.val h
    omega
  have first : c.send_cold.first_syn_ack = .Owed := by
    simp [(reads.first_syn_ack hft).1 (Or.inl hst) hui sentLt, unsent]
  rcases (reads.synack_ack (Or.inl hst) hui).1 hr0 first with h | h
  · exact absurd h hmaxne
  · exact h

/-- **`owed_sync` of the processed SYN-RECEIVED row.** The arrival
enters ESTABLISHED (`synRecv_go_established`), so the replies owed after it are
the old ones settled, and for a segment outside the window the ACK it demands,
which the run owes (`synRecv_go_send`) (`settleOwed`, RFC 9293 section 3.10.7.3: a <SYN,ACK>
still owed becomes the ACK of the peer's SYN at RCV.NXT), and the reaction
entries owe nothing (`owedReplies_cwnd`). An owed ACK stays owed through the
run (`hkeep`, `synRecv_go_ack_armed`) and RCV.NXT moves up to at most the
kept edge (`synRecv_go_tail_rows`). The old row owes the ACK an owed <SYN,ACK>
turns into (`synAckOwed`; from the row reads, `synAckOwed_of_reads`: our
SYN,ACK has gone, SND.MAX = ISS + 1 > SND.UNA = ISS, so `RowReads.synack_ack`
gives `ack_owed`). The old row's match is read only away from `karn_sync`. -/
theorem synRecv_go_owed_sync
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws (config.places nm) matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (synAckOwed : Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      (ourSyns inc.proto).any (·.isSynAck) = false → c.ack_owed = true)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the record's new last log
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hkeep : c.ack_owed = true → c'.ack_owed = true)
    (hxp : x.d.throttled = rxReplyPaced c seg .process := by rfl) :
    Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmono, hcap, hedge', -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0) hverd hrfin
      hnoKept hbytes hgo hrun
  have hcap' : c'.recv.next.val ≤ c.recv.edge.val := by rw [← hedge']; exact hcap
  have hsnd' := synRecv_go_snd_sync (l' := l') (nm' := nm') (m := m) (es := es) state wf hm hui
    hshift hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun
    hxseg hact hes
  have hest := synRecv_go_established k hph hui hes hsnd'
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  -- the arrival settles what is owed
  -- A segment outside the window (the zero-window allowance) also demands an ACK at RCV.NXT
  -- (RFC 9293 section 3.8.6.1), which the run owes (`synRecv_go_send`).
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, outsideOwes, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  have hz := fun hout unpaced => (outsideOwes hout unpaced).1
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
        settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ∨
      (owedReplies inc.agreed (inc.proto ++ [.received x]) =
        settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ++
          [Reply.ack x.d.rcvNxt] ∧ c'.ack_owed = true) := by
    have e : owedReplies inc.agreed (inc.proto ++ [.received x]) =
        TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
          (inc.proto, .received x) := by
      unfold owedReplies
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e]
    unfold TcpProtoSpec.owedStep demandedReply
    rcases id hverd with h0 | ⟨h0, -, -⟩
    · left; simp [hact, hph, hacc, h0]
    · cases withheld : x.replyWithheld
      case true => left; simp [hact, hph, hacc, h0, withheld]
      right
      have hrej : rxPawsRej c seg = false := by
        cases h1 : rxPawsRej c seg
        · rfl
        · simp [rxVerd, h1] at h0
      have hout : rxInWin c seg = false := by
        cases h1 : rxInWin c seg
        · rfl
        · simp [rxVerd, hrej, h1] at h0
      exact ⟨by simp [hact, hph, hacc, h0, withheld, queueDemand,
        show (RxAction.process == RxAction.replyAck) = false from rfl], hz hout
          ((TcpLayerTopHandshakeSynRecvGoTail.withheld_eq hxseg hact hacc hxp hverd).symm.trans withheld)⟩
  -- A reply left by the settlement was owed before. An owed <SYN,ACK> survives, as the ACK of
  -- the peer's SYN, only while no <SYN,ACK> has gone; after one has gone it is a
  -- retransmission the acknowledgment of our SYN ends.
  have hset : ∀ q, q ∈ settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) →
      ∃ r0, r0 ∈ owedReplies inc.agreed inc.proto ∧ q = Reply.settled x.d.rcvNxt r0 ∧
        (r0 = .synAck → (ourSyns inc.proto).any (·.isSynAck) = false) := by
    intro q member
    cases sent : (ourSyns inc.proto).any (·.isSynAck) with
    | true =>
      have filtered : settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) =
          (owedReplies inc.agreed inc.proto).filter (· != .synAck) := by
        simp [settleOwed, entersEstablished, hph, hest, sent]
      rw [filtered] at member
      obtain ⟨old, other⟩ := List.mem_filter.mp member
      have notSyn : q ≠ .synAck := by simpa using other
      exact ⟨q, old, by cases q <;> first | rfl | exact absurd rfl notSyn,
        fun same => absurd same notSyn⟩
    | false =>
      have mapped : settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) =
          (owedReplies inc.agreed inc.proto).map (Reply.settled x.d.rcvNxt) := by
        simp [settleOwed, entersEstablished, hph, hest, sent]
      rw [mapped] at member
      obtain ⟨r0, old, same⟩ := List.mem_map.mp member
      exact ⟨r0, old, same.symm, fun _ => rfl⟩
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hagrI, TcpLayerTopDataGeneralGoAckObs.proto_procInc,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws] at hr
  have hr' : (∃ r0, r0 ∈ owedReplies inc.agreed inc.proto ∧ r = Reply.settled x.d.rcvNxt r0 ∧
        (r0 = .synAck → (ourSyns inc.proto).any (·.isSynAck) = false)) ∨
      (r = Reply.ack x.d.rcvNxt ∧ c'.ack_owed = true) := by
    rcases howed1 with e | ⟨e, hz'⟩
    · rw [e] at hr; exact Or.inl (hset r hr)
    · rw [e] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl (hset r hr)
      · exact Or.inr ⟨List.mem_singleton.mp hr, hz'⟩
  rcases hr' with ⟨r0, hr0, rfl, unsent⟩ | ⟨rfl, hz'⟩
  swap
  · -- the ACK a segment outside the window demands: owed, at RCV.NXT within the window
    have hw0 := TcpLayerTopInv.owedWindow_self c.recv.next.val c.recv.edge.val hwnd
    obtain ⟨h1, h2⟩ :=
      TcpLayerTopInv.owedWindow_after_receive (UInt32.ofNat c.recv.next.val) hw0 hmono hcap'
    refine Or.inl ⟨x.d.rcvNxt, rfl, hz', ?_, ?_⟩
    · rw [hnxt]; exact h1
    · rw [hnxt, hedge']; exact h2
  rcases hm.owed_sync hft r0 hr0 with ⟨n, rfl, ha, -, hw⟩ | ⟨rfl, ha, hsendA⟩ | ⟨rfl, -⟩
  · obtain ⟨h1, h2⟩ := TcpLayerTopInv.owedWindow_after_receive n hw hmono hcap'
    exact Or.inl ⟨n, rfl, hkeep ha, h1, by rw [hedge']; exact h2⟩
  · -- `.ackData` is owed only with our SYN acknowledged (ISS < SND.UNA); SYN-RECEIVED has
    -- SND.UNA = ISS
    have hiss := hsendA.2.2.2
    rw [hui] at hiss
    exact absurd hiss (Nat.lt_irrefl _)
  · have hown : c.ack_owed = true := synAckOwed hr0 (unsent rfl)
    have hw0 := TcpLayerTopInv.owedWindow_self c.recv.next.val c.recv.edge.val hwnd
    obtain ⟨h1, h2⟩ :=
      TcpLayerTopInv.owedWindow_after_receive (UInt32.ofNat c.recv.next.val) hw0 hmono hcap'
    refine Or.inl ⟨x.d.rcvNxt, rfl, hkeep hown, ?_, ?_⟩
    · rw [hnxt]; exact h1
    · rw [hnxt, hedge']; exact h2

#print axioms synRecv_go_owed_sync

end Owed

section Fields

variable {M B E Rw Ow : Type}

open TcpLayerTopDataGeneralGoAdvEcnRow (headEs_advQuiet) in
/-- **The named fields of the processed SYN-RECEIVED row** (`SynRecvGoOpenFields`)
against the record's new log with the receive, its RTT sample, urgent report,
first congestion record `cv` (the processed row's congestion state) and
`cwndReduced` exactly on a `handle_ece` cut (RFC 3168 section 6.1.2):
`owed_sync` (`synRecv_go_owed_sync`),
`rto_sync` (`TcpLayerTopHandshakeSynRecvGoRtt.synRecv_go_rto_sync`),
`cong_sync` (`TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync`, with the
old log's no-loss fact `noLoss_before_establishment` and the ACK stage's
`SynRecvGoCongNative`) and `ecn_sync` (`synRecv_go_ecn_sync`, its RTO bound the
new `rto_sync`; a cut answers an ECN-Echo on a connection that may mark,
`RowReads.ecn_may_mark`, our SYN,ACK having gone). -/
theorem synRecv_go_open_fields
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {net : Network}
    {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed cookie)
    (clock : c.now.val < seq.FAR.val)
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws (config.places nm) matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (synrecvMax : TcpLayerTopRowReads.SynRecvMaxLe c) (fresh0 : TcpLayerTopRowReads.SynRecvFresh c)
    (mayMark : HasFourTuple c.state → c.state ≠ .SynSent → TcpLayerTopRowReads.EcnMayMarkReady c →
      c.agreed.ecn = conn.Ecn.On → TcpProtoSpec.ecnMayMark inc.proto = true)
    (synAckOwed : Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      (ourSyns inc.proto).any (·.isSynAck) = false → c.ack_owed = true)
    (rtoRec : HasFourTuple c.state → c.send.iss.val < c.send.max.val →
      ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
        rp = UInt32.ofNat (c.congestion.recover.val + 1) ∧
        c.send.una.val ≤ c.congestion.recover.val ∧
        c.congestion.recover.val + 1 ≤ c.send.max.val)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hxt : x.t = c.now.val)
    (hcex : x.d.ceHonored = (rxInWin c seg && ce && ecnOn c))
    (hnew : acksNew inc.agreed inc.proto x = true)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32,
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps
          c.incarnation.send.una ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (rttConfig : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hkeep : c.ack_owed = true → c'.ack_owed = true)
    (noEct : ectEver inc.proto = false)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hxp : x.d.throttled = rxReplyPaced c seg .process := by rfl) :
    let cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
      c'.congestion.mss.val⟩
    SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++
        optCwnd (decide (eceCut c sg)) x.t))) := by
  intro cv
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hui := env.una_iss
  have hph := env.phase
  have hmax1 := synrecvMax hst
  have fresh := fresh0 hst
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => env.fin) hverd hrfin
    hnoKept hbytes hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> trivial
  set ws : List (Entry Msg) := optCwnd (decide (eceCut c sg)) x.t with hws
  have hwsR : ∀ e ∈ ws, ReactEntry e := by
    intro e he
    by_cases hc : eceCut c sg
    · rw [hws, decide_eq_true hc, TcpLayerTopDataProcBurst.optCwnd_true,
        List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x.t, he⟩)))
    · rw [hws, decide_eq_false hc, TcpLayerTopDataProcBurst.optCwnd_false] at he
      cases he
  have hwsT : ∀ e ∈ ws, e.isRtt = false := by
    intro e he
    by_cases hc : eceCut c sg
    · rw [hws, decide_eq_true hc, TcpLayerTopDataProcBurst.optCwnd_true,
        List.mem_singleton] at he
      rw [he]; rfl
    · rw [hws, decide_eq_false hc, TcpLayerTopDataProcBurst.optCwnd_false] at he
      cases he
  have hes : ∀ e ∈ (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++ ws : List (Entry Msg)),
      ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_advQuiet x.t optRtt optUrg cv e he).react
    · exact hwsR e he
  -- `rto_sync`: the log is the RTT sample, then the rest
  have hsplit : (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++ ws : List (Entry Msg)) =
      optEntry optRtt (Entry.rtt x.t) ++
        (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ [Entry.congestion x.t cv] ++
          ws) := by
    simp [headEs, List.append_assoc]
  have hes2 : ∀ e ∈ (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
      [Entry.congestion x.t cv] ++ ws : List (Entry Msg)), ReactEntry e := by
    intro e he
    exact hes e (by rw [hsplit]; exact List.mem_append_right _ he)
  have hes2_rtt : ∀ e ∈ (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
      [Entry.congestion x.t cv] ++ ws : List (Entry Msg)), e.isRtt = false := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · cases optUrg with
        | none => simp [optEntry] at he
        | some n => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl
      · rw [List.mem_singleton] at he; rw [he]; rfl
    · exact hwsT e he
  have hsnd' := synRecv_go_snd_sync (l' := l') (nm' := nm') (m := m)
    (es := optEntry optRtt (Entry.rtt x.t) ++
      (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ [Entry.congestion x.t cv] ++ ws))
    state wf hm hui hshift hlo hwnd hruns hroom hnot hseg hrst past hack hverd hrfin hnoKept
    hbytes hgo hrun hxseg hact (by rw [← hsplit]; exact hes)
  obtain ⟨hrto, hrtoEst⟩ := TcpLayerTopHandshakeSynRecvGoRtt.synRecv_go_rto_sync (l' := l') (nm' := nm')
    (m := m) (t := x.t) (optRtt := optRtt) state clock wf env.fin hm hph hui hlo hwnd hruns hroom hnot hseg hrst
    past hack hverd hrfin hnoKept hbytes hgo hrun hes2 hes2_rtt w_rtt_native rttConfig
    contained hsnd'
  rw [← hsplit] at hrto hrtoEst
  -- `cong_sync`
  have nat := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native state wf hlo hwnd hruns
    hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun fresh.not_fast
    fresh.prev_loss_zero hui hmax1
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := k.una_gt; have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment
    htr.congestion_records hnest hm.no_pending_obl
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hxwin : x.seg.header.window.toNat = sg.window.val := by
    rw [hxseg, hseg.window]
    simp only [UInt16.toNat_ofNat']
    have h2 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [h2]
    exact Nat.mod_eq_of_lt hw_lt
  have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
    TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr.congestion_records hnest
  -- the ACK covers everything sent (SND.MAX <= ISS + 1)
  have hum' : c'.send.una.val = c'.send.max.val := by
    have := k.una_gt; have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  have hcong := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync (l' := l') (nm' := nm')
    (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (b := decide (eceCut c sg)) hm rtoRec
    hft (by rw [hst]; intro h; cases h) fresh.mss_eq fresh.prev_loss_zero noLoss noCong hui
    (by have := congrArg UScalar.val hui; omega)
    hact (by rw [hxseg]; exact hack) hnew huna' k.una_gt k.una_le k.max
    (by rw [k.agreed]) (by rw [k.agreed]) k.ends
    nat.mss nat.dup_zero nat.not_fast nat.prev_loss (fun h => absurd hum' (Nat.ne_of_lt h))
    k.has_rx_ack_window (by rw [k.last_rx_ack_window, hxwin])
  -- `ecn_sync`: a cut answers an ECN-Echo on a connection that may mark (our SYN,ACK has gone)
  have hmay : eceCut c sg → ecnMayMark inc.proto = true := by
    intro hc
    have hon : c.agreed.ecn = .On := by
      have hb := hc.1
      unfold eceBlock at hb
      cases he : c.agreed.ecn with
      | On => rfl
      | Off => simp [ecnOn, he] at hb
    exact mayMark hft (by rw [hst]; intro h; cases h) (fun _ => hiss_max) hon
  have hecn := synRecv_go_ecn_sync (l' := l') (nm' := nm') (m := m) (t := x.t)
    (optRtt := optRtt) (optUrg := optUrg) (cv := cv) htr state wf hm env hmax1 hlo hwnd hruns
    hroom hnot hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact hxt hcex
    huna' noEct hoff hmay
    (by
      have h0 := hrto
      dsimp only [Fld.holds] at h0
      have h := (h0 hft').1
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at h
      exact h)
  exact
    { owed_sync := synRecv_go_owed_sync state wf hm synAckOwed hph hui hshift env.fin hlo hwnd hruns hroom hnot
        hseg hrst past hack hverd hrfin hnoKept hbytes hgo hrun hxseg hact hacc hnxt hes hkeep hxp
      rto_sync := hrto
      cong_sync := hcong
      cubic_sync := by
        intro _ _ active
        have opened := (hm.cubic_sync hft (by rw [hst]; exact nofun) (nat.epoch active)).1
        rw [hnest] at opened
        cases opened
      ecn_sync := hecn
      rto_est := fun _ => hrtoEst }

#print axioms synRecv_go_open_fields

end Fields
end TcpLayerTopHandshakeSynRecvGoOpen
