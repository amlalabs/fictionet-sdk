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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvEceNoEceCutCongestion
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.OpenGo.RowRecords.AckSack

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowRecoveryAck TcpLayerTopOpenGoFacts
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
  (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
  (hDue : DueInv deviceMtu mem laws s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
  (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
  (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- Vacuous (`TcpLayerTopOpenGoFacts.ack_synResent`). -/
theorem ack_synResent : c2.state = .SynSent →
    1 < ((ourSyns inc'.proto).filter (·.isInitialSyn)).length →
    c2.congestion.recovery = .Timeout :=
  TcpLayerTopOpenGoFacts.ack_synResent henv hack

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout hx in
/-- `TcpLayerTopOpenGoFacts.ack_lastSend`. -/
theorem ack_lastSend : LastSendLe c2 inc' :=
  TcpLayerTopOpenGoFacts.ack_lastSend hst hrec henv hack hlog hes

omit hrel hNB hDue hrun hes in
/-- The flight coverage after the ACK stage (`flightCover_of`): SND.UNA moves up
(`ack_karn`), ISS and SND.MAX are kept (`ack_go_facts`), and so are our FIN and, below
SND.MAX, the largest flight segment (`arrive_ack_with_go_sender_kept`); an ACK of
everything sent leaves nothing to cover (`flightCover_of_idle`). -/
theorem ack_flightCover
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true) :
    FlightCover c2 inc' := by
  obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  obtain ⟨-, mono⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, -, -, agreed, -, -, iss, smax, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨-, -, fin, -, largest⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  by_cases idle : c2.send.max.val ≤ c2.send.una.val
  · exact flightCover_of_idle idle
  · have below : ack.val < c.send.max.val := by
      rw [una, smax] at idle
      split at idle <;> omega
    exact flightCover_of hrec.1.flight_cover (fun _ => hst.four) iss mono
      (Nat.le_of_eq (by rw [smax])) (fun p hp => by rw [fin]; exact hp)
      (Nat.le_of_eq (by rw [largest ack lifted below])) (go_agreed henv hout) ⟨_, hlog⟩

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- SND.UNA at ISS after the step was at ISS before it: the ACK stage moves SND.UNA up only
(`ack_keeps`) and keeps ISS (`ack_go_facts`), and the tail keeps the send sequence. -/
theorem go_unaIss (k : TailKeep c2 c') : c'.send.una = c'.send.iss → c.send.una = c.send.iss := by
  obtain ⟨-, -, -, -, -, -, hiss2, -, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨-, -, -, -, -, -, hune, -⟩ :=
    TcpLayerTopOpenGoReads.ack_keeps (bufLaw laws) (runsLaw laws) henv hack
  intro hu
  rw [k.send, hiss2] at hu
  have h1 := henv.iss_le_una
  have h2 : c2.send.una.val = c.send.iss.val := congrArg UScalar.val hu
  apply UScalar.eq_of_val_eq
  omega

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout in
/-- `ecn_may_mark`: the old row's (the agreement kept), and the log grows by the
arrival, which is no SYN, and `cwndReduced` reactions only (`cwndOnly_proj`),
which leave the sent segments and the peer's SYNs as they were. -/
theorem go_ecnMayMark (k : TailKeep c2 c') (hsyn : arv.segment.header.flags.syn = false) :
    HasFourTuple c'.state → c'.state ≠ .SynSent → EcnMayMarkReady c' →
    c'.agreed.ecn = conn.Ecn.On → TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro _ _ _ on
  obtain ⟨-, -, -, hag, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have hns : c.state ≠ .SynSent := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h
  have hnr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h
  have old : TcpProtoSpec.ecnMayMark inc.proto = true :=
    hrec.2.1.ecn_may_mark hst.four hns (ecnMayMarkReady_of_not_synRecv hnr)
      (by rw [← hag, ← k.agreed]; exact on)
  have hp := go_proto x es hlog
  have hxs : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  rw [hp]
  unfold TcpProtoSpec.ecnMayMark
  rw [TcpLayerTopDataGeneralGoAckObs.txs_cwnd _ _ hcw,
    TcpLayerTopCloseArriveClosingGoRest.peerSyns_cwnd _ _ hcw,
    TcpLayerTopDataGeneralGoSameAckFields.txs_snoc_rx,
    TcpLayerTopDataGeneralGoSameAckFields.peerSyns_snoc_nonsyn _ _ hxs]
  unfold TcpProtoSpec.ecnMayMark at old
  exact old

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout x hx es hlog hes in
/-- `shift_off`: the agreement is the old row's (`ack_go_facts`, `TailKeep`),
and the old row is past SYN-SENT. -/
theorem go_shiftOff (k : TailKeep c2 c') : ShiftOff c' := by
  obtain ⟨-, -, -, hag, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have hns : c.state ≠ .SynSent := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h
  intro _ _ off
  have ha : c'.agreed = c.agreed := k.agreed.trans hag
  rw [ha] at off ⊢
  exact hrec.2.1.shift_off hst.four hns off

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `fast_recover_lt_ru` of the final row: the tail keeps the agreement, the congestion
state and `reduced_until`. -/
theorem go_fastRecoverLtRu (k : TailKeep c2 c')
    (kru : c'.ecn.reduced_until = c2.ecn.reduced_until) : FastRecoverLtRu c' := by
  intro _ on fast
  obtain ⟨-, -, -, hag, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have on0 : c.agreed.ecn = .On := by rw [← hag, ← k.agreed]; exact on
  have f2 : c2.congestion.recovery = .Fast := by rw [← k.cong]; exact fast
  rw [k.cong, kru]
  exact ack_fastRecoverLtRu hR hRows hslot hst hcs hm hrec henv hack on0 f2

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- SND.NXT across the ACK stage (`arrive_ack_with_sync_total_spec`): it never goes down, and it
goes up only to an advancing ACK, which moves SND.UNA with it. -/
theorem ack_next :
    c.send.next.val ≤ c2.send.next.val ∧
      (c2.send.next.val ≤ c.send.next.val ∨ c2.send.next.val ≤ c2.send.una.val) := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨ack, lifted, -, -, -, -, -, una, -, -⟩ := ack_stage henv hack
  obtain ⟨ack', step', c2', hstep', lifted', -, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf henv.flight.planning
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  have e1 : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)
  subst e1
  rw [hack] at hstep'
  obtain ⟨-, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst e2
  have hnext := (hin (TcpEffect.inside_of_go _ _ _ _ hack lifted)).next_after
  rw [hnext, una]
  split_ifs with h1 h2 <;> simp only [UScalar.lt_equiv] at * <;> omega

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- **Timeout recovery after the ACK stage** (`ack_adv_recovery`,
`arrive_ack_with_nonadvancing_resend_spec`): an ACK of new data ends it, so the ACK did not
advance; then SND.UNA, SND.NXT, SND.MAX, the resend owed and `timer_resent_end` are kept and the
row was in timeout recovery before (`duplicate` and the SACK entry move them only into or in
fast recovery). -/
theorem ack_timeout_cursor (hto : c2.congestion.recovery = .Timeout) :
    c.congestion.recovery = .Timeout ∧ c2.incarnation.resend = c.incarnation.resend ∧
      c2.send.una = c.send.una ∧ c2.send.next = c.send.next ∧ c2.send.max = c.send.max ∧
      c2.send_cold.timer_resent_end = c.send_cold.timer_resent_end := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  have notAdv2 : ¬ c.send.una.val < c2.send.una.val := fun adv =>
    (ack_adv_recovery (hR := hR) (hRows := hRows) (hslot := hslot) (hst := hst) (hcs := hcs)
      (hm := hm) (hrec := hrec) (henv := henv) (hack := hack) adv).1 hto
  obtain ⟨ack, lifted, -, -, -, -, -, una, smax, -⟩ := ack_stage henv hack
  have notAdv : ¬ c.send.una.val < ack.val := by
    intro a
    apply notAdv2
    rw [una, ite_eq_left a]
    exact a
  have una2 : c2.send.una = c.send.una := by rw [una, ite_eq_right notAdv]
  obtain ⟨ack', step', c2', hstep', lifted', -, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf henv.flight.planning
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  have e1 : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)
  subst e1
  rw [hack] at hstep'
  obtain ⟨-, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst e2
  have inside := TcpEffect.inside_of_go _ _ _ _ hack lifted
  have hnext := (hin inside).next_after
  rw [ite_eq_right notAdv] at hnext
  obtain ⟨step, c3, run, frame⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_nonadvancing_resend_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack' lifted inside henv.state henv.cold
      henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width notAdv
  rw [hack] at run
  obtain ⟨-, e3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  subst e3
  obtain ⟨r1, r2, r3⟩ := frame (by rw [hto]; intro h; cases h)
  exact ⟨r3.symm.trans hto, r1, una2, hnext, smax, r2⟩

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- `RowReads.timer_resend_cursor` of the final row: timeout recovery after the tail is
timeout recovery after the ACK stage (`TailKeep`), which kept the old row's cursor fields
(`ack_timeout_cursor`), and the tail keeps them and the resend owed (`tail_resend`). -/
theorem go_resendCursor (k : TailKeep c2 c')
    (hres : c'.incarnation.resend = c2.incarnation.resend) : TcpLayerTopRowReads.TimeoutResendCursor c' := by
  intro _ t
  have t2 : c2.congestion.recovery = .Timeout := by rw [← k.cong]; exact t
  obtain ⟨tc, rs, una, nxt, smax, tre⟩ := ack_timeout_cursor hR hRows hslot hst hcs hm hrec
    henv hack t2
  obtain ⟨noRes, cur⟩ := hrec.2.1.timer_resend_cursor hst.four tc
  refine ⟨by rw [hres, rs]; exact noRes, fun lt => ?_⟩
  have s' : c'.send = c2.send := k.send
  have cold' : c'.send_cold = c2.send_cold := k.cold
  change c'.send.next.val < c'.send.max.val at lt
  change c'.send.next.val ≤ max c'.send.una.val c'.send_cold.timer_resent_end.val
  rw [s'] at lt
  rw [nxt, smax] at lt
  rw [s', cold', nxt, una, tre]
  exact cur lt

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The step keeps the learned path MSS, SMSS and the timestamp agreement: the
ACK stage (`ack_go_facts`, `ack_mss`), then the tail (`TailKeep`). -/
theorem go_path_keep (k : TailKeep c2 c') : c'.send_cold.path_mss = c.send_cold.path_mss ∧
    c'.congestion.mss = c.congestion.mss ∧ c'.agreed.stamps = c.agreed.stamps := by
  obtain ⟨-, -, -, hag, -, hpath, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  exact ⟨by rw [k.cold, hpath], by rw [k.cong, ack_mss henv hack  ],
    by rw [k.agreed, hag]⟩

omit hrel hNB hDue hrun in
/-- `RowRecovery.go_back` of `c2` against `inc'`: the arrival and its reactions add no timeout,
SND.UNA does not go down, and SND.NXT moves up only together with SND.UNA (`ack_next`). -/
theorem ack_goBack (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.GoBackCover c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨nextGe, nextCases⟩ := ack_next henv hack
  refine hrec.1.go_back.of_step_quiet (fun _ hlt hgt => ⟨hst.four, ?_, unaLe, ?_⟩) hagreed
    (.received x m :: es) hlog (fun e he t => ?_)
  · have hm2 : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
    omega
  · rcases nextCases with h | h
    · exact h
    · omega
  · rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · exact (react e he).not_timer t

omit hrel hNB hDue hrun in
/-- `RowRecovery.go_back_pending` of `c2` against `inc'`: no send is added, the range from
SND.NXT to SND.MAX does not grow and SND.UNA does not go down. -/
theorem ack_goBackPending (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.GoBackPending c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨_, _, _, iss, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨nextGe, -⟩ := ack_next henv hack
  refine hrec.1.go_back_pending.of_step
    (fun _ _ => ⟨hst.four, nextGe, Nat.le_of_eq (by rw [smax]), iss, unaLe⟩) hagreed
    (.received x m :: es) hlog (fun e he z n => ?_) (fun hs => ?_)
    (.of_received hagreed es hlog
      (fun e he => by
        rcases react e he with q | ⟨t, y, rfl⟩
        · exact q.1
        · exact .inl rfl)
      (.inr (.inr (.inr (by rw [hx]; rfl))))
      (fun _ => by simp [entersEstablished, henv.phase]))
  · rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · intro h
      rcases react e he with q | ⟨t, y, rfl⟩
      · exact q.not_sent z n h
      · cases h
  · have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
      rw [hlog]; simp
    change (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = false
    rw [hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc (fun tr => ourSyns (proj tr))
      TcpLayerTopRowRecovery.ourSyns_snoc_reaction _ _ react,
      TcpLayerTopRowRecovery.proj_snoc_received, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx]
    exact hs

omit hrel hNB hDue hrun in
theorem ack_iw_count_nonadvancing (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) (same : c2.send.una = c.send.una) :
    TcpLayerTopRowIwCount.IwCount c2 inc' := by
  intro _ _ establishedAfter noData noRecovery queued
  obtain ⟨history, sends, lost⟩ := ack_initial_history hR hRows hslot hst hcs hm henv hack hout
    x hx es hlog hes segment notSyn ackFlag
  have establishedBefore := (history establishedAfter noData).mpr same
  have agreed := go_agreed henv hout
  have noDataBefore : firstDataAcked inc.agreed inc.proto = false := by
    change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at noData
    rw [agreed, hlog] at noData
    exact firstDataAcked_append_false _ _ _ noData
  have noRecoveryBefore : recoveryEntered inc.agreed (entries inc.log) = false := by
    rw [agreed, hlog] at noRecovery
    exact recoveryEntered_false_of_append _ _ _ noRecovery
  obtain ⟨_, _, matched⟩ := go_matched hout
  have notFast : c2.congestion.recovery ≠ .Fast := by
    intro fast
    obtain ⟨_, _, _, _, _, fastIff, inRecovery, _⟩ := matched.cong_sync (go_four hout) establishedAfter
    have episode := (fastIff.mp (by rw [k.cong]; exact fast)).elim inRecovery id
    have entered := TcpLayerTopRowIwCount.recoveryEntered_of_episode _ _ establishedAfter episode
    rw [entered] at noRecovery
    cases noRecovery
  obtain ⟨ack, lifted, _, _, _, _, _, una, max, _⟩ := ack_stage henv hack
  obtain ⟨_, _, _, _, _, _, iss, _, _⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have buf := TcpLayerTopOpenGoReads.ack_buffer_kept (bufLaw laws) (runsLaw laws) henv hack same
  have queuedBefore : c.send.fin = .None ∨ c.send.max.val < textStart c + c.send_buffer.len.val := by
    unfold textStart at queued ⊢
    rwa [ack_fin henv hack, max, same, iss, buf] at queued
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨bit, first, count, oldLost⟩ := hrec.1.iw_count hst.four notTimeWait establishedBefore
    noDataBefore noRecoveryBefore queuedBefore
  obtain ⟨keepBit, keepCount⟩ := ack_nonadvancing_initial_window henv hack same notFast
  refine ⟨?_, by rw [same, iss]; exact first, by rw [sends, keepCount]; exact count, ?_⟩
  · change TcpLayerTopAckStageGate.iwBit c2 ≠ 0
    rw [keepBit]
    exact bit
  intro synLostAfter
  obtain ⟨oldWindow, oldPhase⟩ := oldLost (lost ▸ synLostAfter)
  have leAck : ack.val ≤ c.send.una.val := by
    by_contra! advancing
    rw [una, ite_eq_left advancing] at same
    rw [same] at advancing
    omega
  obtain ⟨cg, next, frame, _, duplicate, other, outcome, _, _, _, _, firstDup, _, _, fastKept, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion (runsLaw laws) henv.sacked
      (Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim) henv.cong henv.cold
      (Nat.le_trans henv.iss_lo henv.iss_le_una) (Nat.le_of_lt henv.max_lim) henv.state hack lifted leAck
  have afterCong : c2.congestion = next := by
    rcases outcome with ⟨sameCong, _⟩ | ⟨_, _, _, sack, _⟩
    · exact sameCong
    · exact (notFast sack.2.2.2.2.1).elim
  have bounds : next.cwnd.val ≤ cg.cwnd.val ∧ next.recovery = cg.recovery ∧ next.mss = cg.mss := by
    by_cases trigger : ack = c.send.una ∧ (sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window)
    · have acked : c.send.iss.val < c.send.una.val := by omega
      have noFirst : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        intro first
        apply notFast
        rw [afterCong]
        exact firstDup trigger.1 acked trigger.2 first
      have quiet := duplicate trigger.1 acked trigger.2 noFirst
      exact ⟨Nat.le_of_eq (congrArg UScalar.val (quiet.2.2.2.1
        (fun fast => notFast (fastKept (frame.recovery_kept.symm.trans fast))))),
        by have eq := congrArg congestion.Congestion.recovery quiet.1; exact eq,
        by have eq := congrArg congestion.Congestion.mss quiet.1; exact eq⟩
    · have quiet := other (fun e _ t => trigger ⟨e, t⟩)
      exact ⟨quiet.2, by have eq := congrArg congestion.Congestion.recovery quiet.1; exact eq,
        by have eq := congrArg congestion.Congestion.mss quiet.1; exact eq⟩
  rw [afterCong, bounds.2.2, frame.mss_kept, bounds.2.1, frame.recovery_kept]
  exact ⟨Nat.le_trans bounds.1 (Nat.le_trans frame.cwnd_le oldWindow), oldPhase⟩

end Go
end TcpLayerTopOpenGoRowRecords
