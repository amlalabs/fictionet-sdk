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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.CongFloor
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvFastCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.AcceptAckOpenedCong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.Reads.ReadsFinAckOwedClose
import TcpLayer.Lemmas.OpenGo.RowRecords.AckHandoff
import TcpLayer.Lemmas.OpenGo.RowRecords.AckHoldStart
import TcpLayer.Lemmas.OpenGo.RowRecords.AckIwCountNonadvancing
import TcpLayer.Lemmas.OpenGo.RowRecords.AckLtCredit
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.OpenGo.RowRecords.GoRtoArmed
import TcpLayer.Lemmas.OpenGo.RowRecords.Tail
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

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

set_option warningAsError false
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- **What the step keeps for the row reads** (`TcpLayerTopOpenGoReads.GoKeeps`):
the ACK stage (`ack_keeps`), then the tail (`close_tail_keeps`,
`open_tail_keeps`) by `tail_out`. -/
theorem go_keeps {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    TcpLayerTopOpenGoReads.GoKeeps c c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  refine TcpLayerTopOpenGoReads.goKeeps_of (bufLaw laws) (runsLaw laws) henv hack k ?_
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
  · exact TcpLayerTopOpenGoReads.close_tail_keeps (bufLaw laws) (runsLaw laws) henv hcl hrfin hseg
      hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
  · exact TcpLayerTopOpenGoReads.open_tail_keeps (bufLaw laws) (runsLaw laws) henv hack out

omit hrel hR hNB hDue hcs hout in
/-- A FIN-WAIT-1 row at SND.UNA = ISS after the step was one before it: the
receive tail leaves FIN-WAIT-1 only from FIN-WAIT-1 (`open_tail_synUnacked`;
`close_tail_any` keeps the state of a CLOSE-WAIT / CLOSING / LAST-ACK row) and
the ACK stage enters it from nothing else (`ack_go_facts`); SND.UNA only rises
past ISS (`ack_keeps`), so the ACK did not acknowledge our SYN and SND.NXT is
kept (`arrive_ack_with_sync_total_spec`). That ACK keeps SMSS, the recovery
flag and the previous loss window's end and does not raise cwnd
(`fw1_iss_dup_cong`, SND.MAX <= ISS + 2 by `fw1_iss_max_le`); the tail keeps
the congestion and cold send state and the agreement (`TailKeep`); the log
grows by the arrival, no SYN, and `cwndReduced` reactions, which add no SYN
sent or received (`synLost_snoc_received`, `ourSyns_cwnd`). -/
theorem go_fw1SynCong {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    Fw1SynCong c' inc' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, hag, -, -, hiss2, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨-, -, -, -, -, -, hune, -⟩ :=
    TcpLayerTopOpenGoReads.ack_keeps (bufLaw laws) (runsLaw laws) henv hack
  intro hfw' hu'
  -- the row before the step: FIN-WAIT-1 or CLOSING at SND.UNA = ISS
  have hc2 : c2.state = .FinWait1 ∨ c2.state = .Closing := by
    rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
    · obtain ⟨-, -, hs', -⟩ :=
        TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
          hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
      rw [← hs']
      exact hfw'
    · exact Or.inl (TcpLayerTopOpenGoReads.open_tail_synUnacked (bufLaw laws) (runsLaw laws) henv
        hack h2st' out (Or.inr hfw'))
  have hcfw : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩
    · rw [← e]; exact hc2
    · rw [e] at hc2; rcases hc2 with h | h <;> cases h
    · rw [e] at hc2; rcases hc2 with h | h <;> cases h
  have hu2i : c2.send.una = c.send.iss := by
    have h := hu'
    rw [k.send, hiss2] at h
    exact h
  have hu0 : c.send.una = c.send.iss := by
    have h1 := henv.iss_le_una
    have h2 : c2.send.una.val = c.send.iss.val := congrArg UScalar.val hu2i
    apply UScalar.eq_of_val_eq
    omega
  have hu2 : c2.send.una = c.send.una := hu2i.trans hu0.symm
  -- the ACK: in range (the step goes on), not past SND.UNA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout', hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws)
      c sg sack sack_len henv.state henv.cold henv.send_buf henv.flight.planning henv.sacked henv.iss_lo
      (by have := henv.iss_le_una; have := henv.una_le_max; have := henv.max_lim; omega)
      henv.iss_le_una henv.una_le_max (le_of_lt henv.max_lim)
      (by have := henv.una_le_max; have := henv.max_lim; omega) henv.next_lim henv.send_shift
      henv.cong henv.rtt_valid henv.rtt_bounded hflight
  rw [hack] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [← hs1] at hout'
  rw [← hs2] at hin
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout' (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin hrangeInside
  have hunaEq := inRangeFacts.una_after
  have hnadv : ¬ c.send.una.val < ack.val := by
    intro hlt
    simp only [hlt, ↓reduceIte] at hunaEq
    have h := congrArg UScalar.val (hunaEq.symm.trans hu2)
    omega
  -- the congestion state the ACK leaves
  have hmaxle : c.send.max.val ≤ c.send.iss.val + 2 := by
    rcases hcfw with e | e
    · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e hu0
    · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
        (hrec.2.1.closing_no_text e hu0) hu0
  have hsd : c.send_cold.sack_dups.val < 3 := by
    by_cases hlt : c.send.iss.val < c.send.max.val
    · have hnsyn : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
        change (sndState inc.agreed inc.proto).synAcked = false
        rw [(hm.snd_sync hst.four hlt).2.2.2.1, hu0]; simp
      have hle := (hrec.2.2.2.sack_dups hst.four).le
      rw [TcpLayerTopHandshakeSynRecvGoCong.sackDupAcks_zero_of_not_synAcked _ _ hnsyn] at hle
      omega
    · have h0 := hrec.2.2.2.sack_dups_idle hst.four (by rw [hu0]; omega)
      rw [h0]; decide
  obtain ⟨cmss, crec, ccwnd, cprev, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) hack hcfw hu0 henv.sacked
      henv.cong henv.max_lim henv.una_le_max hmaxle hlift hrange.1 (Nat.le_of_not_lt hnadv) hsd
  obtain ⟨h0, hl⟩ := hrec.2.1.fw1_syn_cong hcfw hu0
  have hcg : c'.congestion = c2.congestion := k.cong
  have hmss' : c'.congestion.mss = c.congestion.mss := by rw [hcg]; exact cmss
  have hsm' : c'.agreed.send_mss = c.agreed.send_mss := by rw [k.agreed, hag]
  -- the log: the arrival (no SYN) and `cwndReduced` reactions
  have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hp := go_proto x es hlog
  have hxs : x.seg.header.flags.syn = false := by rw [hx]; exact hflags.2.1
  have hlost : synLost inc'.proto = synLost inc.proto := by
    rw [hp, synLost_congr (TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hcw)
      (TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ hcw)]
    exact synLost_snoc_received _ _ (by rw [hxs, Bool.and_false])
  refine ⟨⟨by rw [hmss', hsm']; exact h0.mss_eq, by rw [hcg, crec]; exact h0.not_fast,
    by rw [k.cold, cprev]; exact h0.prev_loss_zero, ?_⟩, fun l => ?_⟩
  · rw [hmss', hcg]
    exact Nat.le_trans ccwnd h0.iw_cap
  · rw [hlost] at l
    rw [hmss', hcg]
    exact Nat.le_trans ccwnd (hl l)

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout x hx es hlog hes in
/-- An advancing ACK outside fast recovery keeps both congestion floors. -/
theorem ack_advance_open_floor {ack : U64}
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (adv : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (openPhase : c.congestion.recovery ≠ .Fast) :
    c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
      c2.congestion.mss.val ≤ c2.congestion.cwnd.val := by
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨oldThreshold, oldWindow, -⟩ := hrec.2.1.cwnd_floor hst.four
  have oldWindow := oldWindow (Or.inl openPhase)
  have maxWindow := (hrec.2.1.cwnd_le_largest hst.four).1
  have finish (before after : conn.Conn Bf Rn) (ece : Bool)
      (kept : c2.congestion = after.congestion)
      (outcome : after.congestion = before.congestion ∨
        (∃ ns, arrive.Conn.enter_sack_recovery mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst before ece true ns = ok after ∧
          TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
            (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) before before.sacked after.congestion))
      (mss : before.congestion.mss = c.congestion.mss)
      (threshold : before.congestion.mss.val ≤ before.congestion.ssthresh.val)
      (window : before.congestion.mss.val ≤ before.congestion.cwnd.val) :
      c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
        c2.congestion.mss.val ≤ c2.congestion.cwnd.val := by
    rw [kept]
    rcases outcome with same | ⟨_, entered, _⟩
    · rw [same]; exact ⟨threshold, window⟩
    · have mssLimit : before.congestion.mss.val ≤ 65535 := by rw [mss]; exact henv.cong.1
      obtain ⟨threshold, windowAfter⟩ :=
        TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_floor mssLimit entered threshold
      exact ⟨threshold, windowAfter window⟩
  by_cases echo : c.agreed.ecn = .On ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true
  · obtain ⟨_, before, after, frame, -, -, beforeCong, -, -, -, -, -, tail, outcome, _, _, _, floor⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) henv.sacked
        unaLimit henv.cong nsr ntw henv.next_lim henv.send_shift hack lifted adv within openPhase
        echo.1 echo.2
    obtain ⟨window, threshold⟩ := floor oldWindow oldThreshold
    exact finish before after true tail.1 (outcome.imp (fun ⟨_, _, _, h⟩ => by rw [h]) id)
      (by rw [beforeCong]; exact frame.mss_kept)
      (by rw [beforeCong]; exact threshold) (by rw [beforeCong]; exact window)
  have noEcho : c.agreed.ecn = .Off ∨ (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = false := by
    cases enabled : c.agreed.ecn
    · exact Or.inl rfl
    · cases ece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece
      · exact Or.inr rfl
      · exact (echo ⟨enabled, ece⟩).elim
  obtain ⟨_, pass, r, cg, before, after, step, beforeCong, -, -, -, -, -, -, tail, outcome, -, cubic, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_cc (runsLaw laws) henv.sacked
      unaLimit henv.cong.1 nsr ntw henv.next_lim henv.send_shift hack lifted adv within openPhase
      noEcho henv.cold
  have hcwHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).cwnd = c.congestion.cwnd :=
    TcpLayerTopDataGeneralGoAdvCong.hyAcked_cwnd _ ack c.send.max pass r
  have hmsHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).mss = c.congestion.mss :=
    TcpLayerTopDataGeneralGoAdvCong.hyAcked_mss _ ack c.send.max pass r
  have hrecHy : (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).recovery = c.congestion.recovery :=
    TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery _ ack c.send.max pass r
  have hyThreshold : c.congestion.mss.val ≤ (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).ssthresh.val := by
    rcases (TcpEffect.hyAcked_frame (TcpEffect.ackCongestion c ack) ack c.send.max pass r).2 with same | ⟨lowered, _⟩
    · rw [same]
      exact TcpEffect.le_ackCongestion_ssthresh oldThreshold (Nat.le_trans henv.cong.1 (by decide))
    · rw [lowered]; exact oldWindow
  have grow : c.congestion.cwnd.val ≤ cg.cwnd.val ∧
      c.congestion.mss.val ≤ cg.ssthresh.val ∧ cg.mss = c.congestion.mss := by
    rcases step with reno | ⟨algorithm, shape⟩
    · obtain ⟨window, threshold, mss, -⟩ :=
        TcpLayerTopCongFloor.open_ack_floor reno (by rw [hcwHy]; exact maxWindow)
      exact ⟨by rwa [hcwHy] at window, by rw [threshold]; exact hyThreshold, mss.trans hmsHy⟩
    · obtain ⟨-, _, _, _, _, run⟩ := cubic algorithm
      have hs := shape.of_hyAcked
      have hss_eq : cg.ssthresh = (TcpEffect.hyAcked (TcpEffect.ackCongestion c ack) ack c.send.max pass r).ssthresh := by
        obtain ⟨c1, cb1, h1, -, -, -, hss, -, -⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_new_ack_total_spec _ _ _ _ _ _ _ (by rw [hmsHy]; exact henv.cong.1)
        rw [run] at h1
        exact (congrArg (·.1.ssthresh) (TcpLayerArrive.ok_inj h1)).trans hss
      have window := (cubic_new_ack_bounds run (by rw [hrecHy]; exact openPhase)
        (by rw [hcwHy]; exact maxWindow)).1
      exact ⟨by rwa [hcwHy] at window, by rw [hss_eq]; exact hyThreshold, hs.mss⟩
  have threshold : before.congestion.mss.val ≤ before.congestion.ssthresh.val := by
    rw [beforeCong, grow.2.2]
    exact grow.2.1
  have window : before.congestion.mss.val ≤ before.congestion.cwnd.val := by
    rw [beforeCong, grow.2.2]
    exact oldWindow.trans grow.1
  exact finish before after false tail.1 (outcome.imp (fun h => h.1) id) (by rw [beforeCong]; exact grow.2.2) threshold window

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- An advancing ACK in fast recovery keeps the threshold floor and restores the window floor
on a full ACK that leaves recovery. -/
theorem ack_advance_fast_floor {ack : U64}
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (adv : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (fast : c.congestion.recovery = .Fast) :
    c2.congestion.mss.val ≤ c2.congestion.ssthresh.val ∧
      (c2.congestion.recovery ≠ .Fast → c2.congestion.mss.val ≤ c2.congestion.cwnd.val) := by
  have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have nsr : c.state ≠ .SynReceived := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have ntw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have acked : c.send.iss.val < c.send.una.val := by
    refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact closing_iss_not_fast hrec e same fast
  have saved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs hm hst.four
    (fast_established hRows hslot hst hm hrec henv fast) fast
  have sum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    have := henv.max_lim
    omega
  obtain ⟨_, before, after, part, full, -, -, -, -, -, tail, outcome, _, _, floor⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases (runsLaw laws) henv.sacked
      unaLimit henv.cong nsr ntw acked hack lifted adv within fast henv.cold sum
  have oldThreshold := (hrec.2.1.cwnd_floor hst.four).1
  have threshold := floor (fun on => Nat.lt_of_le_of_lt (hrec.2.1.fast_una_le hst.four fast)
    (hrec.2.1.fast_recover_lt_ru hst.four on fast)) oldThreshold
  rw [tail.1]
  rcases outcome with ⟨_, _, _, same⟩ | ⟨_, entered, entry⟩
  · rw [same]
    refine ⟨threshold, fun openPhase => ?_⟩
    have past : c.congestion.recover.val < ack.val :=
      Nat.lt_of_not_ge (fun still => openPhase (part still).1)
    rw [(full past).2.2.2.2.2.1]
    exact threshold
  · have mss : before.congestion.mss = c.congestion.mss := by
      by_cases past : c.congestion.recover.val < ack.val
      · exact (full past).2.2.1
      · exact (part (Nat.le_of_not_lt past)).2.2.1
    have mssLimit : before.congestion.mss.val ≤ 65535 := by rw [mss]; exact henv.cong.1
    exact ⟨(TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_floor mssLimit entered threshold).1,
      fun openPhase => (openPhase entry.2.2.2.2.1).elim⟩

omit hrel hNB hDue hrun hout x hx es hlog hes in
/-- The ACK and receive tail preserve the MSS floors and the order of the probe marker. -/
theorem go_cwndFloor (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    CwndFloor c' := by
  intro _
  obtain ⟨oldThreshold, oldWindow, oldProbe⟩ := hrec.2.1.cwnd_floor hst.four
  have probe : c'.retrans.probe_at = c.retrans.probe_at := by
    rw [k.retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hack
  obtain ⟨ack, lifted, -, within, _, _, _, una, _, _⟩ := ack_stage henv hack
  have finalUna : c'.send.una = c2.send.una := congrArg conn.Sending.una k.send
  suffices bounds : c'.congestion.mss.val ≤ c'.congestion.ssthresh.val ∧
      (c'.congestion.recovery ≠ .Fast ∨ c'.retrans.probe_at = c'.send.una →
        c'.congestion.mss.val ≤ c'.congestion.cwnd.val) from
    ⟨bounds.1, bounds.2, go_probe_order hst hrec hack k gk⟩
  rw [k.cong]
  by_cases advances : c.send.una.val < ack.val
  · by_cases fast : c.congestion.recovery = .Fast
    · obtain ⟨threshold, window⟩ := ack_advance_fast_floor hR hRows hslot hst hcs hm hrec henv hack
        lifted advances within fast
      refine ⟨threshold, fun condition => ?_⟩
      rcases condition with openPhase | sameProbe
      · exact window openPhase
      · rw [probe, finalUna, una, ite_eq_left advances] at sameProbe
        rcases oldProbe with unset | ⟨_, earlier⟩
        · have limit : ack.val < seq.LIMIT.val := Nat.lt_of_le_of_lt within henv.max_lim
          have far : seq.LIMIT.val ≤ seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
          rw [unset] at sameProbe
          have values := congrArg UScalar.val sameProbe
          omega
        · rw [sameProbe] at earlier
          exact (Nat.not_lt_of_ge earlier advances).elim
    · obtain ⟨threshold, window⟩ := ack_advance_open_floor hst hrec henv hack lifted advances within fast
      exact ⟨threshold, fun _ => window⟩
  · have unaKept : c'.send.una = c.send.una := by rw [finalUna, una, ite_eq_right advances]
    have unaLimit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, fastKept, floors⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) henv.sacked unaLimit
        henv.cong henv.cold (Nat.le_trans henv.iss_lo henv.iss_le_una)
        (Nat.le_of_lt henv.max_lim) henv.state hack lifted (Nat.le_of_not_lt advances)
    obtain ⟨threshold, window⟩ := floors
      (fun fast on => Nat.lt_of_le_of_lt (hrec.2.1.fast_una_le hst.four fast)
        (hrec.2.1.fast_recover_lt_ru hst.four on fast)) oldThreshold
      (fun outside => oldWindow (Or.inl outside))
    refine ⟨threshold, fun condition => window ?_⟩
    rcases condition with outside | sameProbe
    · exact oldWindow (Or.inl (fun fast => outside (fastKept fast)))
    · rw [probe, unaKept] at sameProbe
      exact oldWindow (Or.inr sameProbe)

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes in
theorem split_first_loss (burst : List (Entry Msg))
    (lost : ∃ t y, Entry.lossDetected t y ∈ burst) :
    ∃ before t y after, burst = before ++ Entry.lossDetected t y :: after ∧
      ∀ e ∈ before, ∀ t y, e ≠ .lossDetected t y := by
  classical
  induction burst with
  | nil => simp at lost
  | cons head tail ih =>
    by_cases isLoss : ∃ t y, head = .lossDetected t y
    · obtain ⟨t, y, rfl⟩ := isLoss
      exact ⟨[], t, y, tail, rfl, by simp⟩
    · obtain ⟨t, y, member⟩ := lost
      have later : .lossDetected t y ∈ tail := by
        rcases List.mem_cons.mp member with same | later
        · exact False.elim (isLoss ⟨t, y, same.symm⟩)
        · exact later
      obtain ⟨before, t, y, after, eq, clean⟩ := ih ⟨t, y, later⟩
      refine ⟨head :: before, t, y, after, by simp [eq], ?_⟩
      intro e member t y
      rcases List.mem_cons.mp member with rfl | member
      · exact fun eq => isLoss ⟨t, y, eq⟩
      · exact clean e member t y

omit hrel hNB hDue hrun in
/-- **R1 after the ACK stage.** An ACK that moves SND.UNA starts a fresh stall (`of_advance`):
nothing is counted at the new SND.UNA, and a partial ACK clears the R1 mark (`AckStall`). An
ACK that keeps SND.UNA either is processed in the zero-window regime, which ends the stall:
the count restarts and the mark clears; or it keeps the stall running (`sameR1Stall_snoc_win`),
the mark only stays, and the guard is kept, or a duplicate-ACK entry into fast recovery is
excluded by its `recover` guard. A native probe answer comes only once our SYN is
acknowledged (`syn_probe_unanswered`), so with SND.UNA = ISS the old log has no answered probes. -/
theorem ack_r1 (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    R1Row c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have four : HasFourTuple c.state := hst.four
  have old := hrec.1.r1
  -- a probe is answered only once our SYN is acknowledged (`syn_probe_unanswered`)
  have paIss (pa : c.probe_answered = .Yes) : c.send.iss.val < c.send.una.val := by
    have := henv.iss_le_una
    by_contra h
    rw [hm.syn_probe_unanswered four (UScalar.eq_of_val_eq (by omega))] at pa
    cases pa
  obtain ⟨_, _, _, _, span, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨hu1, _, _, iss2, smax, -, ack, -, una, -, high, newLog, sameWire, stall, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws)
      henv hm sent decoded processed isAck hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  obtain ⟨settings2, next2⟩ :=
    TcpLayerTopOpenGoTail.ack_go_settings_next (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨hissS, huS, hnxtS, hsynS, -⟩ := hm.snd_sync four sent
  have hiss0 : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hissS]; rfl
  have notTw : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  have split : entries inc.log ++ Entry.received x m :: es =
      (entries inc.log ++ [Entry.received x m]) ++ es := by simp
  have noTimer : ∀ e ∈ (Entry.received x m :: es), ∀ t, e ≠ .timerExpired t := by
    intro e he t
    rcases List.mem_cons.mp he with rfl | he'
    · intro h; cases h
    · rcases hes e he' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        intro h <;> cases h
  have noSend : ∀ e ∈ (Entry.received x m :: es), ∀ s n, e ≠ .sent s n := by
    intro e he s n
    rcases List.mem_cons.mp he with rfl | he'
    · intro h; cases h
    · rcases hes e he' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        intro h <;> cases h
  have sndAfter : sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: es)) =
      sndState inc.agreed (inc.proto ++ [.received x]) := by
    rw [split, sndState_append_reaction _ _ _ react, TcpLayerTopRowRecovery.proj_snoc_received]
    rfl
  by_cases adv : c.send.una.val < ack.val
  · -- SND.UNA moves: a fresh stall
    have u2 : c2.send.una = ack := by rw [una]; simp [adv]
    have u2v : c2.send.una.val = ack.val := congrArg UScalar.val u2
    have smaxv : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
    have flight : c.send.una.val < c.send.max.val := Nat.lt_of_lt_of_le adv high
    have none0 : c.retrans.first_handoff = .None :=
      (hrec.1.deferred_origin four).flight_no_handoff flight
    have partialOf (run : c2.send.una.val < c2.send.max.val ∨
        c2.retrans.first_handoff = .Deferred) : ack.val < c.send.max.val := by
      rcases run with fl | d
      · omega
      · rw [handoff, none0] at d; cases d
    refine R1Row.of_advance hagreed hlog noTimer ?_ ?_
      (fun _ run => (stall.1 adv (partialOf run)).2.2)
      (fun _ run _ _ _ => by rw [(stall.1 adv (partialOf run)).2.1]; rfl)
    · have different : UInt32.ofNat c.send.una.val ≠ UInt32.ofNat c.send.max.val :=
        TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt flight (by omega)
      have before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
          some (UInt32.ofNat c.send.una.val) := by
        show earliestOutstanding inc.agreed inc.proto = _
        simp [earliestOutstanding, hissS, huS, hnxtS, different]
      intro h
      unfold earliestRtoPosition at h
      rw [before] at h
      have h' : UInt32.ofNat c.send.una.val = r1Pos c2 := Option.some.inj h
      exact TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt (show c.send.una.val < c2.send.una.val by omega)
        (by omega) h'
    · rw [sndAfter, hu1]
      change (sndState inc.agreed inc.proto).una ≠ _
      rw [huS]
      exact TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt (by omega) (by omega)
  · -- SND.UNA stays
    have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
    have notNew : acksNew inc.agreed inc.proto x = false := by
      rw [newLog]; exact decide_eq_false adv
    have shift (acked : c.send.iss.val < c.send.una.val) :
        sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
      TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR henv.state
        (by rw [hcs]; simp) hm acked henv.una_le_max
    have regime := TcpLayerTopDataGeneralGoAckSndRow.zeroWindowRegime_nonadvancing_go
      (bufLaw laws) (runsLaw laws) henv hm sent shift decoded noSyn isAck processed notNew m hack
    have stalls := stall.2 adv
    dsimp only at stalls
    obtain ⟨probeOn, probeOff⟩ := stalls
    have peer : (peerSyn inc.proto).isSome = true → (peerSyn inc'.proto).isSome = true := by
      intro h
      change (peerSyn (proj (entries inc'.log))).isSome = true
      rw [hlog, split, append_reaction_of_snoc (fun tr => peerSyn (proj tr))
        (fun tr e r => peerSyn_snoc_reaction tr e r) _ _ react,
        TcpLayerTopRowRecovery.proj_snoc_received,
        TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl (by
          simpa [Segment.isSyn] using noSyn))]
      exact h
    have syns : ourSyns inc'.proto = ourSyns inc.proto := by
      change ourSyns (proj (entries inc'.log)) = _
      rw [hlog, split, append_reaction_of_snoc (fun tr => ourSyns (proj tr))
        (fun tr e r => ourSyns_snoc_reaction tr e r) _ _ react,
        TcpLayerTopRowRecovery.proj_snoc_received, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
      rfl
    have iu (h : c2.send.una ≠ c2.send.iss) : c.send.iss.val < c.send.una.val := by
      rw [u2, iss2] at h
      have := henv.iss_le_una
      have : c.send.una.val ≠ c.send.iss.val := fun e => h (UScalar.eq_of_val_eq e)
      omega
    have clock' : R1Clock c2 := by
      intro _ _ acked zero _
      rw [(probeOn ⟨iu acked, Or.inr zero⟩).2.1]; rfl
    by_cases probe : c.send.iss.val < c.send.una.val ∧
        (c.send.window = 0#u64 ∨ c2.send.window = 0#u64)
    · -- the zero-window regime: the stall ends
      have r1off := (probeOn probe).2.2
      have zwT : (zeroWindowRegime inc.agreed inc.proto ||
          zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) = true := by
        rw [regime]; exact decide_eq_true probe
      have cnt0 : ∀ y, retransmissionTimeouts inc'.agreed (entries inc'.log) y = 0 := by
        intro y
        have le := retransmissionTimeouts_append_le inc.agreed
          (entries inc.log ++ [.received x m]) es y
          (fun e he => noTimer e (List.mem_cons_of_mem _ he))
        have z : retransmissionTimeouts inc.agreed (entries inc.log ++ [.received x m]) y = 0 := by
          rw [retransmissionTimeouts_snoc_received, TcpLayerTopRowRecovery.proj_snoc_received]
          have z1 : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
              zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [Event.received x])) = true :=
            zwT
          simp [z1, isAck, processed]
        rw [hagreed, hlog, split]
        omega
      refine R1Row.of_received old (fun _ => four) iss2 u2 smax (next2 u2) handoff hagreed hlog
        noTimer noSend (fun pos => absurd pos (by rw [cnt0]; exact Nat.lt_irrefl 0))
        (fun c3 => absurd c3 (by rw [cnt0]; decide)) peer syns
        (Or.inr ⟨fun k₀ hk₀ st => ?_, fun _ => r1off⟩)
        (fun _ a _ => by rw [r1off] at a; cases a) clock'
      have hl : (entries inc.log).length < (entries inc.log ++ Entry.received x m :: es).length := by
        simp
      have get : (entries inc.log ++ Entry.received x m :: es)[(entries inc.log).length]? =
          some (.received x m) := by simp
      have t0 : (entries inc.log ++ Entry.received x m :: es).take (entries inc.log).length =
          entries inc.log := by simp
      have t1 : (entries inc.log ++ Entry.received x m :: es).take
          ((entries inc.log).length + 1) = entries inc.log ++ [.received x m] := by
        rw [split]; exact List.take_left' (by simp)
      have w : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false ∧
          zeroWindowRegime inc.agreed (proj (entries inc.log ++ [.received x m])) = false := by
        rcases st with ⟨_, _, win⟩ | ⟨_, _, win⟩
        · have := win _ x m (Nat.le_of_lt hk₀) hl get isAck processed
          rwa [t0, t1] at this
        · have := win _ x m (Nat.le_of_lt hk₀) hl get isAck processed
          rwa [t0, t1] at this
      rw [TcpLayerTopRowRecovery.proj_snoc_received] at w
      change zeroWindowRegime inc.agreed inc.proto = false ∧
        zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) = false at w
      rw [w.1, w.2] at zwT
      cases zwT
    · -- outside the regime: the stall runs on
      have zwF : (zeroWindowRegime inc.agreed inc.proto ||
          zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) = false := by
        rw [regime]; exact decide_eq_false probe
      obtain ⟨zw0, zw1⟩ := Bool.or_eq_false_iff.mp zwF
      obtain ⟨_, _, advKept⟩ := probeOff probe
      have sndRx : sndState inc.agreed (inc.proto ++ [.received x]) =
          { sndState inc.agreed inc.proto with
            synAcked := (sndState inc.agreed (inc.proto ++ [.received x])).synAcked
            wnd := (sndState inc.agreed (inc.proto ++ [.received x])).wnd
            effWnd := (sndState inc.agreed (inc.proto ++ [.received x])).effWnd
            maxWnd := (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd } := by
        have compare := (TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack _ _ _
          processed isAck hiss0).symm.trans notNew
        rw [TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack _ _ _
          processed isAck hiss0]
        dsimp only
        simp only [compare, Bool.false_eq_true, ↓reduceIte]
      have outEq : ∀ y, outstanding (sndState inc.agreed (inc.proto ++ [.received x])) y =
          outstanding (sndState inc.agreed inc.proto) y := by
        intro y; rw [sndRx]; rfl
      have eoEq : earliestOutstanding inc.agreed (inc.proto ++ [.received x]) =
          earliestOutstanding inc.agreed inc.proto := by
        unfold earliestOutstanding; rw [sndRx]
      have unaEq : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          (sndState inc.agreed inc.proto).una := by rw [sndRx]
      have origin : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
          deferredRtoOrigin inc.agreed (entries inc.log) := by
        rw [TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
        simp only [TcpLayerTopRowRecovery.proj_snoc_received]
        have e1 : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [Event.received x]) =
            earliestOutstanding inc.agreed (proj (entries inc.log)) := eoEq
        have z1 : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [Event.received x])) = false :=
          zwF
        simp [e1, z1]
      have ext : ∀ k, sameR1Stall inc.agreed (entries inc.log) (r1Pos c) k
          (entries inc.log).length →
          sameR1Stall inc.agreed (entries inc.log ++ Entry.received x m :: es) (r1Pos c) k
            (entries inc.log ++ Entry.received x m :: es).length := by
        intro kk st
        have one := sameR1Stall_snoc_win (e := Entry.received x m)
          (fun _ => by rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact unaEq)
          (fun o => by
            rw [TcpLayerTopRowRecovery.proj_snoc_received]; exact (outEq _).trans o)
          (fun _ _ _ _ _ => by
            rw [TcpLayerTopRowRecovery.proj_snoc_received]
            exact ⟨zw0, zw1⟩)
          (fun pos => by
            have pos' : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
                earliestRtoPosition inc.agreed (entries inc.log) := by
              unfold earliestRtoPosition
              rw [TcpLayerTopRowRecovery.proj_snoc_received, origin]
              exact congrArg (fun o => Option.or o _) eoEq
            refine ⟨pos'.trans pos, ?_⟩
            unfold ordinaryRtoStallSince
            rw [origin]
            cases hd : (deferredRtoOrigin inc.agreed (entries inc.log)).filter
                (fun o => o.seq == r1Pos c) with
            | some o => simp
            | none =>
              simp only [Option.map_none, Option.none_or]
              have eo : earliestOutstanding inc.agreed (proj (entries inc.log)) =
                  some (r1Pos c) := by
                unfold earliestRtoPosition at pos
                cases he : earliestOutstanding inc.agreed (proj (entries inc.log)) with
                | some v => rw [he] at pos; exact pos
                | none =>
                  rw [he] at pos
                  simp only [Option.none_or, Option.map_eq_some_iff] at pos
                  obtain ⟨o, ho, hs⟩ := pos
                  rw [ho] at hd
                  simp [Option.filter, hs] at hd
              have outY := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding eo
              rw [TcpLayerTopCloseArriveOpenFinRfc.stalledSince_snoc_received]
              have o1 : outstanding (sndState inc.agreed (proj (entries inc.log) ++
                  [Event.received x])) (r1Pos c) = true := (outEq _).trans outY
              have u1 : (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una =
                  (sndState inc.agreed (proj (entries inc.log))).una := unaEq
              have z1 : (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
                  zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [Event.received x])) =
                    false := zwF
              simp [o1, u1, z1])
          st
        rw [split]
        exact sameR1Stall_append_calm (Calm.of_reaction react) one
      refine R1Row.of_received old (fun _ => four) iss2 u2 smax (next2 u2) handoff hagreed hlog
        noTimer noSend ?_ ?_ peer syns (Or.inl ext)
        (fun _ a on => ⟨advKept a, by rw [← settings2]; exact on⟩) clock'
      · -- the guard: no entry into fast recovery under it
        intro _ g
        rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k.cong
            segment notSyn ackFlag with
          ⟨hn, -⟩ | ⟨-, -, una2, rec2, recov2, -⟩ | ⟨hn, -⟩ | ⟨-, entry, -, -, -⟩
        · exact absurd hn (by change ¬ acksNew inc.agreed inc.proto x = true; rw [notNew]; decide)
        · rw [una2, rec2, recov2]; exact g
        · exact absurd hn (by change ¬ acksNew inc.agreed inc.proto x = true; rw [notNew]; decide)
        · exfalso
          rcases entry with ent | ⟨-, -, lt⟩
          · have dup := (TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
              (bufLaw laws) (runsLaw laws) henv hm four hrec.1 sent decoded processed isAck noSyn
              sameWire).mpr ent
            have gd := dup.2.2.2.2.2
            change c.congestion.recover.val < c.send.una.val - 1 at gd
            have := g.1
            omega
          · have := g.1
            omega
      · -- no answered probes before: outside the regime the window is open, and before our
        -- SYN is acknowledged no probe was answered
        intro _ _
        cases hp : probesAnswered inc.agreed inc.proto
        · rfl
        · exfalso
          obtain ⟨w0, pa⟩ := ((hm.alive_sync four).2.2.1 notTw).mpr hp
          exact probe ⟨paIss pa, Or.inl w0⟩

omit hrel hNB hDue hrun in
/-- `RowRecovery.recover_cover` of `c2` against `inc'`: the arrival and its reactions add no
timeout; the ACK stage keeps `recover` (SND.UNA does not go down, SND.MAX is kept) or sets it to
SND.MAX - 1 on entering loss recovery (`ack_cases`). -/
theorem ack_recoverCover (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.RecoverCover c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have hm2 : c2.send.max.val = c.send.max.val := congrArg UScalar.val smax
  have quiet : ∀ e ∈ Entry.received x m :: es, ∀ t, e ≠ .timerExpired t := fun e he t => by
    rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · exact (react e he).not_timer t
  have kept : c2.congestion.recover = c.congestion.recover →
      TcpLayerTopRowRecovery.RecoverCover c2 inc' := fun recover =>
    hrec.1.recover_cover.of_step_quiet (fun _ z h1 h2 h3 =>
      ⟨hst.four, by rw [← recover]; exact h1, Nat.le_trans unaLe h2, by omega⟩) hagreed
      (.received x m :: es) hlog quiet
  rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      hcong segment notSyn ackFlag with
    ⟨-, -, -, recover, -⟩ | ⟨-, -, -, recover, -⟩ | ⟨-, -, -, recover, -⟩ | ⟨-, -, -, recover, -⟩
  · exact kept recover
  · exact kept recover
  · exact TcpLayerTopRowRecovery.RecoverCover.of_recover (by omega)
  · exact TcpLayerTopRowRecovery.RecoverCover.of_recover (by omega)

omit hNB hDue hrun in
/-- `RowRecovery` of the row after the ACK stage against the new log. -/
theorem ack_recovery (k : TailKeep c2 c') (reduced : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    (rounds : TcpLayerTopRowRecovery.SpecRound c2 inc')
    (hfar : c.now = seq.FAR →
      (c.send.una.val < c.send.max.val ∨ c.retrans.first_handoff = .Deferred) →
      c.timers.retransmit = seq.FAR)
    {decoded : fictionet_proto_tcp.segment.Summary}
    (options : TcpSegmentRfc.Rep decoded arv.segment.options)
    (sackArg : (sack = decoded.sack ∧ sack_len = decoded.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ decoded.sack_len = 0#u8))) :
    RowRecovery c2 inc' := by
  obtain ⟨n, lim, orig, rto⟩ :=
    ack_syncs hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      k.cong segment notSyn ackFlag
  exact ⟨n, lim, orig, rto, ack_handoff hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag, ack_synResent henv hack  , ack_karnUnsampled hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_rtoEst hout k, ack_lastSend hst hrec henv hack x es hlog hes, ack_origin hrel hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment notSyn ackFlag, ack_sinceFar hrel hR hst hcs hm hrec henv hack hout hfar,
    ack_flightCover hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog segment ackFlag, ack_resent hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_dupIdle hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k.cong segment notSyn
      ackFlag, (ack_fastGate hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment
      ackFlag).1,
    ack_goBack hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment ackFlag,
    ack_goBackPending hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment ackFlag,
    ack_rxtHigh hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k.cong segment notSyn
      ackFlag,
    ack_lostFast hR hRows hslot hst hcs hm hrec henv hack x hx segment ackFlag, rounds,
    ack_r1 hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_iw_count hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag,
    ack_lt_credit hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn ackFlag
      options sackArg,
    ack_recoverCover hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k.cong segment
      notSyn ackFlag,
    ack_timer_start hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k segment notSyn
      ackFlag,
    ack_hold_start hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k reduced segment
      ackFlag⟩

omit hrel hNB hDue in
/-- The processed open row preserves the recovery rounds through the ACK and receive tail. -/
theorem go_spec_round {net : TcpProtoSpec.Network}
    (old : TcpLayerTopRowRecovery.SpecRound c inc)
    (segment : SegRel sg arv.segment)
    (flags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (verdict : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (action : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (bytesFit : sg.at.val + sg.text.val ≤ bytes.length)
    {ds : fictionet_proto_tcp.segment.Summary}
    (rep : TcpSegmentRfc.Rep ds arv.segment.options)
    (sackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ ds.sack_len = 0#u8))) :
    TcpLayerTopRowRecovery.SpecRound c' inc' := by
  obtain ⟨kept, _, four, _⟩ :=
    tail hRows hslot hst hm hrec henv hack hrun segment flags verdict action bytesFit
  have resend := tail_resend hRows hslot hst hm hrec henv hack hrun segment flags verdict action bytesFit
  have afterAck := ack_spec_round hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
    old kept.cong rep sackArg segment flags.2.1 flags.2.2
  exact TcpLayerTopRowRecovery.specRound_append_kept (es := []) afterAck (fun _ => four)
    (by rw [kept.cong]) (by rw [kept.cong]) (by rw [kept.send])
    (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [kept.cold]; simp) resend
    rfl (List.append_nil _).symm id id (fun _ impossible => nomatch impossible)

end Go
end TcpLayerTopOpenGoRowRecords
