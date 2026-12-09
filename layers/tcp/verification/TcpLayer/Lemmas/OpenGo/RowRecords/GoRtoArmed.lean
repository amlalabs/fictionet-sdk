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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.AckStage.FastGate
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.Closing.Host.GoTailTimeWait
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.Reads.ReadsFinAckOwedClose
import TcpLayer.Lemmas.OpenGo.RowRecords.AckIwCountNonadvancing
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Ack.Gate
import TcpLayer.Lemmas.Row.Recovery.Ack.SameAckSackEntryLog
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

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

namespace TcpLayerTopOpenGoRowRecords

section Go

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
  (hrel : TcpTopRel mem laws config key s l h)
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
  (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
  (hDue : DueInv mem laws s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords (runsLaw laws) c inc)
  (henv : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
  (hout : ProcOut mem laws config key s' cs l
    ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes

omit hrel hNB hDue hrun in
/-- **The ACK stage's arm** (proved from `ack_fast_partial`, `fast_established`,
`ack_limited_nonadv`, `nonadv_sack_synAcked`; the duplicate entry by
`duplicate_entry_iff_log`). The four outcomes of `accept_ack` (arrive.rs:1440) on an
open row, with the spec facts each arm lemma takes:

* (A) `advance_una_inner` (SND.UNA < SEG.ACK <= SND.MAX), no SACK entry after it:
  `recover` kept (`open_ack`, NewReno partial ACK, `finish_fast_recovery`), the
  stall restarts at the arrival; no episode opens (not Fast after it, once
  established), or a partial ACK inside an open episode.
* (D) no advance and no recovery entry (first / second duplicate, window update,
  old ACK): SND.UNA, `recover` kept; the stall restarts only under a zero window;
  Limited Transmit kept or grown (`duplicate`).
* (AE) advance, then `enter_sack_recovery` (arrive.rs:1479, guard
  `sub0(una, 1) < old.recover` fails, so `recover` < new SND.UNA): `recover` =
  SND.MAX - 1.
* (E) no advance, then the third duplicate (`duplicate`, `Resend::First`) or
  `enter_sack_recovery`: `recover` = SND.MAX - 1. -/
theorem ack_cases (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    (acksNew inc.agreed (proj (entries inc.log)) x = true ∧
      c.send.una.val < c2.send.una.val ∧ c2.send.una.val ≤ c.send.max.val ∧
      c2.congestion.recover = c.congestion.recover ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retry_since.val = x.t) ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retransmissions.val = 0) ∧
      ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
        (established inc.agreed inc.proto = true ∧
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true ∧
          c2.send.una.val ≤ c.congestion.recover.val))) ∨
    (acksNew inc.agreed (proj (entries inc.log)) x = false ∧
      entersFastRecovery inc.agreed (entries inc.log) x = false ∧
      c2.send.una = c.send.una ∧ c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
        c2.retrans.retry_since.val = x.t ∧ c2.retrans.retransmissions.val = 0) ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
        c2.retrans.retry_since = c.retrans.retry_since ∧
          c2.retrans.retransmissions = c.retrans.retransmissions) ∧
      (established inc'.agreed inc'.proto = true →
        established inc.agreed inc.proto = true ∨ limitedSent inc.agreed (entries inc.log) = 0) ∧
      (c.send_cold.limited_sent.val ≤ c2.send_cold.limited_sent.val ∨
        3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
        (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true) ∧
      ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨ (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∨
    (acksNew inc.agreed (proj (entries inc.log)) x = true ∧
      c.send.una.val < c2.send.una.val ∧ c2.send.una.val ≤ c.send.max.val ∧
      c2.congestion.recover.val + 1 = c.send.max.val ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retry_since.val = x.t) ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retransmissions.val = 0) ∧
      ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
        (∃ t y, Entry.lossDetected t y ∈ es) ∧ c.congestion.recover.val < c2.send.una.val)) ∨
    (acksNew inc.agreed (proj (entries inc.log)) x = false ∧
      (entersFastRecovery inc.agreed (entries inc.log) x = true ∨
        ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
          (∃ t y, Entry.lossDetected t y ∈ es) ∧
          c.congestion.recover.val < c.send.una.val)) ∧
      c2.send.una = c.send.una ∧ c2.congestion.recover.val + 1 = c.send.max.val ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
        c2.retrans.retry_since.val = x.t ∧ c2.retrans.retransmissions.val = 0) ∧
      ((x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
        c2.retrans.retry_since = c.retrans.retry_since ∧
          c2.retrans.retransmissions = c.retrans.retransmissions)) := by
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have time : x.t = c.now.val := by rw [hx]; rfl
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨logUna, _, _, _, max, _, ack, lifted, una, lo, high, newLog, sameWire, stall, row, cong,
    stage⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws)
      henv hm sent decoded processed isAck hack
  have shift (acked : c.send.iss.val < c.send.una.val) :
      sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
    TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR henv.state
      (by rw [hcs]; simp) hm acked henv.una_le_max
  obtain ⟨advancing, nonadvancing⟩ := TcpLayerTopDataGeneralGoAckSndRow.ackStall_matches_log
    (bufLaw laws) (runsLaw laws) henv hm sent shift decoded noSyn isAck processed
    time m hack newLog una max high stall
  have recoveryCases :
      (acksNew inc.agreed inc.proto x = true ∧
        c2.congestion.recover = c.congestion.recover ∧
        ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
          (established inc.agreed inc.proto = true ∧
            (lossEpisode inc.agreed (entries inc.log)).1.isSome = true ∧
            c2.send.una.val ≤ c.congestion.recover.val))) ∨
      (acksNew inc.agreed inc.proto x = false ∧
        entersFastRecovery inc.agreed (entries inc.log) x = false ∧
        c2.congestion.recover = c.congestion.recover ∧
        c2.congestion.recovery = c.congestion.recovery ∧
        (established inc'.agreed inc'.proto = true →
          established inc.agreed inc.proto = true ∨ limitedSent inc.agreed (entries inc.log) = 0) ∧
        (c.send_cold.limited_sent.val ≤ c2.send_cold.limited_sent.val ∨
          3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
          (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true) ∧
        ((established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∨
      (acksNew inc.agreed inc.proto x = true ∧
        c2.congestion.recover.val + 1 = c.send.max.val ∧
        (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
        (∃ t y, Entry.lossDetected t y ∈ es) ∧ c.congestion.recover.val < c2.send.una.val) ∨
      (acksNew inc.agreed inc.proto x = false ∧
        (entersFastRecovery inc.agreed (entries inc.log) x = true ∨
          ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
            (∃ t y, Entry.lossDetected t y ∈ es) ∧ c.congestion.recover.val < c.send.una.val)) ∧
        c2.congestion.recover.val + 1 = c.send.max.val) := by
    by_cases duplicate : TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack
    · have source := duplicate.1
      simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
        decide_eq_true_eq] at source
      have same : ack = c.send.una := source.1.1.1.1
      have quiet : ¬ c.send.una.val < ack.val := by rw [same]; exact Nat.lt_irrefl _
      have positive : 0 < c.send.una.val := by
        have cycle := henv.iss_lo
        have ordered := henv.iss_le_una
        have limit : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
        omega
      have actual := TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
        (bufLaw laws) (runsLaw laws) henv hm hst.four hrec.1 sent decoded
        processed isAck noSyn sameWire
      rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
        _ _ _ _ stage quiet positive with ⟨_, _, point⟩ | ⟨none, _⟩
      · exact Or.inr (Or.inr (Or.inr ⟨newLog.trans (decide_eq_false quiet),
          Or.inl (actual.mp duplicate), by rw [cong]; exact point⟩))
      · exact (none duplicate).elim
    · have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
      have hagreed := go_agreed henv hout
      have actual := TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
        (bufLaw laws) (runsLaw laws) henv hm hst.four hrec.1 sent decoded
        processed isAck noSyn sameWire
      have noEntry : entersFastRecovery inc.agreed (entries inc.log) x = false := by
        cases h : entersFastRecovery inc.agreed (entries inc.log) x
        · rfl
        · exact absurd (actual.mpr h) duplicate
      have estEq : established inc'.agreed inc'.proto =
          (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
        show established inc'.agreed (proj (entries inc'.log)) = _
        rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
            (entries inc.log ++ [Entry.received x m]) ++ es by simp,
          established_append_reaction _ _ _ react, TcpLayerTopDataRfc.proj_append]
        exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
          sent noSyn isAck processed
      obtain ⟨l', nm', hm'⟩ := go_matched hout
      have four' := go_four hout
      obtain ⟨net, records⟩ := congestionRecords_of_hostReads (inc := inc) hR hm.in_names (by rw [hcs]; simp)
      by_cases adv : c.send.una.val < ack.val
      · have newAck : acksNew inc.agreed inc.proto x = true := newLog.trans (decide_eq_true adv)
        have estAfter : established inc'.agreed inc'.proto = true := by
          rw [estEq, newAck, Bool.or_true]
        have una2 : c2.send.una = ack := by simpa only [adv, ↓reduceIte] using una
        obtain ⟨prepared, acked, selected, facts⟩ := stage
        have advance := facts.advancing
        have outcome := facts.sack_outcome
        have ackedUna := facts.acked_una
        have ackedMax := facts.acked_max
        have congestion := facts.row_congestion
        obtain ⟨_, ackedRecover, _⟩ := advance adv
        have ackedUna' : acked.send.una = ack := by simpa only [adv, ↓reduceIte] using ackedUna
        rcases outcome with same | entryFacts
        · have recover : c2.congestion.recover = c.congestion.recover := by
            rw [cong, congestion, same]
            exact ackedRecover
          refine Or.inl ⟨newAck, recover, ?_⟩
          by_cases f : c2.congestion.recovery = .Fast
          · obtain ⟨cf, le⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack (by rw [una2]; exact adv) recover f
            have est := fast_established hRows hslot hst hm hrec henv cf
            obtain ⟨_, _, _, _, _, fastIff, inRec, _⟩ := hm.cong_sync hst.four est
            exact Or.inr ⟨est, (fastIff.mp cf).elim inRec id, le⟩
          · exact Or.inl (fun _ => f)
        · have guard := entryFacts.recovery.guard
          have fast := entryFacts.recovery.fast
          have boundary := entryFacts.recovery.boundary
          have c2fast : c2.congestion.recovery = .Fast := by
            rw [cong, congestion]
            exact fast
          have covered : c.congestion.recover.val + 1 ≤ ack.val := by
            rw [ackedRecover, ackedUna'] at guard
            omega
          have received :
              (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none := by
            by_cases est : established inc.agreed inc.proto = true
            · exact TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_none_after_ack_cover henv hm
                hst.four est newAck (by rw [logUna, una2]) covered high
            · exact TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_fst_snoc_received_none _ _ _ _
                (TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records
                  (Bool.eq_false_iff.mpr est) hm.no_pending_obl)
          refine Or.inr (Or.inr (Or.inl ⟨newAck, ?_, received, ?_, ?_⟩))
          · rw [cong, congestion, boundary, ackedMax]
          · exact lossDetected_of_fast_after_receive hm' four' estAfter
              (by rw [hcong]; exact c2fast) hagreed hlog received
          · rw [una2]
            omega
      · have oldAck : acksNew inc.agreed inc.proto x = false := newLog.trans (decide_eq_false adv)
        have positive : 0 < c.send.una.val := by
          have cycle := henv.iss_lo
          have ordered := henv.iss_le_una
          have limit : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
          omega
        have una2 : c2.send.una = c.send.una := by simpa only [adv, ↓reduceIte] using una
        rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery
            _ _ _ _ stage adv positive with
          ⟨dup, _⟩ | ⟨_, ⟨recoverKept, recoveryKept⟩ | ⟨_, idle, recLt, _, fast, point⟩⟩
        · exact absurd dup duplicate
        · have recover : c2.congestion.recover = c.congestion.recover := by
            rw [cong]
            exact recoverKept
          have recovery : c2.congestion.recovery = c.congestion.recovery := by
            rw [cong]
            exact recoveryKept
          refine Or.inr (Or.inl ⟨oldAck, noEntry, recover, recovery, ?_,
            Or.inl (ack_limited_nonadv hRows hslot hst hm hrec henv hack lifted lo (Nat.le_of_not_lt adv) duplicate recovery), ?_⟩)
          · intro e'
            left
            rw [estEq, oldAck, Bool.or_false] at e'
            exact e'
          · by_cases e' : established inc'.agreed inc'.proto = true
            · by_cases f : c2.congestion.recovery = .Fast
              · have cf : c.congestion.recovery = .Fast := by
                  rw [← recovery]
                  exact f
                have est : established inc.agreed inc.proto = true := by
                  rw [estEq, oldAck, Bool.or_false] at e'
                  exact e'
                obtain ⟨_, _, _, _, _, fastIff, inRec, _⟩ := hm.cong_sync hst.four est
                exact Or.inr ((fastIff.mp cf).elim inRec id)
              · exact Or.inl (fun _ => f)
            · exact Or.inl (fun h => absurd h e')
        · have c2fast : c2.congestion.recovery = .Fast := by
            rw [cong]
            exact fast
          have synAcked := nonadv_sack_synAcked hRows hslot hst hm hrec henv hack una2 idle c2fast
          have est : established inc.agreed inc.proto = true := by
            have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le synAcked henv.una_le_max)).2.2.2.1
            unfold established
            rw [henv.peer_syn, hs, decide_eq_true synAcked]
            rfl
          have estAfter : established inc'.agreed inc'.proto = true := by
            rw [estEq, est, Bool.true_or]
          obtain ⟨received, lost⟩ := same_ack_sack_entry_log hm hst.four records hm' four' estAfter
            idle (by rw [hcong]; exact c2fast) oldAck hagreed hlog
          exact Or.inr (Or.inr (Or.inr ⟨oldAck, Or.inr ⟨received, lost, recLt⟩, by
            rw [cong]
            exact point⟩))
  rcases recoveryCases with ⟨newAck, recover, loss⟩ |
    ⟨oldAck, noEntry, recover, recovery, est, limited, loss⟩ | ⟨newAck, recover, loss⟩ |
    ⟨oldAck, entry, recover⟩
  · obtain ⟨adv, bound, since, count⟩ := advancing newAck
    exact Or.inl ⟨newAck, adv, bound, recover, since, count, loss⟩
  · obtain ⟨kept, zero, nonzero⟩ := nonadvancing oldAck
    exact Or.inr (Or.inl ⟨oldAck, noEntry, kept, recover, recovery, zero, nonzero, est, limited, loss⟩)
  · obtain ⟨adv, bound, since, count⟩ := advancing newAck
    exact Or.inr (Or.inr (Or.inl ⟨newAck, adv, bound, recover, since, count, loss⟩))
  · obtain ⟨kept, zero, nonzero⟩ := nonadvancing oldAck
    exact Or.inr (Or.inr (Or.inr ⟨oldAck, entry, kept, recover, zero, nonzero⟩))

/-! ### The receive tail -/

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- **The receive tail, by the row's state.** CLOSE-WAIT, CLOSING, LAST-ACK rows
have taken the peer's FIN (`recv_fin_state`, `closing_recv_fin`,
`lastAck_recv_fin`). ESTABLISHED, FIN-WAIT-1/2 rows have not (`est_recv_fin`,
`recv_fin_state`, `finWait2_recv_fin`); the ACK stage leaves one of them
(`ack_go_facts`) and the tail is `OpenTailOut` (`openTailOut`, with or without
the peer's FIN held beyond RCV.NXT). The segment is past the
first check (`goVerdict_of`). -/
theorem tail_out
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ((c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) ∧ c.recv.fin = true) ∨
    ((c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧ c.recv.fin = false ∧
      TcpLayerTopOpenGoTail.OpenTailOut mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c c2 c' sg bytes ce arv.segment) := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  by_cases hcl : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck
  · have hrfin : c.recv.fin = true := by
      rcases hcl with e | e | e
      · exact hrec.2.1.recv_fin_state.1 e
      · exact TcpLayerTopCloseArriveClosingHost.closing_recv_fin hm e
      · exact TcpLayerTopCloseArriveClosingGoStep.lastAck_recv_fin hm e
    exact Or.inl ⟨hcl, hrfin⟩
  · have hop : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
      rcases henv.state with e | e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd (Or.inl e) hcl
      · exact absurd (Or.inr (Or.inl e)) hcl
      · exact absurd (Or.inr (Or.inr e)) hcl
    have hrfin : c.recv.fin = false := by
      rcases hop with e | e | e
      · exact hRows.est_recv_fin at_ c hslot e
      · exact hrec.2.1.recv_fin_state.2 e
      · exact TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin hm e
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e2 | ⟨-, e2⟩ | ⟨e1, -⟩
      · rw [e2]; exact hop
      · exact Or.inr (Or.inr e2)
      · exfalso; rcases hop with e | e | e <;> rw [e] at e1 <;> cases e1
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected hst.four).next_le_edge
    have edgeLimit := (hwf.connected hst.four).edge_lt_limit
    have hroom := (hwf.connected hst.four).window_storage
    have hedge : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le edgeLimit (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hst.four)
    refine Or.inr ⟨h2st', hrfin, ?_⟩
    exact TcpLayerTopOpenGoTail.openTailOut (bufLaw laws) (runsLaw laws) henv hwf.recv_ring
      hwf.early_runs hroom hle hedge hnot hseg hflags.1 hflags.2.1 hflags.2.2 gv hrfin
      hbytes hack hrun h2st'

omit hrel hNB hDue hrun in
/-- Karn's clause after the ACK stage (`karnUnsampled_frame`, `ack_karn`): the marker
is the old one while active, SND.UNA does not go down, SND.MAX and the agreement are
kept, and the arrival and its reactions are no sends. -/
theorem ack_karnUnsampled (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    KarnUnsampled c2 inc' := by
  have hagreed := go_agreed henv hout
  have nosend : ∀ e ∈ Entry.received x m :: es, ∀ z n, e ≠ .sent z n := by
    intro e he z n
    rcases List.mem_cons.mp he with rfl | he
    · intro h; cases h
    · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        intro h <;> cases h
  obtain ⟨-, -, -, hag2, -, -, -, smax, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have stamps : c2.agreed.stamps = c.agreed.stamps := by rw [hag2]
  obtain ⟨karnKeep, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have old := hrec.1.karn_unsampled
  by_cases act : c.karn.active = true
  · by_cases act2 : c2.karn.active = true
    · exact karnUnsampled_frame old (fun _ => hst.four) stamps (fun _ => karnKeep act2) unaLe
        (Nat.le_of_eq (by rw [smax])) hagreed hlog nosend
    · intro f off
      have off' : c'.agreed.stamps = .Off := by rw [k.agreed]; exact off
      have cleared : c'.karn.active = false := by rw [k.karn]; simpa using act2
      have cleared2 : c2.karn.active = false := by simpa using act2
      have offc : c.agreed.stamps = .Off := stamps.symm.trans off
      obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
      obtain ⟨_, _, _, _, _, _, ack, lifted, una, -, hi, -⟩ :=
        TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
          henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
          (by rw [hx]; exact ackFlag) hack
      have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := henv.flight_le
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      have unaLimit : c.send.una.val < seq.LIMIT.val :=
        Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
      have issLimit : c.send.iss.val < seq.LIMIT.val :=
        Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
      by_cases adv : c.send.una.val < ack.val
      · -- an ACK of new data clears the marker only past the timed segment's end
        have kept : TcpLayerTopCloseArriveAckSyncSpec.AckKarnKept c c2 ack := by
          by_cases acked : c.send.iss.val < c.send.una.val
          · exact TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
              (bufLaw laws) (runsLaw laws) c sg sack sack_len ack henv.cold henv.send_buf henv.flight.planning
              henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
              (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
              henv.rtt_valid henv.rtt_bounded width c2 henv.state acked adv hi lifted hack
          · have edge : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
              have := henv.iss_le_una
              omega)
            have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
            obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq
              (by have := henv.next_lim; rw [limit] at this; omega))
            exact TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
              (bufLaw laws) (runsLaw laws) c sg sack sack_len ack pos henv.send_buf henv.flight.planning
              henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
              (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
              henv.rtt_valid henv.rtt_bounded width c2 henv.state edge adv hi lifted hpos hack
        have cov : c.karn.seq.val ≤ ack.val := by
          by_contra hlt
          have still := kept offc act (by omega)
          rw [cleared2] at still
          cases still
        have una2 : c2.send.una = ack := by simpa only [adv, ↓reduceIte] using una
        have una' : c'.send.una = ack := by rw [k.send]; exact una2
        obtain ⟨e, he, hsettled⟩ := hout.karn_settle off' cleared act
          (by rw [una']; exact adv) (by rw [una']; exact cov) es (by rw [← hx]; exact hlog)
        refine karnUnsampled_of_settle (row' := c2) (inc := inc) (es := .received x m :: es) hlog
          nosend ⟨e, List.mem_cons_of_mem _ he, ?_⟩ f off
        rcases hsettled with ⟨t, r, rfl⟩ | ⟨t, y, rfl⟩
        · exact Or.inl ⟨t, r, rfl⟩
        · exact Or.inr (Or.inl ⟨t, y, rfl⟩)
      · -- an ACK of nothing new clears the marker only entering fast recovery
        obtain ⟨step, final, run, clr⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_nonadvancing_karn_cleared _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted
            (TcpEffect.inside_of_go _ _ _ _ hack lifted) henv.state
            henv.cold henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una
            henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
            henv.cong henv.rtt_valid henv.rtt_bounded width adv
        rw [hack] at run
        obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
        obtain ⟨fast2, notFast, synAcked⟩ := clr cleared2 act
        have estOld : established inc.agreed inc.proto = true := by
          have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le synAcked henv.una_le_max)).2.2.2.1
          unfold established
          rw [henv.peer_syn, hs, decide_eq_true synAcked]
          rfl
        obtain ⟨_, _, _, _, _, fastSync, -, _⟩ := hm.cong_sync hst.four estOld
        have noEp0 : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
          | none => rfl
          | some v => exact absurd (fastSync.mpr (Or.inr (by rw [h]; rfl))) notFast
        have noEp : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none :=
          lossEpisode_none_append _ _ _ noEp0 (by
            intro e he t y h
            rw [List.mem_singleton] at he
            subst he
            cases h)
        have estNew : established inc'.agreed inc'.proto = true := by
          change established inc'.agreed (proj (entries inc'.log)) = true
          rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
            (entries inc.log ++ [Entry.received x m]) ++ es by simp]
          apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ hes
          rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
          change established inc.agreed (inc.proto ++ [Event.received x]) = true
          have est0 := estOld
          have hps := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
            (by rw [hx]; exact notSyn)).1
          unfold established at est0 ⊢
          rw [hps]
          simp only [Bool.and_eq_true] at est0 ⊢
          exact ⟨est0.1, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ est0.2⟩
        obtain ⟨l', nm', hm'⟩ := go_matched hout
        obtain ⟨t, y, hmem⟩ := TcpLayerTopRowRecoveryAck.lossDetected_of_fast_after_receive hm'
          (go_four hout) estNew (by rw [k.cong]; exact fast2) hagreed hlog noEp
        exact karnUnsampled_of_settle (row' := c2) (inc := inc) (es := .received x m :: es) hlog
          nosend ⟨_, List.mem_cons_of_mem _ hmem, Or.inr (Or.inl ⟨t, y, rfl⟩)⟩ f off
  · exact karnUnsampled_of_old_idle old (fun _ => hst.four) stamps
      (fun _ _ => by simpa using act) hagreed hlog nosend

omit hrel hR hRows hNB hDue hslot hst hcs hm hrun x hx es hlog hes in
/-- The retransmission timer armed with data outstanding: the ACK stage arms or
keeps it (`ack_rtoArmed`), the tail keeps it outside TIME-WAIT (`tail`); a
TIME-WAIT row has nothing outstanding (`tw_una_max` of the final row). -/
theorem go_rtoArmed (k : TailKeep c2 c') (four2 : HasFourTuple c2.state)
    (htmr : c'.state ≠ .TimeWait →
      c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait)
    (gk : TcpLayerTopOpenGoReads.GoKeeps c c') : RtoArmed c' := by
  intro _ hold lt
  by_cases tw : c'.state = .TimeWait
  · obtain ⟨l', nm', hm'⟩ := go_matched hout
    have hum := hm'.tw_una_max tw
    rw [hum] at lt
    exact absurd lt (Nat.lt_irrefl _)
  · obtain ⟨rt, h2tw⟩ := htmr tw
    have r2 := TcpLayerTopOpenGoReads.ack_rtoArmed (bufLaw laws) (runsLaw laws) henv hack h2tw
      hrec.2.1.rto_armed
    obtain ⟨-, -, hnow2, -⟩ := TcpLayerTopOpenGoReads.ack_keeps (bufLaw laws) (runsLaw laws) henv hack
    exact TcpLayerTopRowReads.rtoDisj_of_same rt (congrArg (·.rto) k.rtt)
      (Nat.le_of_eq (by rw [gk.now, hnow2]))
      (r2 four2 (by rw [← k.hold]; exact hold) (by rw [← k.send]; exact lt))

omit hrel hNB hDue hrun in
/-- `RowRecovery.dup_idle` of `c2` against `inc'`: an ACK of new data restarts the spec's count;
any other ACK keeps SND.UNA and SND.MAX (`DupIdle.received`). -/
theorem ack_dupIdle (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.DupIdle c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have four' : HasFourTuple c2.state → HasFourTuple c.state := fun _ => hst.four
  have hagreed := go_agreed henv hout
  obtain ⟨_, hu, hnxt, _, _, _⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  refine TcpLayerTopRowRecovery.DupIdle.received hrec.1.dup_idle four' hu hnxt (fun hno => ?_)
    hagreed hlog react
  rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      hcong segment notSyn ackFlag with
    ⟨hack1, _⟩ | ⟨_, _, una, _⟩ | ⟨hack1, _⟩ | ⟨_, _, una, _⟩
  · rw [hack1] at hno; cases hno
  · exact ⟨una, smax⟩
  · rw [hack1] at hno; cases hno
  · exact ⟨una, smax⟩

omit hrel hNB hDue hrun in
/-- **`RowRecovery.fast_gate` of the row after the ACK stage** (`AckSackStage.gate`): the row
clauses carry across the stage; a partial-ACK flag after it is the old one on an ACK of nothing
new, or this ACK of new data at or below `recover`, which keeps the episode open
(`hopen_of_partial`) and is the `SeenAck` itself. -/
theorem ack_fastGate (segment : SegRel sg arv.segment)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.FastGate c2 inc' ∧
    (c.send.una.val < c2.send.una.val → c2.send_cold.limited_credit = 0#u8) ∧
    (c.send.una.val < c2.send.una.val → c2.send.una.val = c.send.iss.val + 1 →
      c2.congestion.recovery ≠ .Fast →
      TcpLayerTopAckStageGate.iwBit c2 = conn.COLD_IW.val) := by
  have react : ∀ e ∈ es, TcpLayerTopRowRecovery.Reaction e :=
    fun e he => TcpLayerTopRowRecovery.reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  obtain ⟨-, -, -, agreed2, -, -, -, max2, states⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have four : HasFourTuple c.state := hst.four
  have notSynSent : c.state ≠ .SynSent := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨oldN, oldS, oldL, oldF⟩ := hrec.1.fast_gate four
  have oldRow : TcpLayerTopAckStageFastGate.GateRow c := {
    recover_end := oldN, limited := oldL, fast := fun f => by
      obtain ⟨next, credit, budget, lost, first, -⟩ := oldF f
      exact {
        next_eq := next, credit_zero := credit, budget_positive := budget,
        lost_budget := lost, first_budget := first } }
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by rewrite [seq.CYCLE_eq]; decide
    omega
  have rowMax : r.send.max = c.send.max := by rw [← max2, go.send]
  have advFast : c.send.una.val < ack.val → r.congestion.recovery = .Fast →
      r.congestion.recover = c.congestion.recover →
      c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val := by
    intro adv fast recover
    have una2' : c2.send.una = ack := by simp only [una2, adv, ↓reduceIte]
    have adv2 : c.send.una.val < c2.send.una.val := by rw [una2']; exact adv
    obtain ⟨f, le⟩ := ack_fast_partial hR hRows hslot hst hcs hm hrec henv hack adv2
      (by rw [go.congestion]; exact recover) (by rw [go.congestion]; exact fast)
    exact ⟨f, by rw [← una2']; exact le⟩
  obtain ⟨rowGate, gSeen, gCredit, gInitial⟩ :=
    TcpLayerTopAckStageFastGate.AckSackStage.gate _ _ _ _ stage oldRow unaPos henv.una_le_max hi
      henv.cong.1 rowMax advFast
  have advances (adv : c.send.una.val < c2.send.una.val) : c.send.una.val < ack.val := by
    by_contra hn
    rw [una2, ite_eq_right hn] at adv
    exact (Nat.lt_irrefl _ adv).elim
  suffices result : TcpLayerTopRowRecovery.FastGate c2 inc' by
    refine ⟨result, fun adv => ?_, fun adv initial notFast => ?_⟩
    · rw [go.send_cold]; exact gCredit (advances adv)
    · have step := advances adv
      rw [una2, ite_eq_left step] at initial
      have notFast' : r.congestion.recovery ≠ .Fast := by rw [← go.congestion]; exact notFast
      change c2.cold_mask.val &&& conn.COLD_IW.val = conn.COLD_IW.val
      rw [go.mask]
      exact gInitial step initial notFast'
  -- the repair mode is kept by the stage (`AckSackStage`'s last clause)
  have repair2 : c2.congestion.repair = c.congestion.repair := by
    obtain ⟨_, _, _, facts⟩ := stage
    rw [go.congestion]; exact facts.row_repair
  intro _
  refine ⟨fun ne => ?_, fun _ sackOn => ?_, fun hc => ?_, fun fast => ?_⟩
  · rw [go.send] at ne ⊢; rw [go.congestion]; exact rowGate.recover_end ne
  · rw [repair2]
    exact oldS notSynSent (by rw [← agreed2]; exact sackOn)
  · have e : (c2.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (r.cold_mask.val &&& conn.COLD_LIMITED.val) := by rw [go.mask]
    rw [e]
    exact rowGate.limited (by rw [← go.send_cold]; exact hc)
  · rw [go.congestion] at fast
    have recovery := rowGate.fast fast
    refine ⟨by rw [go.send]; exact recovery.next_eq,
      by rw [go.send_cold]; exact recovery.credit_zero, by rw [go.send_cold]; exact recovery.budget_positive,
      fun l => by rw [go.send_cold]; exact recovery.lost_budget (by rw [← go.resend]; exact l),
      fun l => by rw [go.send_cold, go.congestion]; exact recovery.first_budget (by rw [← go.resend]; exact l),
      fun seen _ => ?_⟩
    obtain ⟨bFast, origin⟩ := gSeen fast (by rw [← go.send_cold]; exact seen)
    have hest := fast_established hRows hslot hst hm hrec henv bFast
    obtain ⟨_, _, _, _, _, fastEq, recordedRecovery, -⟩ := hm.cong_sync four hest
    have hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
      rcases fastEq.mp bFast with recovering | episode
      · exact recordedRecovery recovering
      · exact episode
    obtain ⟨_, _, _, _, _, _, ack', lifted', _, _, _, acksEq, -⟩ :=
      TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
        henv hm (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
        (by rw [hx]; exact segment) (by rw [hx]; rfl) (by rw [hx]; exact ackFlag) hack
    have eqa : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)
    rw [eqa] at acksEq
    rw [hagreed, hlog]
    rcases origin with ⟨oldSeen, nadv⟩ | ⟨adv, notOver⟩
    · have old := (oldF bFast).2.2.2.2.2 oldSeen hest
      have noNew : acksNew inc.agreed (proj (entries inc.log)) x = false := by
        change acksNew inc.agreed inc.proto x = false
        rw [acksEq]; exact decide_eq_false nadv
      have h1 : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1.isSome = true := by
        rw [TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m noNew]; exact hep
      exact TcpLayerTopRowRecoveryAckGate.SeenAck.received_open old react hep h1
    · have newAck : acksNew inc.agreed (proj (entries inc.log)) x = true := by
        change acksNew inc.agreed inc.proto x = true
        rw [acksEq]; exact decide_eq_true adv
      obtain ⟨hu', -⟩ := ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
      have una2' : c2.send.una = ack := by simp only [una2, adv, ↓reduceIte]
      have h1 := TcpLayerTopRowRecoveryAck.hopen_of_partial (row' := c2) (m := m) hm four hest hep
        hu' (by rw [una2']; exact Nat.le_of_lt adv) (by rw [una2']; exact notOver) henv.flight_le
      exact TcpLayerTopRowRecoveryAckGate.SeenAck.of_ack _ _ _ x m react newAck hep h1

omit hrel hNB hDue hrun in
theorem ack_iw_count (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) : TcpLayerTopRowIwCount.IwCount c2 inc' := by
  by_cases same : c2.send.una = c.send.una
  · exact ack_iw_count_nonadvancing hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes k
      segment notSyn ackFlag same
  intro four ntw establishedAfter noData _ queued
  have history := (ack_initial_history hR hRows hslot hst hcs hm henv hack hout
    x hx es hlog hes segment notSyn ackFlag).1 establishedAfter noData
  have beforeSyn : c.send.una = c.send.iss := by
    apply UScalar.eq_of_val_eq
    have le := henv.iss_le_una
    by_contra different
    have acked : c.send.iss.val < c.send.una.val := by omega
    have sent := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
    have live : established inc.agreed inc.proto = true := by
      unfold established
      rw [henv.peer_syn, sent, decide_eq_true acked]
      rfl
    exact same (history.mp live)
  have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 beforeSyn with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact Or.inl e
    · exact Or.inr e
  have fin : c.send.fin ≠ .None := hm.fin_in_closing (by
    rcases closeRow with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e)))
  have length : c.send_buffer.len = 0#usize := by
    rcases closeRow with e | e
    · exact hm.syn_unacked_no_text hst.four beforeSyn e
    · exact hrec.2.1.closing_no_text e beforeSyn
  have lengthAfter := (TcpLayerTopOpenGoReads.ack_buffer_frame (bufLaw laws) (runsLaw laws) henv hack).1
  rw [length] at lengthAfter
  obtain ⟨_, _, _, _, _, _, iss, max, _⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨ack, _, _, within, _, _, _, una, _, _⟩ := ack_stage henv hack
  have upper : c2.send.una.val ≤ c.send.max.val := by
    rw [una]
    split
    · exact within
    · exact henv.una_le_max
  have synSent : c.send.iss.val < c.send.max.val := by
    by_contra! le
    apply same
    apply UScalar.eq_of_val_eq
    have old := congrArg UScalar.val beforeSyn
    have bound := henv.una_le_max
    have after : c.send.una.val ≤ c2.send.una.val := by
      rw [una]
      split
      · omega
      · exact Nat.le_refl _
    omega
  exfalso
  rcases queued with none | unsent
  · exact fin ((ack_fin henv hack).symm.trans none)
  · unfold textStart at unsent
    rw [iss, max] at unsent
    have empty : c2.send_buffer.len.val = 0 := Nat.le_zero.mp lengthAfter
    omega

end Go
end TcpLayerTopOpenGoRowRecords
