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
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.AckStage.Retx
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Far
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.OpenGo.RowRecords.GoRtoArmed
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Round.Arrive
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Ack.SameAckSackEntryLog
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.OpenGo.Reads.AckTimer
import TcpLayer.Lemmas.OpenGo.RowRecords.AckHandoff
import TcpLayer.Lemmas.OpenGo.RowRecords.AckHoldStep
import TcpLayer.Lemmas.OpenGo.RowRecords.SamplesFirst
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Row.Recovery.Base.TimerStart

/-! # The start of the retransmission timer after the ACK stage of an open row

An ACK of new data starts the timer of what stays in flight (RFC 6298 section 5.3). An ACK of nothing
new keeps it, unless it closes the window with a segment put off, or its ECN-Echo comes at a
congestion window of one segment (RFC 3168 section 6.1.2). -/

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
open TcpLayerTopRowRecoveryAck TcpLayerTopOpenGoFacts TcpLayerTimerStart
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

/-- The samples of the log after the step. -/
theorem go_samples {x : Rx}
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
      x m rest inc' urg) :
    RttSamplesOk inc'.agreed (entries inc'.log) := by
  obtain ⟨_, -, -, trace⟩ := go_inc_ok hout
  obtain ⟨-, -, -, -, -, -, -, -, samples, -⟩ := id trace
  exact samples

variable
  (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
  (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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

omit hrel hNB hDue hrun in
/-- **`TimerStart` after the ACK stage.** -/
theorem ack_timer_start (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) : TimerStart c2 inc' := by
  by_cases timeWait : c2.state = .TimeWait
  · exact ⟨fun f => absurd timeWait f.2, fun f => absurd timeWait f.2, fun f => absurd timeWait f.2⟩
  have four := hst.four
  have hagreed := go_agreed henv hout
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have time : x.t = c.now.val := by rw [hx]; rfl
  have old := hrec.1.timer_start
  have origin := hrec.1.deferred_origin four
  have timed := timed_of_open hst henv
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, -, high, newLog, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm sent decoded processed isAck hack
  obtain ⟨-, -, -, -, -, -, -, smax, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  -- a deadline set by the arrival
  have rto : (c2.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc'.agreed (entries inc'.log) := by
    obtain ⟨_, _, matched⟩ := go_matched hout
    rw [← k.rtt]
    exact (matched.rto_sync (go_four hout)).2.2
  have samples := go_samples hout
  rw [hlog] at samples
  have sets {P : List (Entry Msg) → Entry Msg → Prop} (is_ : P (entries inc.log) (.received x m))
      {deadline : Nat} (bound : deadline ≤ c.now.val + c2.rtt.rto.val) : TimerFrom inc' P deadline :=
    TimerFrom.set hlog is_ (by rw [show (Entry.received x m : Entry Msg).time = x.t from rfl, time])
      (rtoAfter_arrival samples hes) (no_sample_after_loss samples hes) (.inl ⟨x, m, rfl⟩) rto bound
  have noSample : ∀ e ∈ (.received x m :: es).takeWhile Entry.isReaction, e.isRtt = false := by
    simp [List.takeWhile, Entry.isReaction]
  have noExpiry : ∀ e ∈ Entry.received x m :: es, ∀ t, e ≠ .timerExpired t :=
    List.forall_mem_cons.mpr ⟨fun _ => nofun, fun e there _ => by
      rcases hes e there with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> nofun⟩
  by_cases adv : c.send.una.val < ack.val
  · -- an ACK of new data: what is in flight after it was in flight before, so nothing was put off
    have une2 : c2.send.una = ack := by rw [una]; simp [adv]
    have none0 : c2.retrans.first_handoff = .None := by
      rw [handoff]
      exact origin.flight_no_handoff (Nat.lt_of_lt_of_le adv high)
    have new : acksNew inc.agreed (proj (entries inc.log)) x = true :=
      newLog.trans (decide_eq_true adv)
    refine ⟨fun _ waits => ?_, fun _ d => (nomatch none0.symm.trans d), fun _ _ counted => ?_⟩
    have part : ack.val < c.send.max.val := by
      rcases waits with lt | d
      · rw [une2, smax] at lt; exact lt
      · exact nomatch none0.symm.trans d
    have timer := ((TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws)
      (fun _ => henv.cold) henv.send_buf henv.flight.planning.bounds henv.sacked henv.iss_lo
      henv.max_lim henv.cong henv.rtt_valid henv.rtt_bounded henv.flight_le henv.next_lim
      henv.send_shift timed.2 henv.iss_le_una hack lifted adv high).2.2.2.2.2.2.2.1 timeWait).1 part
    rcases TcpEffect.holdEndFrom_cases c.ecn
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c2)) with own | ⟨held, older⟩
    · refine sets ?_ (by rw [timer, own]; exact deadline_le c.now c2)
      unfold startsUna
      rw [hagreed]
      exact Or.inl new
    · have goesOn := (hrec.1.hold_start.held timed held).append (es := .received x m :: es)
        (List.forall_mem_cons.mpr ⟨rfl, fun e there => by
          rcases hes e there with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl⟩) noSample
      unfold TimerFrom startsUna
      rw [hagreed, hlog, timer, older]
      exact goesOn.starts _
    -- no timeout of the new first segment is counted
    rw [hagreed, hlog, une2] at counted
    have position := (hrec.1.retrans_origin_sync four (adv.trans_le high)).1
    exact absurd (retransmissionTimeouts_of_no_position _ _ _ fun same =>
        TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt adv (by have := henv.flight_le; omega)
          (Option.some.inj (position.symm.trans same)))
      (counted.trans_le (retransmissionTimeouts_append_le _ _ _ _ noExpiry)).ne'
  · -- an ACK of nothing new: a deadline of the old row stands
    have old_ : acksNew inc.agreed (proj (entries inc.log)) x = false := newLog.trans (decide_eq_false adv)
    have keeps {P : List (Entry Msg) → Entry Msg → Prop} {deadline deadline' : Nat}
        (from_ : TimerFrom inc P deadline) (same : deadline' = deadline) : TimerFrom inc' P deadline' := by
      unfold TimerFrom
      rw [hagreed, hlog, same]
      exact StartedBy.append from_ (le_refl _) noSample (.arrival old_ fun _ _ there => by
        rcases hes _ there with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e)
    have une2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
    obtain ⟨rtt, quiet, reacts⟩ :=
      TcpLayerTopOpenGoReads.ack_same_una_timer (bufLaw laws) (runsLaw laws) henv hack timeWait lifted adv
    have rtt2 : c2.rtt.rto.val = c.rtt.rto.val := by rw [rtt]
    have hz : ((x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true ∧
          c2.retrans.retry_since.val = x.t) ∨
        c2.retrans.retry_since = c.retrans.retry_since := by
      have old1 : ¬ c.send.una.val < c2.send.una.val := by rw [une2]; exact Nat.lt_irrefl _
      rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog
          hes k.cong segment notSyn ackFlag with
        ⟨-, more, -⟩ | ⟨-, -, -, -, -, yes, no, -⟩ | ⟨-, more, -⟩ | ⟨-, -, -, -, yes, no⟩
      · exact absurd more old1
      · exact (Bool.eq_false_or_eq_true _).imp (fun closes => ⟨closes, (yes closes).1⟩) fun open_ => (no open_).1
      · exact absurd more old1
      · exact (Bool.eq_false_or_eq_true _).imp (fun closes => ⟨closes, (yes closes).1⟩) fun open_ => (no open_).1
    have sameUna : startsUna c2 inc' = startsUna c inc := by
      unfold startsUna
      rw [hagreed, une2]
    refine ⟨fun _ waits => ?_, fun _ deferred => ?_, fun _ waits => ?_⟩
    · rw [sameUna]
      have kept (same : c2.timers.retransmit = c.timers.retransmit) :
          TimerFrom inc' (startsUna c inc) c2.timers.retransmit.val :=
        keeps (old.waits timed (by rw [une2, smax, handoff] at waits; exact waits))
          (congrArg UScalar.val same)
      by_cases echo : eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val
      · -- the echo at a window of one segment
        obtain ⟨-, -, -, -, set | ⟨same, -⟩⟩ := reacts echo.1 echo.2
        · refine sets (Or.inr (Or.inl ?_)) (by rw [set, rtt2]; exact deadline_le c.now c)
          exact (hrec.1.hold_start.counted timed).first
            ((echo_at_one_iff hR hst hcs hm hrec henv sent decoded processed).mpr echo)
        · exact kept same
      · exact kept (quiet echo).1
    · -- a segment that was put off
      have deferred0 : c.retrans.first_handoff = .Deferred := handoff.symm.trans deferred
      rw [sameUna]
      rcases hz with ⟨closes, since⟩ | since
      · have idle0 : c.send.una = c.send.max := by
          by_contra ne
          have flight : c.send.una.val < c.send.max.val := by
            have := henv.una_le_max
            have : c.send.una.val ≠ c.send.max.val := fun h => ne (UScalar.eq_of_val_eq h)
            omega
          exact nomatch (origin.flight_no_handoff flight).symm.trans deferred0
        have nothing : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
          obtain ⟨-, unaS, maxS, -⟩ := hm.snd_sync four sent
          apply earliestOutstanding_none_of_idle
          show (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
          rw [unaS, maxS, idle0]
        simp only [Bool.and_eq_true, Bool.or_eq_true] at closes
        exact sets (Or.inr (Or.inr ⟨isAck, processed, closes.2, nothing⟩)) (by rw [since, time])
      · exact keeps (old.stall timed deferred0) (by rw [since, rtt2])
    · refine (old.whole timed (by rw [une2, smax, handoff] at waits; exact waits)).append hagreed hlog noExpiry une2
        (congrArg (·.rto) rtt) (fun counted => hz.resolve_left fun ⟨closes, _⟩ => ?_) fun running t member whole => ?_
      · -- with the window closed the ACK starts the count again
        rw [hagreed, hlog, List.append_cons] at counted
        have fewer := counted.trans_le (retransmissionTimeouts_append_le _ _ _ _ fun e there =>
          noExpiry e (List.mem_cons_of_mem _ there))
        rw [retransmissionTimeouts_snoc_received, show proj (entries inc.log ++ [.received x m]) =
          proj (entries inc.log) ++ [.received x] by simp [proj, Entry.event?], ite_eq_left closes,
          ite_self] at fewer
        exact Nat.lt_irrefl _ fewer
      · have kept (same : c2.timers.retransmit = c.timers.retransmit) :
            t + c.rtt.rto.val ≤ c2.timers.retransmit.val := by
          rw [same] at running ⊢
          exact whole running
        by_cases echo : eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val
        · obtain ⟨-, -, -, -, set | ⟨same, -⟩⟩ := reacts echo.1 echo.2
          · subst hx
            exact runs_after (go_log_before hout hlog _ member) running (by rw [set]; exact deadline_eq c.now c)
          · exact kept same
        · exact kept (quiet echo).1

end Go
end TcpLayerTopOpenGoRowRecords
