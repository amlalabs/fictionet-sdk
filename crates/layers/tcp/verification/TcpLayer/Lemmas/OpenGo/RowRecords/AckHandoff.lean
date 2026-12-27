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

/-! ### The ACK stage: the other `RowRecovery` fields of `c2` against `inc'` -/

omit hrel hNB hDue hrun in
/-- The waiting hand-off after the ACK stage, on a row with nothing outstanding. An ACK of
new data that leaves nothing outstanding had data in flight before, so no hand-off was
pending (`flight_no_handoff`, the hand-off kept by `arrive_ack_with_go_sender_kept`) and the
arrival moved the oldest outstanding position, clearing the deferred origin
(`deferredRtoOrigin_snoc_received_eq`). Otherwise the row was idle before: the origin is kept,
or restarted at the arrival by a processed ACK in the zero-window regime, where the native
stall clock restarts at the arrival and the timeout count clears (`ack_cases`); the reactions
keep the origin and the count. -/
theorem ack_handoff (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    HasFourTuple c2.state → c2.send.una = c2.send.max →
    (c2.retrans.first_handoff = .Deferred →
      ∃ o, deferredRtoOrigin inc'.agreed (entries inc'.log) = some o ∧
        o.seq = UInt32.ofNat c2.send.una.val ∧ o.time = c2.retrans.retry_since.val ∧
        earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat c2.send.una.val) ∧
        c2.retrans.retransmissions.val =
          min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat c2.send.una.val))
            U8.max) ∧
    (c2.retrans.first_handoff = .None → deferredRtoOrigin inc'.agreed (entries inc'.log) = none) := by
  intro _ idle2
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨hu', -, hnxt', -, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  have idleRx : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) = none := by
    apply earliestOutstanding_none_of_idle
    rw [hu', hnxt', idle2, smax]
  have outAfter : earliestOutstanding inc'.agreed (proj (entries inc'.log)) = none := by
    apply earliestOutstanding_none_of_idle
    rw [hagreed, hlog', sndState_append_reaction _ _ _ react,
      TcpLayerTopRowRecovery.proj_snoc_received, hu', hnxt', idle2, smax]
  have origin' : deferredRtoOrigin inc'.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) := by
    rw [hagreed, hlog', deferredRtoOrigin_append_reaction _ _ _ react]
  have hdisp : c.send.una.val < c2.send.una.val ∨
      (c2.send.una = c.send.una ∧
        ((x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
          c2.retrans.retry_since.val = x.t ∧ c2.retrans.retransmissions.val = 0) ∧
        ((x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
          c2.retrans.retry_since = c.retrans.retry_since ∧
            c2.retrans.retransmissions = c.retrans.retransmissions)) := by
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog
        hes k.cong segment notSyn ackFlag with
      ⟨-, adv, -⟩ | ⟨-, -, una2, -, -, zw, nz, -⟩ | ⟨-, adv, -⟩ | ⟨-, -, una2, -, zw, nz⟩
    · exact Or.inl adv
    · exact Or.inr ⟨una2, zw, nz⟩
    · exact Or.inl adv
    · exact Or.inr ⟨una2, zw, nz⟩
  rcases hdisp with adv | ⟨una2, zw, nz⟩
  · -- a full ACK: data was in flight, so no hand-off waited, and the origin clears
    have flight : c.send.una.val < c.send.max.val := by
      have e := congrArg UScalar.val idle2
      rw [smax] at e
      omega
    have none0 := (hrec.1.deferred_origin hst.four).flight_no_handoff flight
    obtain ⟨issS, unaS, maxS, _⟩ := hm.snd_sync hst.four (Nat.lt_of_le_of_lt henv.iss_le_una flight)
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) =
        some (UInt32.ofNat c.send.una.val) := by
      have different : UInt32.ofNat c.send.una.val ≠ UInt32.ofNat c.send.max.val :=
        TcpLayerTopRowRecoveryAck.ofNat_ne_of_lt flight (by have := henv.flight_le; omega)
      show earliestOutstanding inc.agreed inc.proto = _
      simp [earliestOutstanding, issS, unaS, maxS, different]
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [handoff, none0] at h; cases h
    · rw [origin', TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
      rw [TcpLayerTopRowRecovery.proj_snoc_received, idleRx, before]
      simp
  · -- nothing was outstanding: the origin is kept or restarted at the arrival
    have idle0 : c.send.una = c.send.max := by rw [← una2, idle2, smax]
    obtain ⟨old1, old2⟩ := hrec.1.handoff_sync hst.four idle0
    obtain ⟨issS, unaS, maxS, _⟩ := hm.snd_sync hst.four sent
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
      apply earliestOutstanding_none_of_idle
      show (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
      rw [unaS, maxS, idle0]
    have rxOrigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
        (if (x.seg.header.flags.ack && x.d.action == .process &&
            (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
              zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) then
          (deferredRtoOrigin inc.agreed (entries inc.log)).map
            fun origin => { origin with time := x.t, probe := none }
        else deferredRtoOrigin inc.agreed (entries inc.log)) := by
      rw [TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
      rw [TcpLayerTopRowRecovery.proj_snoc_received, before]
      simp
    refine ⟨fun deferred => ?_, fun none2 => ?_⟩
    · rw [handoff] at deferred
      obtain ⟨o, ho, oseq, otime, -, oretrans⟩ := old1 deferred
      have unaEq : UInt32.ofNat c2.send.una.val = UInt32.ofNat c.send.una.val := by rw [una2]
      cases hz : (x.seg.header.flags.ack && x.d.action == .process &&
          (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
            zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x])))
      · obtain ⟨since, count⟩ := nz hz
        have origin2 : deferredRtoOrigin inc'.agreed (entries inc'.log) = some o := by
          rw [origin', rxOrigin, hz]
          simp only [Bool.false_eq_true, ↓reduceIte, ho]
        have pos : earliestRtoPosition inc'.agreed (entries inc'.log) =
            some (UInt32.ofNat c2.send.una.val) := by
          unfold earliestRtoPosition
          rw [outAfter, origin2, unaEq, ← oseq]
          rfl
        refine ⟨o, origin2, by rw [unaEq]; exact oseq, by rw [since]; exact otime, pos, ?_⟩
        have posRx : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
            some (UInt32.ofNat c2.send.una.val) := by
          rw [← pos, hagreed, hlog']
          exact (append_reaction_of_snoc (fun tr => earliestRtoPosition inc.agreed tr)
            (fun tr e r => earliestRtoPosition_snoc_reaction inc.agreed tr e r) _ es react).symm
        rw [count, hagreed, hlog', retransmissionTimeouts_append_reaction _ _ _ _ react
            posRx, retransmissionTimeouts_snoc_received, posRx]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [TcpLayerTopRowRecovery.proj_snoc_received, hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [unaEq]
        exact oretrans
      · obtain ⟨since, count⟩ := zw hz
        have origin2 : deferredRtoOrigin inc'.agreed (entries inc'.log) =
            some { o with time := x.t, probe := none } := by
          rw [origin', rxOrigin, hz]
          simp only [↓reduceIte, ho, Option.map_some]
        have pos : earliestRtoPosition inc'.agreed (entries inc'.log) =
            some (UInt32.ofNat c2.send.una.val) := by
          unfold earliestRtoPosition
          rw [outAfter, origin2, unaEq, ← oseq]
          rfl
        refine ⟨_, origin2, by rw [unaEq]; exact oseq, since.symm, pos, ?_⟩
        have posRx : earliestRtoPosition inc.agreed (entries inc.log ++ [.received x m]) =
            some (UInt32.ofNat c2.send.una.val) := by
          rw [← pos, hagreed, hlog']
          exact (append_reaction_of_snoc (fun tr => earliestRtoPosition inc.agreed tr)
            (fun tr e r => earliestRtoPosition_snoc_reaction inc.agreed tr e r) _ es react).symm
        rw [count, hagreed, hlog', retransmissionTimeouts_append_reaction _ _ _ _ react
            posRx, retransmissionTimeouts_snoc_received, posRx]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [TcpLayerTopRowRecovery.proj_snoc_received, hz]
        simp
    · rw [handoff] at none2
      rw [origin', rxOrigin, old2 none2]
      split <;> rfl

omit hNB hDue hrun in
/-- The deferred first-handoff record after the ACK stage. The hand-off is kept
(`arrive_ack_with_go_sender_kept`); a row the stage moves (FIN-WAIT-1 to FIN-WAIT-2, CLOSING to
TIME-WAIT, `ack_go_facts`) had our FIN acknowledged, so data was in flight (`close_fin_flight`)
and no hand-off waited. An idle row armed without the ECN hold: a full ACK without the hold
stops the timer; any other ACK keeps the deadline or holds it (`arrive_ack_with_hold_sack`), and
the hold is never lowered, so the old row's clause applies. The log's origins and sending states
across the arrival and the reactions: `syn_prefix_sync_snoc_received`,
`syn_prefix_sync_append_reaction`. The probe clock of a waiting idle hand-off: the origin is
restarted with no probe clock by a processed ACK in the zero-window regime, where the native
probe clock is off whenever the window is zero; otherwise it is kept, and outside the regime
before and after (`zeroWindowRegime_nonadvancing_go`) the old typed clause reads no probe clock
on either row; a probe clock at `seq.FAR` in the log is the time of a log entry
(`deferredRtoOrigin_probe_time`), so the clock is at `seq.FAR`, where every deadline the stage
arms is `seq.FAR` (`arrive_ack_with_retransmit_at_far`) and the probe clock is kept or cleared. -/
theorem ack_origin
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    HasFourTuple c2.state → DeferredOriginRowInv c2 inc' := by
  intro _
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have old := hrec.1.deferred_origin hst.four
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, -, hi, newLog, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm sent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  obtain ⟨-, -, -, -, -, -, iss2, smax, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  have inside := TcpEffect.inside_of_go _ _ _ _ hack lifted
  obtain ⟨mono, zprobe, stateCase, nonadvTimer, advTimer, probeKept, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted inside henv.state henv.cold
      henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width hack
  obtain ⟨handoff, -, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  have hUU : c.send.una.val ≤ c2.send.una.val := by
    rw [una]; split <;> omega
  have hU'M : c2.send.una.val ≤ c.send.max.val := by
    have := henv.una_le_max
    rw [una]; split <;> omega
  have live : c.state ≠ .Closed ∧ c.state ≠ .Listen ∧ c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;>
      exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  -- a row the stage moved had our FIN acknowledged: data was in flight, no hand-off waited
  have moved : c2.state ≠ c.state → c.retrans.first_handoff = .None := by
    intro ne
    rcases stateCase with same | ⟨at', fin, above⟩
    · exact absurd same ne
    · by_cases flight : c.send.una.val < c.send.max.val
      · exact old.flight_no_handoff flight
      · exfalso
        have closing : c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .FinWait1 := by
          rcases h2st with e | ⟨e, -⟩ | ⟨e, -⟩
          · exact absurd e ne
          · exact Or.inr (Or.inr e)
          · exact Or.inl e
        obtain ⟨b1, b2⟩ := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs hm
          closing at' fin
        have := henv.una_le_max
        omega
  refine ⟨fun _ _ _ idle2 armed free => ?_, fun flight2 => ?_, fun nl => ?_, fun fw2 => ?_, ?_,
    fun _ idle2 def2 o ho => ?_, fun _ idle2 case2 => ?_⟩
  · -- unheld_deferred
    by_cases adv : c.send.una.val < ack.val
    · exfalso
      have u2 : c2.send.una = ack := by rw [una]; simp [adv]
      have full : ack = c.send.max := by rw [← u2, idle2, smax]
      exact armed (advTimer adv full free)
    · have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
      have idle0 : c.send.una = c.send.max := by rw [← u2, idle2, smax]
      have keep : c2.timers.retransmit = c.timers.retransmit := by
        rcases nonadvTimer adv with kept | far | held
        · exact kept
        · exact absurd far armed
        · rw [free] at held; cases held
      have free0 : c.ecn.timer_hold = false := by
        cases h : c.ecn.timer_hold
        · rfl
        · rw [mono h] at free; cases free
      rw [handoff]
      exact old.unheld_deferred live.1 live.2.1 live.2.2 idle0 (by rw [← keep]; exact armed) free0
  · -- flight_no_handoff
    rw [handoff]
    apply old.flight_no_handoff
    have := congrArg UScalar.val smax
    omega
  · -- non_live_no_handoff
    rw [handoff]
    apply moved
    intro same
    rcases henv.state with e | e | e | e | e | e <;> rcases nl with n | n | n <;>
      rw [n, e] at same <;> cases same
  · -- fin_acked_no_handoff
    rw [handoff]
    by_cases same : c2.state = c.state
    · exact old.fin_acked_no_handoff (same.symm.trans fw2)
    · exact moved same
  · -- syn_prefix_sync
    rw [hagreed, hlog']
    exact syn_prefix_sync_append_reaction _ _ _ react
      (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received _ _ x m old.syn_prefix_sync)
  · -- idle_probe_sync
    have def0 : c.retrans.first_handoff = .Deferred := by rw [← handoff]; exact def2
    have idle0 : c.send.una = c.send.max := by
      by_contra ne
      have flight : c.send.una.val < c.send.max.val := by
        have := henv.una_le_max
        have : c.send.una.val ≠ c.send.max.val := fun h => ne (UScalar.eq_of_val_eq h)
        omega
      rw [old.flight_no_handoff flight] at def0
      cases def0
    have adv : ¬ c.send.una.val < ack.val := by
      intro a
      have u2 : c2.send.una = ack := by rw [una]; simp [a]
      have e1 := congrArg UScalar.val idle2
      have e2 := congrArg UScalar.val smax
      have e3 := congrArg UScalar.val idle0
      have e4 := congrArg UScalar.val u2
      omega
    have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
    obtain ⟨-, unaS, maxS, -⟩ := hm.snd_sync hst.four sent
    have before : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
      apply earliestOutstanding_none_of_idle
      show (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
      rw [unaS, maxS, idle0]
    have origin' : deferredRtoOrigin inc'.agreed (entries inc'.log) =
        deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) := by
      rw [hagreed, hlog', deferredRtoOrigin_append_reaction _ _ _ react]
    have rxOrigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
        (if (x.seg.header.flags.ack && x.d.action == .process &&
            (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
              zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) then
          (deferredRtoOrigin inc.agreed (entries inc.log)).map
            fun origin => { origin with time := x.t, probe := none }
        else deferredRtoOrigin inc.agreed (entries inc.log)) := by
      rw [TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq]
      rw [TcpLayerTopRowRecovery.proj_snoc_received, before]
      simp
    have processed : x.d.action = .process := by rw [hx]; rfl
    have ackX : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
    have notSynX : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
    have zcond : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) =
        (zeroWindowRegime inc.agreed inc.proto ||
          zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) := by
      rw [ackX, processed]
      rfl
    have shift (acked : c.send.iss.val < c.send.una.val) :
        sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
      TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR henv.state
        (by rw [hcs]; simp) hm acked henv.una_le_max
    have regime := TcpLayerTopDataGeneralGoAckSndRow.zeroWindowRegime_nonadvancing_go
      (bufLaw laws) (runsLaw laws) henv hm sent shift (by rw [hx]; exact segment) notSynX ackX
      processed (newLog.trans (decide_eq_false adv)) m hack
    rw [origin', rxOrigin, zcond] at ho
    cases hz : (zeroWindowRegime inc.agreed inc.proto ||
        zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) with
    | true =>
      -- restarted with no probe clock; the native probe clock is off on a zero window
      rw [hz] at ho
      simp only [↓reduceIte] at ho
      obtain ⟨o0, -, rfl⟩ := Option.map_eq_some_iff.mp ho
      left
      split_ifs with h1 h2
      · rfl
      · exact absurd (zprobe h1.2) h2
      · rfl
    | false =>
      -- kept, outside the zero-window regime before and after
      rw [hz] at ho
      simp only [Bool.false_eq_true, ↓reduceIte] at ho
      rw [hz] at regime
      have nz := of_decide_eq_false regime.symm
      have off0 : ¬ (c.send.una ≠ c.send.iss ∧ c.send.window = 0#u64) := by
        rintro ⟨ne, w0⟩
        apply nz
        refine ⟨?_, Or.inl w0⟩
        have : c.send.una.val ≠ c.send.iss.val := fun e => ne (UScalar.eq_of_val_eq e)
        have := henv.iss_le_una
        omega
      have off2 : ¬ (c2.send.una ≠ c2.send.iss ∧ c2.send.window = 0#u64) := by
        rintro ⟨ne, w0⟩
        apply nz
        refine ⟨?_, Or.inr w0⟩
        have : c.send.una.val ≠ c.send.iss.val := fun e =>
          ne (by rw [u2, iss2]; exact UScalar.eq_of_val_eq e)
        have := henv.iss_le_una
        omega
      rw [ite_eq_right off2]
      rcases old.idle_probe_sync hst.four idle0 def0 o ho with typed | ⟨farP, farS, farR⟩
      · rw [ite_eq_right off0] at typed
        exact Or.inl typed
      · -- a probe clock at `seq.FAR`: the clock is at `seq.FAR`
        right
        refine ⟨farP, ?_, ?_⟩
        · rcases probeKept adv with kept | far
          · rw [kept]; exact farS
          · exact far
        · have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
            intro ev hev te hte
            have h1 := hrel.clock_inv.host_time_le ev hev te hte
            have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
              rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
            rw [hx, hout.time]
            omega
          have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
            TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc
              (by rw [hcs]; simp)
          obtain ⟨e, he, het⟩ := deferredRtoOrigin_probe_time inc.agreed (entries inc.log) o ho _ farP
          have hxt : x.t = c.now.val := by rw [hx]; rfl
          have le := htime e he
          have far : c.now = seq.FAR := by
            apply UScalar.eq_of_val_eq
            have nowLe := TcpLayerTopTimersTickRow.u64_val_le_far c.now
            rw [hxt, het] at le
            omega
          obtain ⟨-, atFar⟩ :=
            TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_retransmit_at_far _ _ _ _
              (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted inside henv.state
              henv.cold henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una
              henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
              henv.cong henv.rtt_valid henv.rtt_bounded width hack
          rcases atFar far with h | ⟨-, h⟩ | ⟨new, -⟩
          · exact h
          · rw [h]; exact farR
          · exact absurd new adv
  · -- idle_probe_far: a processed ACK leaving a zero window clears the clock; at our SYN the
    -- ACK moved nothing and the old row's clock was off
    rcases case2 with ⟨w0, -⟩ | atIss
    · exact zprobe w0
    · have adv : ¬ c.send.una.val < ack.val := by
        intro a
        have u2 : c2.send.una = ack := by rw [una]; simp [a]
        have e1 := congrArg UScalar.val atIss
        have e2 := congrArg UScalar.val iss2
        have e4 := congrArg UScalar.val u2
        have := henv.iss_le_una
        omega
      have u2 : c2.send.una = c.send.una := by rw [una]; simp [adv]
      have idle0 : c.send.una = c.send.max := by rw [← u2, idle2, smax]
      rcases probeKept adv with kept | far
      · rw [kept]
        exact old.idle_probe_far hst.four idle0 (Or.inr (by rw [← u2, atIss, iss2]))
      · exact far

/-! ### The composition -/

omit hrel hNB hDue hrun in
/-- The four ACK-arm clauses of `c2` against `inc'`. -/
theorem ack_syncs (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    (HasFourTuple c2.state → c2.send.iss.val < c2.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (c2.congestion.recover.val + 1) ∧
        c2.send.una.val ≤ c2.congestion.recover.val + 1 ∧
        (c2.congestion.recover.val + 1 ≤ c2.send.max.val ∨
          (c2.send.una.val = c2.send.max.val ∧ c2.congestion.recover.val = c2.send.una.val ∧
            c2.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        c2.congestion.recover.val + 1 < c2.send.una.val)) ∧
    (HasFourTuple c2.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ c2.send_cold.limited_sent.val) ∧
    (HasFourTuple c2.state → c2.send.una.val < c2.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat c2.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat c2.send.una.val) =
        some c2.retrans.retry_since.val ∧
      c2.retrans.retransmissions.val =
        min (retransmissionTimeouts inc'.agreed (entries inc'.log)
          (UInt32.ofNat c2.send.una.val)) U8.max) ∧
    (HasFourTuple c2.state → c2.send.iss.val < c2.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (c2.congestion.recover.val + 1) ∧
        c2.send.una.val ≤ c2.congestion.recover.val ∧
        c2.congestion.recover.val + 1 ≤ c2.send.max.val) := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have four' : HasFourTuple c2.state → HasFourTuple c.state := fun _ => hst.four
  have hagreed := go_agreed henv hout
  obtain ⟨hiss, hu, hnxt, una_le0, hflight, hsyn⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨hu', hiss', hnxt', iss, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have noEp : (established inc'.agreed inc'.proto = true → c2.congestion.recovery ≠ .Fast) → (lossEpisode inc'.agreed (entries inc'.log)).1 = none := by
    intro nf
    obtain ⟨l', nm', hm'⟩ := go_matched hout
    obtain ⟨net, records⟩ := go_cong_records hout
    exact noEp_of_cong hm' (go_four hout) records (fun he => by rw [hcong]; exact nf he)
  rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      hcong segment notSyn ackFlag with
    ⟨hack1, adv, una_le, recover, since, count, lossCase⟩ |
    ⟨hack0, noEnter, una, recover, recovery, zw, same, est, limited, lossCase⟩ |
    ⟨hack1, adv, una_le, recover, since, count, entry⟩ |
    ⟨hack0, entry, una, recover, zw, same⟩
  · -- (A)
    have loss : (∃ t y, Entry.lossDetected t y ∈ es) →
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat c.send.max.val) →
        c2.congestion.recover.val + 1 = c.send.max.val := by
      rcases lossCase with nf | ⟨hest, hep, hpart⟩
      · exact loss_of_noEp (noEp nf) hagreed hlog react
      · exact loss_of_open hrec.1 hst.four hsyn hflight recover (Or.inl hack1)
          (hopen_of_partial hm hst.four hest hep hu' (Nat.le_of_lt adv) hpart hflight)
          hagreed hlog react
    exact adv_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' hack1 adv una_le hflight iss smax
      recover since count loss hagreed hlog react
  · -- (D)
    have loss : (∃ t y, Entry.lossDetected t y ∈ es) →
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat c.send.max.val) →
        c2.congestion.recover.val + 1 = c.send.max.val := by
      rcases lossCase with nf | hep
      · exact loss_of_noEp (noEp nf) hagreed hlog react
      · refine loss_of_open hrec.1 hst.four hsyn hflight recover (Or.inr noEnter) ?_
          hagreed hlog react
        rw [lossEpisode_fst_snoc_received_old inc.agreed (entries inc.log) x m hack0]
        exact hep
    exact dup_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' noEnter una una_le0 hflight iss
      smax recover recovery zw same est limited loss hagreed hlog react
  · -- (AE)
    exact adv_enter_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' hack1 adv una_le hflight iss
      smax recover since count entry hagreed hlog react
  · -- (E)
    exact enter_syncs hrec.1 four' hiss hu hu' hnxt hiss' hnxt' hack0 entry una una_le0 hflight
      iss smax recover zw same hagreed hlog react

omit hrel hNB hDue hrun in
/-- The processed ACK and its reactions preserve the open recovery rounds. -/
theorem ack_spec_round {ds : fictionet_proto_tcp.segment.Summary}
    (old : TcpLayerTopRowRecovery.SpecRound c inc)
    (tailCongestion : c'.congestion = c2.congestion)
    (rep : TcpSegmentRfc.Rep ds arv.segment.options)
    (sackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ ds.sack_len = 0#u8)))
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true) : TcpLayerTopRowRecovery.SpecRound c2 inc' := by
  have process : x.d.action = .process := by rw [hx]; rfl
  have time : x.t = c.now.val := by rw [hx]; rfl
  have ackFlag : x.seg.header.flags.ack = true := by rw [hx]; exact isAck
  have synFlag : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  obtain ⟨iss, una, nxt, _, flight, sentSyn⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨postUna, _, _, _, _⟩ := ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment isAck
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment isAck
  obtain ⟨liftedAck, liftRun, lowAck, highAck, r, stage, _, nativeUna, _, cong, _⟩ := ack_stage henv hack
  have unaMax : c2.send.una.val ≤ c.send.max.val := by
    rw [nativeUna]
    split <;> first | exact highAck | exact henv.una_le_max
  have span : c.send.max.val - c.send.una.val < 2147483648 := by omega
  have roundArms : TcpLayerTopRoundArrive.AckArms c c2 inc inc' x m := by
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
      tailCongestion segment notSyn isAck with
      ⟨_, advanced, upper, recover, _, _, still⟩ | ⟨_, _, same, recover, phase, _, _, _, _, still⟩ |
      ⟨_, _, _, _, _, _, none, _, past⟩ | ⟨oldAck, entered, same, _⟩
    · exact Or.inl ⟨advanced, upper, recover, still.elim Or.inl (fun ⟨est, ep, _⟩ => Or.inr ⟨est, ep⟩)⟩
    · exact Or.inr (Or.inl ⟨same, recover, phase, still⟩)
    · exact Or.inr (Or.inr ⟨none, past⟩)
    · right; right
      rcases entered with duplicate | ⟨none, _, past⟩
      · have oldNone : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          unfold entersFastRecovery at duplicate
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at duplicate
          exact duplicate.1.2
        rw [TcpLayerTopRowRecovery.lossEpisode_fst_snoc_received_old _ _ x m oldAck]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sameWire, _⟩ :=
          TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws)
            henv hm sentSyn decoded process ackFlag hack
        have entry := (TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log
          (bufLaw laws) (runsLaw laws) henv hm hst.four hrec.1 sentSyn decoded process ackFlag
          synFlag sameWire).mpr duplicate
        have past := entry.2.2.2.2.2
        refine ⟨oldNone, ?_⟩
        rw [same]
        exact Nat.lt_of_lt_of_le past (Nat.sub_le _ _)
      · exact ⟨none, by rw [same]; exact past⟩
  have notSynSent : c.state ≠ .SynSent := by
    rcases henv.state with state | state | state | state | state | state <;>
      rw [state] <;> intro impossible <;> cases impossible
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases henv.state with state | state | state | state | state | state <;>
      rw [state] <;> intro impossible <;> cases impossible
  obtain ⟨peerOn, ourOn⟩ := hm.agreed_sack_sync hst.four notSynSent notTimeWait
  have syns : ourSyns inc.proto ≠ [] := by
    intro empty
    have absent := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto empty
    change (sndState inc.agreed (proj (entries inc.log))).iss = none at absent
    rw [absent] at iss
    cases iss
  have repX : TcpSegmentRfc.Rep ds x.seg.options := by rw [hx]; exact rep
  have sackBound : sack_len.val ≤ 4 := by
    rcases sackArg with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact repX.len
    · decide
  have blocks (on : c.agreed.sack = .On) :
      (sack.val.take sack_len.val).map TcpSegmentRfc.blk = x.seg.sackValues.flatten := by
    have values : x.seg.sackValues = x.seg.options.filterMap TcpSegmentRfc.sackOf := by
      unfold TcpProtoSpec.Segment.sackValues
      refine congrArg (List.filterMap · x.seg.options) (funext fun o => ?_)
      cases o <;> rfl
    rw [values, ← repX.sack]
    rcases sackArg with ⟨rfl, rfl⟩ | ⟨zero, off | zeroDecoded⟩
    · rfl
    · rw [off] at on; cases on
    · rw [zero, zeroDecoded]; rfl
  have ackLe : le32 x.seg.header.ack (UInt32.ofNat c.send.max.val) = true := by
    have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have lower : 4294967296 ≤ c.send.una.val := by
      rw [← cycle]; exact Nat.le_trans henv.iss_lo henv.iss_le_una
    have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    have fit : c.send.una.val < 2 ^ 62 := by
      rw [← limit]; exact Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
    obtain ⟨native, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack fit)
    have same : native = liftedAck := TcpLayerArrive.ok_inj (run.symm.trans liftRun)
    rw [same] at value
    have wire : x.seg.header.ack = UInt32.ofNat liftedAck.val := by
      have width : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
      have wireValue : (UInt32.ofNat sg.ack.val).toNat = sg.ack.val := by
        rw [UInt32.toNat_ofNat', show (2 : Nat) ^ 32 = 4294967296 by decide, Nat.mod_eq_of_lt width]
      have converted := TcpLayerTopDataProcPos.ofNat32_lifted_eq c.send.una.val (UInt32.ofNat sg.ack.val) lower
      rw [wireValue] at converted
      rw [value, decoded.ack]
      exact converted.symm
    have windowBound := ((hRows.slot_wf at_ c hslot).connected hst.four).max_window_limit
    rw [wire]
    exact TcpLayerTopDataProcPos.le32_ofNat_true highAck (by omega)
  have logFacts : TcpLayerTopRoundArrive.AckLog c c2 inc x sack sack_len :=
    ⟨process, ackFlag, time, iss, una, nxt, postUna, unaLe, unaMax, span,
      fun on => (Bool.and_eq_true _ _).mpr ⟨ourOn on syns, peerOn.mp on⟩, ackLe, blocks⟩
  have repair : c2.congestion.repair = c.congestion.repair := by
    rw [cong]
    obtain ⟨_, _, _, _, facts⟩ := stage
    exact facts.row_repair
  refine TcpLayerTopRoundArrive.specRound_ack old (go_agreed henv hout) hlog
    (fun e member => burst_entries_no_sent (x := x) (m := m) hes e (List.mem_cons_of_mem _ member))
    hst.four roundArms (ack_round_stage hR hRows hslot hst hcs hm hrec henv hack sackBound) logFacts
    repair (fast_established hRows hslot hst hm hrec henv) ?_ ?_
  · intro establishedBefore episode
    exact ((hm.cong_sync hst.four establishedBefore).2.2.2.2.2.1).mpr (Or.inr episode)
  · intro establishedBefore episode positive
    obtain ⟨active, some⟩ := Option.isSome_iff_exists.mp episode
    exact ((hm.cong_sync hst.four establishedBefore).2.2.2.2.2.2.2.1 active some).2.2.2.2.2.1 positive

omit hrel hNB hDue hrun in
/-- `RowRecovery.rxt_high` of `c2` against `inc'`. The ACK stage adds no send; HighRxt is kept
(`AckSackStage.retx`), and SND.UNA does not go down, SND.MAX and our FIN are kept; or the stage
started a new loss episode (`recover` moved, HighRxt = SND.UNA) or the row was outside fast
recovery: then no episode is open before the reactions (`ack_cases`, `cong_sync`), so nothing is
resent in the episode after them. -/
theorem ack_rxtHigh (hcong : c'.congestion = c2.congestion)
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    TcpLayerTopRowRecovery.RxtHigh c2 inc' := by
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  have nosent : ∀ e ∈ Entry.received x m :: es, ∀ s n, e ≠ .sent s n := by
    intro e he z n h
    rcases List.mem_cons.mp he with rfl | he
    · cases h
    · rcases react e he with q | ⟨t, y, rfl⟩
      · exact q.not_sent z n h
      · cases h
  obtain ⟨ack, lifted, hi, r, stage, after, una2⟩ := ack_stage_after henv hack
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ r c2 after
  have unaPos : 0 < c.send.una.val := by
    have := henv.iss_lo; have := henv.iss_le_una
    have : 0 < seq.CYCLE.val := by rewrite [seq.CYCLE_eq]; decide
    omega
  obtain ⟨rxtCases, -⟩ := TcpLayerTopAckStageRetx.AckSackStage.retx _ _ _ _ stage henv.cong.1 unaPos
  obtain ⟨-, unaLe⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨_, _, _, _, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have fin2 := ack_fin henv hack
  have four := hst.four
  -- no position is resent in the episode after the reactions when none was open before them
  have closedOld : (lossEpisode inc.agreed (entries inc.log)).1 = none →
      TcpLayerTopRowRecovery.RxtHigh c2 inc' := fun none => by
    apply TcpLayerTopRowRecovery.RxtHigh.of_noEp'
    intro z
    rw [hagreed, hlog]
    exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed none (by simp) nosent
  have closedRx : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none →
      (∃ t y, Entry.lossDetected t y ∈ es) → TcpLayerTopRowRecovery.RxtHigh c2 inc' :=
    fun none ⟨t, y, hy⟩ => by
      apply TcpLayerTopRowRecovery.RxtHigh.of_noEp'
      intro z
      rw [hagreed, hlog, show entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es by simp]
      exact TcpLayerTopRowRecovery.episodeRetransmitted_false_of_closed none
        (List.ne_nil_of_mem hy) (fun e he => nosent e (List.mem_cons_of_mem _ he))
  rcases rxtCases with kept | notFast | moved
  · -- HighRxt kept: the old clause, read through the log frame
    have rxt2 : c2.send_cold.rxt = c.send_cold.rxt := by rw [go.send_cold]; exact kept
    intro hf hep z lo hi' hz
    rw [hagreed, hlog] at hz
    rw [hagreed, hlog] at hep
    obtain ⟨hz0, hne⟩ := TcpLayerTopRowRecovery.episodeRetransmitted_append_nosent nosent hz
    have hep0 := hne (by simp)
    have lo0 : c.send.una.val ≤ z := Nat.le_trans unaLe lo
    have hi0 : z < c.send.max.val := by rw [← smax]; exact hi'
    rcases hrec.1.rxt_high four hep0 z lo0 hi0 hz0 with l | ⟨p, hp, pz, e⟩
    · exact Or.inl (by rw [rxt2]; exact l)
    · refine Or.inr ⟨p, by rw [fin2]; exact hp, pz, ?_⟩
      rcases e with e | e
      · left; omega
      · right; rw [rxt2]; exact e
  · -- outside fast recovery before: no episode open (`cong_sync`; before establishment none)
    apply closedOld
    by_cases est : established inc.agreed inc.proto = true
    · obtain ⟨_, _, _, _, _, fastIff, _, _⟩ := hm.cong_sync four est
      cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
      | none => rfl
      | some ep => exact absurd (fastIff.mpr (Or.inr (by rw [h]; rfl))) notFast
    · obtain ⟨net, records⟩ := congestionRecords_of_hostReads (inc := inc) hR hm.in_names
        (by rw [hcs]; simp)
      exact TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records
        (Bool.eq_false_iff.mpr est) hm.no_pending_obl
  · -- `recover` moved: the stage entered a new episode (`ack_cases` (AE), (E))
    have moved2 : c2.congestion.recover ≠ c.congestion.recover := by rw [go.congestion]; exact moved
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes
        hcong segment notSyn ackFlag with
      ⟨-, -, -, recover, -⟩ | ⟨-, -, -, recover, -⟩ | ⟨-, -, -, -, -, -, none, loss, -⟩ |
      ⟨-, entry, -⟩
    · exact absurd recover moved2
    · exact absurd recover moved2
    · exact closedRx none loss
    · rcases entry with enters | ⟨none, loss, -⟩
      · apply closedOld
        unfold entersFastRecovery at enters
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at enters
        exact enters.1.2
      · exact closedRx none loss

end Go
end TcpLayerTopOpenGoRowRecords
