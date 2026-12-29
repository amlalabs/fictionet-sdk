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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Stream.R1
import TcpLayer.Lemmas.Stream.Retx
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopStreamR1Emit: `R1AtSend` at the row emit, from the R1 row facts

`TcpLayerTopStreamR1.R1AtSend` for a stream send `x` appended to the row's log reads one
position only: R1 is three counted timeouts for the SYN and for data (`tcpEndpointConfig`), and
only the oldest RTO position has a count (`retransmissionTimeouts_of_no_position`), which is
SND.UNA with data outstanding (`RowRecovery.retrans_origin_sync`) and with a first segment held
(`RowRecovery.handoff_sync`). At that position the advice clause is `R1Advice` and the report
clause is `R1Report` (`TcpLayerTopRowRecoveryR1`).

`r1AtSend_of_row` takes the two row facts and two facts about the planned send: a send that
occupies SND.UNA goes from SND.NXT = SND.UNA or as a resend owed (`sendsUna`), and on a row
whose first <SYN,ACK> is still to go it is that <SYN,ACK> (`firstSynAck`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowRecovery (RowRecovery R1Row AdviceSince SynAckFirst r1Pos MaySendUna)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamR1

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- A path retry planned at SND.UNA owes SND.UNA. -/
theorem retryOwesUna_of_planned {row : conn.Conn Bf Rn} {plan : output.Plan}
    (running : flight.Flight.has_retry row.flight = ok true)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (atUna : plan.seq.val = row.send.una.val)
    (finSent : row.send.fin = .Sent row.send.una → row.send_buffer.len.val = 0) :
    TcpLayerTopRowRecovery.RetryOwesUna row := by
  obtain ⟨_, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure chosen
  cases payload with
  | data positive _ _ =>
    obtain ⟨_, cursor, _, positive, upper, held, _⟩ :=
      TcpLayerFlight.plan_path_retry_retry_bounds chosen positive
    dsimp only [conn.Conn.send] at *
    exact ⟨atUna ▸ cursor, .inl ⟨fun finAt => by have := finSent finAt; omega,
      atUna ▸ (by omega : plan.seq.val < row.flight.retry_end.val)⟩⟩
  | fin pending cursor sent _ _ _ _ _ =>
    have same : plan.seq = row.send.una := UScalar.eq_of_val_eq atUna
    refine ⟨atUna ▸ cursor, .inr ⟨same ▸ sent, pending, fun stopped => ?_⟩⟩
    rw [TcpEffect.flight_has_retry_eq, stopped] at running
    exact absurd (ok_inj running) (by decide)

/-- **`R1AtSend` at the row emit**, from the row's two R1 facts. -/
theorem r1AtSend_of_row {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Tx}
    (four : HasFourTuple row.state) (h : RowRecovery row inc)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (issUna : row.send.iss.val ≤ row.send.una.val)
    (unaMax : row.send.una.val ≤ row.send.max.val)
    (r1 : R1Row row inc)
    (sendsUna : occupies x.seg (r1Pos row) = true →
      3 ≤ retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) →
      MaySendUna row)
    (firstSynAck : SynAckFirst row inc → occupies x.seg (r1Pos row) = true →
      x.seg.isSynAck = true ∧ (sndState inc.agreed inc.proto).iss = some (r1Pos row)) :
    R1AtSend tcpEndpointConfig inc.agreed (entries inc.log) x := by
  intro i s n y hi hss1 hocc1 _ hoccx hnsa hreach hpa hmid
  rw [TcpLayerTopRowRecovery.r1_threshold] at hreach
  have hcount : 3 ≤ retransmissionTimeouts inc.agreed (entries inc.log) y := by
    simpa only [reached, decide_eq_true_eq] using hreach
  have hpos : earliestRtoPosition inc.agreed (entries inc.log) = some y := by
    by_contra hne
    rw [retransmissionTimeouts_of_no_position _ _ _ hne] at hcount
    omega
  have hy : y = r1Pos row := by
    by_cases hlt : row.send.una.val < row.send.max.val
    · rw [(h.retrans_origin_sync four hlt).1] at hpos
      exact (Option.some.inj hpos).symm
    · have heq : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
      obtain ⟨hdef, hnone⟩ := h.handoff_sync four heq
      cases hh : row.retrans.first_handoff with
      | Deferred =>
        obtain ⟨o, _, _, _, hp, _⟩ := hdef hh
        rw [hp] at hpos
        exact (Option.some.inj hpos).symm
      | None =>
        exfalso
        have hout : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
          TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hrm four issUna heq
        rw [earliestRtoPosition, hout, hnone hh] at hpos
        cases hpos
  subst hy
  refine ⟨?_, r1.report four⟩
  exact r1.advice four (sendsUna hoccx hcount) hcount hpa
    (fun first => hnsa ⟨(firstSynAck first hoccx).1, (firstSynAck first hoccx).2, first.2.2.2⟩)
    i s n hi hss1 hocc1 hmid

/-- A backoff that issues negative advice places it after every earlier wire send. -/
theorem adviceSince_after_backoff {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {cong : congestion.Congestion} (y : UInt32)
    (hit : TcpLayerTopTimersTickRtoCond.rtoR1Hit row now = true) :
    AdviceSince inc.agreed
      (entries inc.log ++ TcpLayerTopTimersTickRtoCond.rtoEntries inc row cong now) y :=
  AdviceSince.of_advice (t := now.val)
    (fun e he s n heq => by
      subst heq
      exact (TcpLayerTopTimersTickRtoRmiLog.backoff_nonTxRx he).1 s n rfl)
    (by simp [TcpLayerTopTimersTickRtoCond.rtoEntries, hit,
      TcpLayerTopTimersRtoRfc.rtoBackoffEntries])

open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmitResidual (HeldBelow PlanFlagFacts)

/-- The segment on the wire ends where the sent plan ends. -/
theorem segLen_of_cursor {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {plan : output.Plan} {end1 : U64}
    {x : Segment} (cursor : SentCursor row plan row' end1) (wireText : x.data.length = plan.text.val)
    (wireSyn : x.header.flags.syn = plan.flags.val.testBit 1)
    (wireFin : x.header.flags.fin = plan.flags.val.testBit 0) : x.segLen + plan.seq.val = end1.val := by
  have e := cursor.end_val
  rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, TcpLayerTopRowEmitRecords.finMask_testBit'] at e
  rw [e]
  unfold Segment.segLen
  rw [wireText, wireSyn, wireFin]
  split_ifs <;> omega

/-- R1 after a planned row emit, from the row's advice and report facts. -/
theorem row_r1_ok {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {nm : Nat}
    {built : output.Built} {len : Usize} {end1 : U64} {x : Tx} {m : SendMore}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (recovery : RowRecovery row inc) (reads : RowReads deviceMtu row inc)
    (sack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (flags : PlanFlagFacts row built.plan)
    (held : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built.plan)
    (finOk : TcpLayerSegmentFin.FinOk row built.plan)
    (cursor : SentCursor row built.plan row' end1)
    (endSpan : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (wireSeq : x.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (wireText : x.seg.data.length = built.plan.text.val)
    (wireSyn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (wireFin : x.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (wireAck : x.seg.header.flags.ack = built.plan.flags.val.testBit 4)
    (textAcked : 0 < built.plan.text.val → row.send.iss.val < row.send.una.val)
    (before : R1Ok tcpEndpointConfig inc.agreed (entries inc.log))
    (r1 : R1Row row inc) (stream : streamSend inc.agreed inc.proto x.seg = true) :
    R1Ok tcpEndpointConfig inc.agreed (entries inc.log ++ [.sent x m]) := by
  have issUna := ((rows.slot_wf at_ row slot).connected four).iss_le_una
  have unaNext := ((rows.slot_wf at_ row slot).connected four).una_le_next
  have nextMax := ((rows.slot_wf at_ row slot).connected four).next_le_max
  have unaMax := unaNext.trans nextMax
  have issNext := issUna.trans unaNext
  have segLen := segLen_of_cursor cursor wireText wireSyn wireFin
  have geometry (occupied : occupies x.seg (r1Pos row) = true) :
      built.plan.seq.val = row.send.una.val ∧ built.plan.seq ≠ end1 ∧
      (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
    have nonempty : end1 ≠ built.plan.seq := by
      intro equal
      have zero : x.seg.segLen = 0 := by have := congrArg UScalar.val equal; omega
      unfold occupies at occupied
      rw [zero] at occupied
      simp [TcpLayerAcceptable.inRange32_eq] at occupied
    have sequence := cursor.end_ne.mp nonempty
    have unaLe : row.incarnation.send.una.val ≤ built.plan.seq.val :=
      held.2.1 (runsLaw laws) ready.iss_una unaNext nextMax sequence
    have seqLe : built.plan.seq.val ≤ row.send.max.val := ready.plan_facts.seq_le_max
    unfold occupies r1Pos at occupied
    rw [wireSeq, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at occupied
    simp only [UInt32.toNat_ofNat'] at occupied
    dsimp only [conn.Conn.send] at *
    exact ⟨by omega, Ne.symm nonempty, sequence⟩
  refine r1Ok_snoc_sent _ _ _ x m before (r1AtSend_of_row four recovery matched issUna unaMax
    r1 ?_ ?_) fun _ _ _ _ _ probe => nomatch (isWindowProbe_false_of_streamSend stream).symm.trans probe
  · intro occupied reached
    have positive : 0 < retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) :=
      Nat.lt_of_lt_of_le (by decide : 0 < 3) reached
    have owed : row.incarnation.resend ≠ .No → row.send.next = row.send.una := by
      intro notNo
      apply UScalar.eq_of_val_eq
      by_cases flight : row.send.una.val < row.send.max.val
      · have notFast := (r1.guard four (Or.inl flight) positive).2
        cases kind : row.incarnation.resend with
        | No => exact absurd kind notNo
        | First =>
          rcases sack.first_owed four kind flight with fast | ⟨_, le⟩
          · exact absurd fast.1 notFast
          · dsimp only [conn.Conn.send] at *
            omega
        | Lost => exact absurd (recovery.lost_owed four flight kind) notFast
      · dsimp only [conn.Conn.send] at *
        omega
    obtain ⟨atUna, _, sequence⟩ := geometry occupied
    obtain ⟨source, sourceEq, -, plan⟩ := ready.plan_source sequence
    have sendEq : source.incarnation.send = row.incarnation.send :=
      by
        have equal := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) sourceEq
        exact equal
    have resendEq : source.incarnation.resend = row.incarnation.resend :=
      by
        have equal := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) sourceEq
        exact equal
    rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ source built.plan
      (fun _ => by rw [sendEq]; exact issUna) (fun _ => by rw [sendEq]; exact issNext)
      (fun _ _ => by rw [sendEq]; exact unaNext) (fun _ => by rw [sendEq]; exact nextMax)
      (fun _ => by rw [sendEq]; exact unaMax) plan sequence with
      atNext | ⟨first, _⟩ | ⟨lost, _⟩ | ⟨_, running, chosen⟩
    · have eq := congrArg UScalar.val atNext
      rw [sendEq] at eq
      exact .inl (UScalar.eq_of_val_eq (eq.symm.trans atUna))
    · exact .inl (owed (by rw [← resendEq, first]; intro h; cases h))
    · exact .inl (owed (by rw [← resendEq, lost]; intro h; cases h))
    · -- the path retry sends SND.UNA from its cursor
      have sendRead : source.send = row.send := sendEq
      have flightRead : source.flight = row.flight := by
        have equal := congrArg (fun r : conn.Conn Bf Rn => r.flight) sourceEq
        exact equal
      have bufferRead : source.send_buffer = row.send_buffer := by
        have equal := congrArg (fun r : conn.Conn Bf Rn => r.send_buffer) sourceEq
        exact equal
      have owes := retryOwesUna_of_planned running chosen (sendRead ▸ atUna) fun finAt => by
        rw [sendRead] at finAt
        have queued := (((rows.slot_wf at_ row slot).connected four).fin_sent _ finAt).1 (Nat.le_refl _)
        unfold textStart at queued
        rw [bufferRead]
        omega
      unfold TcpLayerTopRowRecovery.RetryOwesUna at owes
      rw [sendRead, flightRead] at owes
      exact .inr owes
  · rintro ⟨same, issMax, peer, _⟩ occupied
    obtain ⟨atUna, nonempty, _⟩ := geometry occupied
    have atIss : built.plan.seq.val = row.send.iss.val := by rw [atUna, same]
    have pastSynSent : row.state ≠ .SynSent := by
      intro state
      have phaseEq := matched.phase_eq
      unfold rowPhase at phaseEq
      simp only [state, issMax, ↓reduceIte] at phaseEq
      have noPeer := TcpLayerTopStreamRetx.peerSyn_none_of_synSent phaseEq
      rw [peer] at noPeer
      cases noPeer
    have syn : built.plan.flags.val.testBit 1 = true := by
      by_contra noSyn
      have synOff : built.plan.flags.val.testBit 1 = false := by simpa using noSyn
      rcases Nat.eq_zero_or_pos built.plan.text.val with zero | positive
      · have fin : built.plan.flags.val.testBit 0 = true := by
          by_contra noFin
          have finOff : built.plan.flags.val.testBit 0 = false := by simpa using noFin
          have e := cursor.end_val
          rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
            TcpLayerTopRowEmitRecords.finMask_testBit', synOff, finOff] at e
          simp only [Bool.false_eq_true, ↓reduceIte] at e
          exact nonempty (UScalar.eq_of_val_eq (by omega))
        cases hfin : row.incarnation.send.fin with
        | None => exact absurd hfin (finOk fin).1
        | Queued =>
          have q := flags.fin_queued_at_next fin hfin
          have nextNe : row.send.next.val ≠ row.send.iss.val :=
            fun eq => q.2 (UScalar.eq_of_val_eq eq)
          have seqNext := congrArg UScalar.val q.1
          dsimp only [conn.Conn.send] at *
          omega
        | Sent at0 =>
          have past := reads.fin_past_iss four at0 hfin
          rcases flags.fin_sent_fresh fin at0 hfin with atFin | ⟨atNext, nextNe⟩
          · dsimp only [conn.Conn.send] at *
            omega
          · have eq := congrArg UScalar.val atNext
            have neq : row.send.next.val ≠ row.send.iss.val :=
              fun eq => nextNe (UScalar.eq_of_val_eq eq)
            dsimp only [conn.Conn.send] at *
            omega
      · have acked := textAcked positive
        dsimp only [conn.Conn.send] at *
        omega
    have ack : built.plan.flags.val.testBit 4 = true := by
      rw [flags.syn_flags syn]
      cases state : row.incarnation.state <;>
        first
        | exact absurd state pastSynSent
        | (rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide)
    refine ⟨by unfold Segment.isSynAck; rw [wireSyn, wireAck, syn, ack]; rfl, ?_⟩
    rw [r1Pos, same]
    exact (matched.snd_sync four issMax).1

#print axioms row_r1_ok

#print axioms r1AtSend_of_row

end TcpLayerTopStreamR1
