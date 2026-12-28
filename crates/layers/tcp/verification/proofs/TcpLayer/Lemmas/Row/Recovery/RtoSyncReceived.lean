import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-! # Loss-recovery facts of a live row: the frames and producers

The frames and producers of `RowRecovery` (`TcpLayerTopRowRecoveryBase` has the record and the
log facts): the quiet frame, the retransmission timeout, rows with nothing outstanding, an
arrival, a sent segment, a first segment handed to the layer below, the reaction frame and the
tail frame. -/

/-- Quiet entries preserve the active episode and the row's open recovery rounds. -/
theorem specRound_append_quiet {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {es : List (Entry Msg)}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : RoundColdKept row after)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e) :
    SpecRound after next := by
  refine specRound_append_kept prior fourBefore recovery repair una cold resend agreement history
    ?_ ?_ (fun e member => (quiet e member).not_sent)
  · intro newEstablished
    change established next.agreed (proj (entries next.log)) = true at newEstablished
    rwa [agreement, history, established_append_quiet inc.agreed (entries inc.log) es quiet] at newEstablished
  · intro episode
    rwa [agreement, history, append_quiet_of_snoc (lossEpisode inc.agreed)
      (lossEpisode_snoc_quiet inc.agreed) (entries inc.log) es quiet] at episode

/-- Refusing a first hand-off adds no send and keeps the episode's open rounds. -/
theorem specRound_lowerDeferred {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {inc next : Inc Msg} {t : Nat} {y : UInt32} {syn : Bool}
    (prior : SpecRound row inc)
    (fourBefore : HasFourTuple after.state → HasFourTuple row.state)
    (recovery : after.congestion.recovery = row.congestion.recovery)
    (repair : after.congestion.repair = row.congestion.repair)
    (una : after.send.una = row.send.una)
    (cold : RoundColdKept row after)
    (resend : after.incarnation.resend = row.incarnation.resend)
    (agreement : next.agreed = inc.agreed)
    (history : entries next.log = entries inc.log ++ [.lowerDeferred t y syn]) :
    SpecRound after next := by
  refine specRound_append_kept prior fourBefore recovery repair una cold resend agreement history
    ?_ ?_ ?_
  · intro newEstablished
    change established next.agreed (proj (entries next.log)) = true at newEstablished
    rw [agreement, history] at newEstablished
    change established inc.agreed (proj (entries inc.log)) = true
    unfold proj at newEstablished ⊢
    rw [List.filterMap_append] at newEstablished
    simpa only [List.filterMap_cons, Entry.event?, List.filterMap_nil, List.append_nil] using newEstablished
  · intro episode
    rwa [agreement, history, lossEpisode_snoc_lowerDeferred] at episode
  · intro e member tx more
    obtain rfl := List.mem_singleton.mp member
    intro impossible
    cases impossible

/-- The fields of `RowRecovery` that "nothing outstanding" does not give. `RowRecovery.of_idle`
gives the rest. -/
structure IdleFields {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  newreno_sync : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    (∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      e = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val + 1 ∧
      (row.congestion.recover.val + 1 ≤ row.send.max.val ∨
        (row.send.una.val = row.send.max.val ∧ row.congestion.recover.val = row.send.una.val ∧
          row.congestion.recovery ≠ .Fast))) ∧
    (newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      row.congestion.recover.val + 1 < row.send.una.val)
  limited_sync : HasFourTuple row.state → established inc.agreed inc.proto = true →
    (lossEpisode inc.agreed (entries inc.log)).1 = none →
    dupAcks inc.agreed (entries inc.log) < 3 →
    limitedSent inc.agreed (entries inc.log) ≤ row.send_cold.limited_sent.val
  rto_sync : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val ∧
      row.congestion.recover.val + 1 ≤ row.send.max.val
  handoff_sync : HasFourTuple row.state → row.send.una = row.send.max →
    (row.retrans.first_handoff = .Deferred →
      ∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
        o.seq = UInt32.ofNat row.send.una.val ∧ o.time = row.retrans.retry_since.val ∧
        earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
        row.retrans.retransmissions.val =
          min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
            U8.max) ∧
    (row.retrans.first_handoff = .None → deferredRtoOrigin inc.agreed (entries inc.log) = none)
  syn_resent_timeout : row.state = .SynSent →
    1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
    row.congestion.recovery = .Timeout
  karn_unsampled : KarnUnsampled row inc
  rto_est_sync : RtoEst row inc
  last_send_sync : LastSendLe row inc
  deferred_origin : HasFourTuple row.state → DeferredOriginRowInv row inc
  una_since_far : UnaSinceFar row
  resent_sync : ResentSync row inc
  dup_idle : DupIdle row inc
  fast_gate : FastGate row inc
  spec_round : SpecRound row inc
  iw_count : TcpLayerTopRowIwCount.IwCount row inc
  lt_credit : TcpLayerTopRowIwCount.LtCredit row inc
  r1 : HasFourTuple row.state → R1Row row inc
  timer_start : TimerStart row inc
  hold_start : HoldStart row inc

/-- **A row with nothing outstanding** (SND.MAX at or below SND.UNA). Every clause about the
outstanding range holds with nothing in it: the RTO origin, the flight cover, the go-back
ranges, HighRxt and the lost-segment resend. The rest come from `IdleFields`. Every full
construction of an idle row goes through here, so a new field that holds with nothing
outstanding is proved once, in this theorem. -/
theorem RowRecovery.of_idle {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (idle : row.send.max.val ≤ row.send.una.val) (h : IdleFields row inc) :
    RowRecovery row inc :=
  ⟨h.newreno_sync, h.limited_sync, fun _ flight => absurd (Nat.lt_of_lt_of_le flight idle)
    (Nat.lt_irrefl _), h.rto_sync, h.handoff_sync, h.syn_resent_timeout, h.karn_unsampled,
    h.rto_est_sync, h.last_send_sync, h.deferred_origin, h.una_since_far, flightCover_of_idle idle,
    h.resent_sync, h.dup_idle, h.fast_gate, GoBackCover.of_idle idle, GoBackPending.of_idle idle,
    RxtHigh.of_idle idle, LostFast.of_idle idle, h.spec_round, by
      by_cases four : HasFourTuple row.state
      · exact h.r1 four
      · exact R1Row.of_not_four four, h.iw_count, h.lt_credit, RecoverCover.of_idle idle,
    h.timer_start, h.hold_start⟩

/-- **A row before its SYN is sent.** No Limited Transmit octets, nothing
outstanding, no first segment held below TCP: a fresh OPEN, a LISTEN row. -/
theorem RowRecovery.of_presyn {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (nosyn : row.send.max.val ≤ row.send.iss.val)
    (limited : limitedSent inc.agreed (entries inc.log) = 0)
    (idle : row.send.max.val ≤ row.send.una.val)
    (handoff : row.retrans.first_handoff = .None) (free : row.ecn.timer_hold = false)
    (noOrigin : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (once : ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1)
    (karnUnsampled : KarnUnsampled row inc) (rtoEst : RtoEst row inc) (lastSend : LastSendLe row inc)
    (origin : DeferredOriginRowInv row inc)
    (sinceFar : UnaSinceFar row) (resent : ResentSync row inc) (dup : DupIdle row inc)
    (fast : FastGate row inc) (rounds : SpecRound row inc)
    (flight : earliestOutstanding inc.agreed inc.proto = none)
    (notEst : established inc.agreed inc.proto = false)
    (counted : TcpLayerEcnEcho.EchoesCounted inc.agreed (entries inc.log)) :
    RowRecovery row inc :=
  RowRecovery.of_idle idle
    { newreno_sync := fun _ syn => by omega
      limited_sync := fun _ _ _ _ => by rw [limited]; exact Nat.zero_le _
      rto_sync := fun _ syn => by omega
      handoff_sync := fun _ _ => by
        rw [handoff]
        exact ⟨fun held => (by cases held), fun _ => noOrigin⟩
      syn_resent_timeout := fun _ more => by omega
      karn_unsampled := karnUnsampled
      rto_est_sync := rtoEst
      last_send_sync := lastSend
      deferred_origin := fun _ => origin
      una_since_far := sinceFar
      resent_sync := resent
      dup_idle := dup
      fast_gate := fast
      spec_round := rounds
      r1 := fun _ => R1Row.of_idle idle handoff flight noOrigin
      iw_count := fun _ _ e => absurd e (by rw [notEst]; simp)
      lt_credit := fun _ _ e => absurd e (by rw [notEst]; simp)
      timer_start := .of_idle idle handoff
      hold_start := .of_free (fun _ => counted) free fun put => nomatch handoff.symm.trans put }

/-- **A received segment that moves no send variable** (not processed), then a
tail that keeps the timer-resent observer and the sending state (quiet entries,
a quiet `<RST>` reply): the timeout bit is kept, and the positions the log still
has outstanding keep their resend marks. -/
theorem ResentSync.received_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : ResentSync row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (resentEnd : row'.send_cold.timer_resent = row.send_cold.timer_resent)
    (recovery : row'.congestion.recovery = .Timeout ↔ row.congestion.recovery = .Timeout)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es)
    (tailPositions : ∀ y, timerResentPosition inc.agreed ((entries inc.log ++ [.received x m]) ++ es) y =
      timerResentPosition inc.agreed (entries inc.log ++ [.received x m]) y)
    (tailSnd : sndState inc.agreed (proj ((entries inc.log ++ [.received x m]) ++ es)) =
      sndState inc.agreed (proj (entries inc.log ++ [.received x m])))
    (hout : ∀ y, outstanding (sndState inc.agreed (proj (entries inc.log) ++ [.received x])) y =
      outstanding (sndState inc.agreed (proj (entries inc.log))) y)
    (noAck : acksNew inc.agreed (proj (entries inc.log)) x = false) :
    ResentSync row' inc' := by
  intro hf
  obtain ⟨range, bound, unsent, bit, flight⟩ := h (four hf)
  have snd : ∀ y, outstanding (sndState inc'.agreed inc'.proto) y =
      outstanding (sndState inc.agreed inc.proto) y := fun y => by
    change outstanding (sndState inc'.agreed (proj (entries inc'.log))) y =
      outstanding (sndState inc.agreed (proj (entries inc.log))) y
    rw [agreed, log, tailSnd, proj_snoc_received, hout]
  have hpos : ∀ y, timerResentPosition inc'.agreed (entries inc'.log) y =
      ((timerResentPosition inc.agreed (entries inc.log) y).1,
        (timerResentPosition inc.agreed (entries inc.log) y).2 &&
          outstanding (sndState inc.agreed (proj (entries inc.log))) y) := fun y => by
    rw [agreed, log, tailPositions, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
    dsimp only
    rw [hout, noAck]
    simp
  refine ⟨fun pos start finish live => ?_, ?_, ?_, ?_, ?_⟩
  · rw [snd] at live
    rw [hpos, resentEnd]
    rw [una] at start
    rw [smax] at finish
    show ((timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 &&
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat pos)) = _
    rw [live, Bool.and_true]
    exact range pos start finish live
  · rw [resentEnd, una, smax]; exact bound
  · rw [resentEnd, smax, iss]; exact unsent
  · rw [hpos]; exact bit.trans recovery.symm
  · intro t; rw [una, smax]; exact flight (recovery.mp t)

/-- Advancing SND.UNA ends the old retransmission stall and starts with no timeout count. -/
theorem timeouts_snoc_advancing_ack (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (y : UInt32) (advance : acksNew a (proj tr) x = true) :
    retransmissionTimeouts a (tr ++ [.received x m]) y = 0 := by
  let before := sndState a (proj tr)
  let after := sndState a (proj tr ++ [.received x])
  have moved : before.una ≠ after.una := by
    intro same
    change lt32 before.una after.una = true at advance
    rw [← same, TcpProtoSpec.SendStream.lt32_self] at advance
    cases advance
  have outstandingBefore : earliestOutstanding a (proj tr) = some before.una := by
    have step : after = sndStep a before (proj tr, .received x) :=
      TcpLayerTopDataUserHelpers.sndState_snoc _ _ _
    obtain ⟨iss, different⟩ : before.iss.isSome = true ∧ before.una ≠ before.nxt := by
      simp only [sndStep] at step
      split at step
      · rename_i receivedAck
        simp only [Bool.and_eq_true] at receivedAck
        have iss := receivedAck.2
        refine ⟨iss, fun same => ?_⟩
        have ackLe : (lt32 before.una x.seg.header.ack && le32 x.seg.header.ack before.nxt) = false := by
          rw [← same]
          cases lt : lt32 before.una x.seg.header.ack
          · rfl
          · have different : x.seg.header.ack ≠ before.una := by
              intro equal
              rw [equal, TcpProtoSpec.SendStream.lt32_self] at lt
              cases lt
            have reverse := TcpProtoSpec.SendStream.lt32_of_le32
              (show le32 before.una x.seg.header.ack = true by simp [le32, lt])
            simp [le32, reverse, different]
        apply moved
        rw [step]
        simp [ackLe]
      · exact (moved (by rw [step]; split <;> rfl)).elim
    unfold earliestOutstanding
    simp [before, iss, different]
  have differentOutstanding :
      earliestOutstanding a (proj (tr ++ [.received x m])) ≠ some before.una := by
    rw [proj_snoc_received]
    unfold earliestOutstanding
    dsimp only
    split
    · exact fun equal => moved (Option.some.inj equal).symm
    · simp
  have noDeferred : deferredRtoOrigin a (tr ++ [.received x m]) = none := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [outstandingBefore, differentOutstanding]
  have noOld (atNew : earliestRtoPosition a (tr ++ [.received x m]) = some y) :
      earliestRtoPosition a tr ≠ some y := by
    intro atOld
    have same : y = before.una := by
      unfold earliestRtoPosition at atOld
      rw [outstandingBefore] at atOld
      exact (Option.some.inj atOld).symm
    subst y
    unfold earliestRtoPosition at atNew
    rw [noDeferred] at atNew
    exact differentOutstanding (by simpa using atNew)
  by_cases atNew : earliestRtoPosition a (tr ++ [.received x m]) = some y
  · simp [retransmissionTimeouts_snoc_received, atNew,
      retransmissionTimeouts_of_no_position _ _ _ (noOld atNew)]
  · simp [retransmissionTimeouts_snoc_received, atNew]

/-- **Limited Transmit octets across an arrival.** An advancing ACK resets the
spec's count. Otherwise the native count is kept, or the arrival is a third
or later duplicate, or it opened a loss episode (`clear_limited_transmit` at
the third duplicate and at the SACK entry). An arrival that establishes the
connection has no Limited Transmit octets before it. -/
theorem limited_sync_received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (est : established inc'.agreed inc'.proto = true →
      established inc.agreed inc.proto = true ∨ limitedSent inc.agreed (entries inc.log) = 0)
    (limited : row.send_cold.limited_sent.val ≤ row'.send_cold.limited_sent.val ∨
      3 ≤ dupAcks inc'.agreed (entries inc'.log) ∨
      (lossEpisode inc'.agreed (entries inc'.log)).1.isSome = true)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val := by
  intro hf hest hep hdup
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have hls : limitedSent inc'.agreed (entries inc'.log) =
      limitedSent inc.agreed (entries inc.log ++ [.received x m]) := by
    rw [agreed, hlog, append_reaction_of_snoc _ (limitedSent_snoc_reaction inc.agreed) _ _ react]
  rw [hls]
  cases hack : acksNew inc.agreed (proj (entries inc.log)) x with
  | true =>
    unfold limitedSent
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hack]
  | false =>
    rw [limitedSent_snoc_received_old _ _ x m hack]
    have hdupPre : dupAcks inc.agreed (entries inc.log) < 3 := by
      have hd := hdup
      rw [agreed, hlog, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ react,
        dupAcks_snoc_received, hack] at hd
      simp only [Bool.false_eq_true, ite_false] at hd
      split at hd <;> omega
    have hepPre : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
      have he := hep
      rw [agreed, hlog] at he
      have := lossEpisode_none_of_append_reaction inc.agreed _ es react he
      rwa [lossEpisode_fst_snoc_received_old _ _ x m hack] at this
    rcases est hest with hestPre | hzero
    · rcases limited with hl | hl | hl
      · exact Nat.le_trans (h.limited_sync (four' hf) hestPre hepPre hdupPre) hl
      · omega
      · rw [hep] at hl; cases hl
    · rw [hzero]; exact Nat.zero_le _

theorem rto_append_reaction (a : Agreed) (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e)
    (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ es) = some y ∧
    ordinaryRtoStallSince a (tr ++ es) y = ordinaryRtoStallSince a tr y ∧
    retransmissionTimeouts a (tr ++ es) y = retransmissionTimeouts a tr y := by
  induction es generalizing tr with
  | nil => simp [hpos]
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    have hpos' : earliestRtoPosition a (tr ++ [e]) = some y := by
      rw [earliestRtoPosition_snoc_reaction a tr e qe, hpos]
    obtain ⟨h1, h2, h3⟩ := ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) hpos'
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, ordinaryRtoStallSince_snoc_reaction a tr e qe y hpos]
    · rw [h3, retransmissionTimeouts_snoc_reaction a tr e qe y hpos]

/-- **The retransmission origin after an advancing ACK.** An ACK that moves
the oldest outstanding octet starts a new stall at its arrival time with no
expiries counted; the native ACK processing sets `retry_since` to the arrival
clock and the count to zero (`arrive.rs`, the advance with data still
outstanding). -/
theorem retrans_origin_sync_advance {Bf Rn : Type} {row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {y : UInt32}
    (before : earliestOutstanding inc.agreed (proj (entries inc.log)) = some y)
    (after : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.received x]) =
      some (UInt32.ofNat row'.send.una.val))
    (moved : UInt32.ofNat row'.send.una.val ≠ y)
    (since : row'.retrans.retry_since.val = x.t) (count : row'.retrans.retransmissions.val = 0)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
    ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val))
        U8.max := by
  have hlog : entries inc'.log = ((entries inc.log) ++ [.received x m]) ++ es := by
    rw [log]; simp
  have hp := proj_snoc_received (entries inc.log) x m
  have horigin : deferredRtoOrigin inc.agreed ((entries inc.log) ++ [.received x m]) = none := by
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, before, after]
    simp [moved]
  have hpos1 : earliestRtoPosition inc.agreed ((entries inc.log) ++ [.received x m]) = some (UInt32.ofNat row'.send.una.val) := by
    simp only [earliestRtoPosition, hp, after, Option.some_or]
  have hstall : stalledSince inc.agreed ((entries inc.log) ++ [.received x m]) (UInt32.ofNat row'.send.una.val) = some x.t := by
    unfold stalledSince
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hp, TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding after,
      una_of_earliest before, una_of_earliest after]
    simp [Ne.symm moved]
  have hzero : retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row'.send.una.val) = 0 := by
    apply retransmissionTimeouts_of_no_position
    rw [show earliestRtoPosition inc.agreed (entries inc.log) = some y by
      simp only [earliestRtoPosition, before, Option.some_or]]
    intro h
    exact moved (Option.some.inj h).symm
  have hcount1 : retransmissionTimeouts inc.agreed ((entries inc.log) ++ [.received x m]) (UInt32.ofNat row'.send.una.val) = 0 := by
    rw [retransmissionTimeouts_snoc_received, hpos1, hzero]
    simp
  obtain ⟨p1, p2, p3⟩ := rto_append_reaction inc.agreed _ es react (UInt32.ofNat row'.send.una.val) hpos1
  rw [agreed, hlog, p1, p2, p3, hcount1, since, count]
  refine ⟨rfl, ?_, by simp⟩
  unfold ordinaryRtoStallSince
  simp [horigin, hstall]

/-- **The retransmission origin across a send with data outstanding.** A
send (new data or a retransmission) while SND.UNA is outstanding keeps the
oldest position, its ordinary origin and its count; the native send keeps
`retry_since` and the count when the retransmission timer is running. -/
theorem retrans_origin_sync_sent_flight {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Tx} {m : SendMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (flight : row.send.una.val < row.send.max.val)
    (after : earliestOutstanding inc.agreed (proj (entries inc.log) ++ [.sent x]) =
      some (UInt32.ofNat row.send.una.val))
    (una : row'.send.una = row.send.una)
    (since : row'.retrans.retry_since = row.retrans.retry_since)
    (count : row'.retrans.retransmissions = row.retrans.retransmissions)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .sent x m :: es)
    (quiet : ∀ e ∈ es, Quiet e) :
    HasFourTuple row'.state →
    earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
    ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val))
        U8.max := by
  intro hf
  obtain ⟨hpos, hsince, hcount⟩ := h.retrans_origin_sync (four' hf) flight
  have hlog : entries inc'.log = (entries inc.log ++ [.sent x m]) ++ es := by
    rw [log]; simp
  have hp := proj_snoc_sent (entries inc.log) x m
  have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.sent x m]) =
      some (UInt32.ofNat row.send.una.val) := by
    simp only [earliestRtoPosition, hp, after, Option.some_or]
  have hord : ordinaryRtoStallSince inc.agreed (entries inc.log ++ [.sent x m])
      (UInt32.ofNat row.send.una.val) = some row.retrans.retry_since.val := by
    rcases rto_position_cases inc.agreed (entries inc.log) _ hpos with _ | ⟨o, ho, hseq⟩
    · rw [ordinary_eq] at hsince ⊢
      rw [deferredRtoOrigin_snoc_plain _ _ x m (isWindowProbe_false_of_position hpos1)]
      exact or_keep hsince (stalledSince_sent_keep _ _ x m _)
    · rw [ordinary_of_origin inc.agreed _ _ _ o ho hseq
        (deferredRtoOrigin_snoc_plain _ _ x m (isWindowProbe_false_of_position hpos1))]
      exact hsince
  have hcnt : retransmissionTimeouts inc.agreed (entries inc.log ++ [.sent x m])
      (UInt32.ofNat row.send.una.val) =
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
    rw [retransmissionTimeouts_snoc_other _ _ _ (.sent x m) (by intro t hh; cases hh)
      (by intro r n hh; cases hh), hpos1]
    simp
  obtain ⟨p1, p2, p3⟩ := rto_append_quiet inc.agreed _ es quiet _ hpos1
  rw [agreed, hlog, una, since, count, p1, p2, p3, hord, hcnt]
  exact ⟨rfl, rfl, hcount⟩

theorem rtoRecoveryPoint_snoc_received (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) :
    rtoRecoveryPoint a (tr ++ [.received x m]) =
      match rtoRecoveryPoint a tr with
      | none => none
      | some rp =>
        if acksNew a (proj tr) x && le32 rp (sndState a (proj (tr ++ [.received x m]))).una
        then none
        else rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- **The post-RTO RecoveryPoint across an arrival.** The point clears once
SND.UNA reaches it; while it stands native `recover` is kept (`recover`:
neither fast retransmit nor a SACK entry can start below it). -/
theorem rto_sync_received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (mono : row.send.una.val ≤ row'.send.una.val) (una_le : row'.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
      row'.congestion.recover = row.congestion.recover)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val := by
  intro hf hsyn rp hrp
  rw [iss, smax] at hsyn
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  rw [agreed, hlog, append_reaction_of_snoc _ (rtoRecoveryPoint_snoc_reaction inc.agreed) _ _ react,
    rtoRecoveryPoint_snoc_received, proj_snoc_received] at hrp
  cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
  | none => rw [hr0] at hrp; cases hrp
  | some r0 =>
    rw [hr0] at hrp
    dsimp only at hrp
    obtain ⟨hE, h1, h2⟩ := h.rto_sync (four' hf) hsyn r0 hr0
    have hrec := recover (by rw [hr0]; exact Option.some_ne_none r0)
    by_cases hc : (acksNew inc.agreed (proj (entries inc.log)) x &&
        le32 r0 (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hrp; cases hrp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hrp
      cases hrp
      rw [hrec, smax]
      refine ⟨hE, ?_, h2⟩
      by_contra hgt
      apply hc
      have hack : acksNew inc.agreed (proj (entries inc.log)) x = true := by
        unfold acksNew
        rw [hu, hu']
        exact lt32_ofNat (by omega) (by omega)
      rw [hack, hE, hu', Bool.true_and]
      unfold le32
      by_cases heq : row.congestion.recover.val + 1 = row'.send.una.val
      · rw [heq]; simp
      · rw [lt32_ofNat (by omega) (by omega), Bool.or_true]

/-- **The post-RTO RecoveryPoint across a send.** A send changes neither the
point nor SND.UNA nor `recover`, and does not lower SND.MAX. A send before
our SYN is sent has no point yet (`pre`). -/
theorem rto_sync_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Tx} {m : SendMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row.send.max.val ≤ row'.send.max.val)
    (recover : row'.congestion.recover = row.congestion.recover)
    (pre : row.send.iss.val < row.send.max.val ∨
      rtoRecoveryPoint inc.agreed (entries inc.log) = none)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .sent x m :: es)
    (quiet : ∀ e ∈ es, Quiet e) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val := by
  intro hf _ rp hrp
  have hlog : entries inc'.log = (entries inc.log ++ [.sent x m]) ++ es := by
    rw [log]; simp
  have hsent : rtoRecoveryPoint inc.agreed (entries inc.log ++ [.sent x m]) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [agreed, hlog, append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ quiet,
    hsent] at hrp
  rcases pre with hsyn | hnone
  · obtain ⟨hE, h1, h2⟩ := h.rto_sync (four' hf) hsyn rp hrp
    rw [una, recover]
    exact ⟨hE, h1, by omega⟩
  · rw [hnone] at hrp; cases hrp

/-- A step that keeps the recovery state and the SYNs sent. -/
theorem synResentTimeout_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowRecovery row inc) (synSent : row'.state = .SynSent → row.state = .SynSent)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (syns : ourSyns inc'.proto = ourSyns inc.proto) :
    row'.state = .SynSent → 1 < ((ourSyns inc'.proto).filter (·.isInitialSyn)).length →
      row'.congestion.recovery = .Timeout := by
  intro hst more
  rw [syns] at more
  rw [recovery]
  exact h.syn_resent_timeout (synSent hst) more

#print axioms RowRecovery.newreno
#print axioms RowRecovery.retry
#print axioms RowRecovery.of_idle
#print axioms RowRecovery.of_presyn
#print axioms limited_sync_received
#print axioms retrans_origin_sync_advance
#print axioms retrans_origin_sync_sent_flight
#print axioms RowRecovery.rtoStrict
#print axioms RowRecovery.newrenoNone
#print axioms rto_sync_received
#print axioms rto_sync_sent
#print axioms RowRecovery.retryDeferred
#print axioms ourSyns_snoc_quiet
#print axioms synResentTimeout_of_same

/-- Karn's clause over a step that keeps the marker, SND.UNA, SND.MAX and the
timestamp option, and appends one entry that is no send (`karnUnsampled_frame`). -/
theorem karnUnsampled_snoc {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : Entry Msg} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps) (karn : row'.karn = row.karn)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [e])
    (he : ∀ z m, e ≠ .sent z m)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) : KarnUnsampled row' inc' :=
  karnUnsampled_frame old four stamps (fun act => by rw [karn]; exact ⟨act, rfl⟩) (Nat.le_of_eq (by rw [una]))
    (Nat.le_of_eq (by rw [smax])) agreed log (flag := flag) (fun e' he' => by
      rw [List.mem_singleton] at he'
      rw [he']
      exact he)

#print axioms karnUnsampled_snoc

/-- **Karn's clause over a send** (`output.rs` `sent_karn`, RFC 6298 section 3). With
Timestamps off, a send `tx` from stream position `seq` is one of:
* a retransmission (below SND.MAX), which clears the marker: it retransmits an outstanding
  position (`retx`), so it settles every earlier send, and it is not itself sent once
  (`notOnce`);
* a send that keeps the marker, of new data only (`newOnly`) when it occupies sequence space
  and with an active marker whose end is at most SND.MAX (`markEnd`);
* a send of new data that starts the marker on itself: the new marker's last octet is one
  the send occupies. -/
theorem karnUnsampled_sent {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} {seq : Nat} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (una : row'.send.una = row.send.una)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more])
    (karn : row'.agreed.stamps = .Off →
      (seq < row.send.max.val ∧
          (∃ y', retransmits inc.agreed (proj (entries inc.log)) tx.seg y' = true) ∧
          ¬ sentOnce inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length tx) ∨
        (row'.karn = row.karn ∧ (0 < tx.seg.segLen → row.karn.active = true) ∧
          (∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies tx.seg (UInt32.ofNat y) = true → row.send.max.val ≤ y)) ∨
        (row.karn.active = false ∧ row'.karn.active = true ∧
          occupies tx.seg (UInt32.ofNat (row'.karn.seq.val - 1)) = true))
    (markEnd : row.karn.active = true → row.karn.seq.val ≤ row.send.max.val)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    KarnUnsampled row' inc' := by
  intro f off i s n his hck hss hsoi hlen hne
  have hcase := karn off
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hlt : i < (entries inc.log ++ [Entry.sent tx more]).length :=
    (List.getElem?_eq_some_iff.mp his).1
  simp only [List.length_append, List.length_singleton] at hlt
  rcases Nat.lt_or_ge i (entries inc.log).length with hilt | hige
  · -- an earlier send
    rw [List.getElem?_append_left hilt] at his
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
    have hsoi' := sentOnce_of_snoc hilt hsoi
    have hne' : ¬ KarnEv inc.agreed (entries inc.log) i := fun e => hne (e.append _)
    obtain ⟨act, hy⟩ := old (four f) off i s n his (by rw [flag]; exact hck) hss hsoi' hlen hne'
    rcases hcase with ⟨_, ⟨y', hy'⟩, _⟩ | ⟨kept, _⟩ | ⟨idle, _⟩
    · exfalso
      apply hne
      refine Or.inr ⟨(entries inc.log).length, .sent tx more, hilt,
        by simp only [List.length_append, List.length_singleton]; omega, by simp, y', ?_⟩
      rw [List.take_left' rfl]
      exact hy'
    · refine ⟨by rw [kept]; exact act, fun y hy1 hy2 hyocc hlt' => ?_⟩
      rw [kept] at hlt' ⊢
      rw [una] at hy1
      exact hy y hy1 (Nat.lt_of_lt_of_le hlt' (markEnd act)) hyocc hlt'
    · rw [idle] at act; cases act
  · -- the new send
    have hieq : i = (entries inc.log).length := by omega
    subst hieq
    have last : (entries inc.log ++ [Entry.sent tx more])[(entries inc.log).length]? =
        some (.sent tx more) := by simp
    rw [last] at his
    simp only [Option.some.injEq, Entry.sent.injEq] at his
    obtain ⟨rfl, rfl⟩ := his
    rcases hcase with ⟨_, _, notOnce⟩ | ⟨kept, active, newOnly⟩ | ⟨_, act', occ⟩
    · exact absurd hsoi notOnce
    · have act := active hlen
      refine ⟨by rw [kept]; exact act, fun y hy1 hy2 hyocc hlt' => ?_⟩
      have h1 := newOnly y hy1 hy2 hyocc
      rw [kept] at hlt'
      have h2 := markEnd act
      omega
    · exact ⟨act', fun _ _ _ _ _ => occ⟩

#print axioms karnUnsampled_sent

/-- Reaction entries (quiet entries and loss detections) are calm while `y` stays the oldest
RTO position. -/
theorem Calm.of_reaction {a : Agreed} {tr es : List (Entry Msg)} (r : ∀ e ∈ es, Reaction e) :
    Calm a tr es := by
  have rt : ∀ n, ∀ e ∈ es.take n, Reaction e := fun n e he => r e (List.mem_of_mem_take he)
  exact ⟨fun n => append_reaction_of_snoc (fun tr => sndState a (proj tr))
      (fun tr e q => sndState_snoc_reaction a tr e q) _ _ (rt n),
    fun e he x m h _ => (r e he).not_received x m h,
    fun n => append_reaction_of_snoc _ (deferredRtoOrigin_snoc_reaction a) _ _ (rt n),
    fun y hpos n => ⟨(rto_append_reaction a tr _ (rt n) y hpos).1,
      (rto_append_reaction a tr _ (rt n) y hpos).2.1⟩⟩

/-- `FastGate` across a step that keeps what `TailKeep` reads, the resend owed and the
`COLD_LIMITED` bit, against the same log. -/
theorem FastGate.of_tailKeep {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : FastGate row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent) (k : TailKeep row row')
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) : FastGate row' inc :=
  h.of_same four state (by rw [k.send]) (by rw [k.send]) (by rw [k.cong]) (by rw [k.cong])
    (by rw [k.cong]) (by rw [k.agreed]) resend (by rw [k.cold]) (by rw [k.cold]) (by rw [k.cold])
    (by rw [k.cold]) (fun _ _ he => ⟨he, id⟩) limited

#print axioms karnUnsampled_snoc
end TcpLayerTopRowRecovery
