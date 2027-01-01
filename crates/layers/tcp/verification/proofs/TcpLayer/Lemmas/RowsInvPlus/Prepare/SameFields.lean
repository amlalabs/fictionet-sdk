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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopRowsInvPlusPrepare: RowRecords from the same row fields -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

/-! ## Section 3: Unconditional `Layer.deferred` on `Prepared.Row at_` -/

section RowDeferredPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-- Transfer `RowRecords` across two rows sharing all read fields and monotone `now`. -/
theorem rowRecords_of_same_fields {r0 r1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowRecords deviceMtu (runsLaw laws) r0 inc)
    (hstate : r1.state = r0.state)
    (hnow : r0.now.val ≤ r1.now.val)
    (hsend : r1.send = r0.send)
    (hcong : r1.congestion = r0.congestion)
    (hscold : r1.send_cold = r0.send_cold)
    (hret : r1.retrans = r0.retrans)
    (hkarn : r1.karn = r0.karn)
    (hrtt : r1.rtt = r0.rtt)
    (hls : r1.incarnation.last_send = r0.incarnation.last_send)
    (hag : r1.agreed = r0.agreed)
    (hends : r1.ends = r0.ends)
    (hkams : r1.keep_alive_ms = r0.keep_alive_ms)
    (hpu : r1.probes_unanswered = r0.probes_unanswered)
    (_hecn_en : r1.ecn.enabled = r0.ecn.enabled)
    (hecn_ece : r1.ecn.ece_owed = r0.ecn.ece_owed)
    (hchal : r1.challenge = r0.challenge)
    (hpa : r1.probe_answered = r0.probe_answered)
    (hrecv : r1.recv = r0.recv)
    (hrcold : r1.recv_cold = r0.recv_cold)
    (hsacked : r1.sacked = r0.sacked)
    (hack_ss : r1.state = .SynSent → r1.timers.ack = seq.FAR)
    (hhold_ss : r1.state = .SynSent → r1.ecn.timer_hold = false)
    (hopen : r1.opened = r0.opened)
    (hftw : r1.reopen.from_tw = r0.reopen.from_tw)
    (hfao : FinAckOwed r0 → FinAckOwed r1)
    (hlastAck : r1.last_ack_sent = r0.last_ack_sent)
    (hoffer : TcpLayerUser.connSynTimestampOffer r1 = TcpLayerUser.connSynTimestampOffer r0)
    (hbuf : r1.send_buffer = r0.send_buffer)
    (horigin : TcpLayerTopRowRecovery.DeferredOriginRowInv r0 inc →
      TcpLayerTopRowRecovery.DeferredOriginRowInv r1 inc)
    (hsince : TcpLayerTopRowRecovery.UnaSinceFar r0 → TcpLayerTopRowRecovery.UnaSinceFar r1)
    (hackm : r0.ack_owed = true → r1.ack_owed = true)
    (hred : r1.ecn.reduced_until = r0.ecn.reduced_until)
    (hisn : r1.isn = r0.isn)
    (hrto : TcpLayerTopRowReads.RtoArmed r0 → TcpLayerTopRowReads.RtoArmed r1)
    (hhold : r0.ecn.timer_hold = false → r1.ecn.timer_hold = false := by exact id)
    (hsynTimers : TcpLayerTopRowReads.SynTimersQuiet r0 → TcpLayerTopRowReads.SynTimersQuiet r1 := by
      exact fun o => TcpLayerTopRowReads.synTimersQuiet_of_same o rfl rfl (fun _ => rfl) rfl)
    (hresend : r1.incarnation.resend = r0.incarnation.resend ∨ r1.incarnation.resend = .No := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hlim : (r0.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (r1.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h)
    (hreports : r1.settings.reports = r0.settings.reports := by rr_keep)
    (hroundResend : established inc.agreed inc.proto = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true →
      r0.congestion.recovery = .Fast → r0.congestion.repair = .Partial →
      r1.incarnation.resend = r0.incarnation.resend := by intros; rfl)
    (hiw : (r1.cold_mask.val &&& conn.COLD_IW.val) =
      (r0.cold_mask.val &&& conn.COLD_IW.val) := by rfl)
    (hearly : r1.early = r0.early := by rr_keep)
    (hchosen : r1.incarnation.isn_chosen_at = r0.incarnation.isn_chosen_at := by rr_keep)
    (hackOrigin : r1.ack_owed = true → r0.ack_owed = true ∨ r0.timers.ack ≠ seq.FAR := by
      intro owed; exact Or.inl owed)
    (htimer : TcpLayerTopRowRecovery.TimerStart r0 inc → TcpLayerTopRowRecovery.TimerStart r1 inc := by timer_keep)
    (holdStart : TcpLayerTopRowRecovery.HoldStart r0 inc → TcpLayerTopRowRecovery.HoldStart r1 inc := by hold_keep)
    (hflight : r1.flight = r0.flight := by rr_keep) :
    RowRecords deviceMtu (runsLaw laws) r1 inc := by
  obtain ⟨hrec0, hrd0, hpath0, hsack0⟩ := h
  have hft : HasFourTuple r1.state ↔ HasFourTuple r0.state := by rw [hstate]
  have answered : TcpLayerTopRowRecovery.RPart.probeAnswered.Same r0 r1 := hpa
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine TcpLayerTopRowRecovery.rowRecovery_frame hrec0
      [.state, .sendIss, .sendNext, .sendWindow, .recover, .limitedSent, .retryClock, .handoff, .stamps, .karn, .rtt, .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair, .sackAgreed, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit, .resend, .sendBufLen, .iwBit] (by rr_parts_by [hstate, hsend, hscold, hcong, hret, hreports, hflight])
      [.newreno_sync, .limited_sync, .retrans_origin_sync, .rto_sync, .handoff_sync, .syn_resent_timeout, .karn_unsampled, .rto_est_sync, .last_send_sync, .deferred_origin, .una_since_far, .flight_cover, .resent_sync, .dup_idle, .fast_gate, .go_back, .go_back_pending, .rxt_high, .lost_owed] (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f) ?_
    rr_fields
    case r1 =>
      exact hrec0.r1.of_same hft.mp (answered := TcpEffect.resendAnswered_frame hpa hsend)
    case newreno_sync =>
      exact fun hf hs => by
          rw [hsend, hcong]; rw [hsend] at hs; exact hrec0.newreno_sync (hft.mp hf) hs
    case limited_sync =>
      exact fun hf he hl hd => by
          rw [hscold]; exact hrec0.limited_sync (hft.mp hf) he hl hd
    case retrans_origin_sync =>
      exact fun hf hfl => by
          rw [hsend, hret]; rw [hsend] at hfl; exact hrec0.retrans_origin_sync (hft.mp hf) hfl
    case rto_sync =>
      exact fun hf hs => by
          rw [hsend, hcong]; rw [hsend] at hs; exact hrec0.rto_sync (hft.mp hf) hs
    case handoff_sync =>
      exact fun hf heq => by
          rw [hsend, hret]; rw [hsend] at heq; exact hrec0.handoff_sync (hft.mp hf) heq
    case syn_resent_timeout =>
      exact fun hss => by
          rw [hcong]; rw [hstate] at hss; exact hrec0.syn_resent_timeout hss
    case karn_unsampled =>
      exact by
          unfold KarnUnsampled at *
          intro hf hstamps
          rw [hag] at hstamps
          rw [hkarn, hsend]
          exact hrec0.karn_unsampled (hft.mp hf) hstamps
    case rto_est_sync =>
      exact by
          unfold RtoEst at *
          intro hf; rw [hrtt]; exact hrec0.rto_est_sync (hft.mp hf)
    case last_send_sync =>
      exact by
          unfold LastSendLe at *
          intro hf; rw [hls]; exact hrec0.last_send_sync (hft.mp hf)
    case deferred_origin =>
      exact fun hf => horigin (hrec0.deferred_origin (hft.mp hf))
    case una_since_far =>
      exact hsince hrec0.una_since_far
    case timer_start => exact htimer hrec0.timer_start
    case hold_start => exact holdStart hrec0.hold_start
    case flight_cover =>
      exact TcpLayerTopRowRecovery.flightCover_of_same hrec0.flight_cover hft.mp hsend
          (by rw [hscold]) rfl ⟨[], (List.append_nil _).symm⟩
    case resent_sync =>
      exact hrec0.resent_sync.of_same hft.mp (by rw [hsend]) (by rw [hsend]) (by rw [hsend])
          (by rw [hscold]) (by rw [hcong]) (fun _ => rfl) (fun _ => rfl)
    case dup_idle =>
      exact fun hf hu => by rw [hsend] at hu; exact hrec0.dup_idle (hft.mp hf) hu
    case fast_gate =>
      exact TcpLayerTopRowRecovery.FastGate.of_same_or_no hrec0.fast_gate hft.mp
          (by rw [hstate]) (by rw [hsend]) (by rw [hsend]) (by rw [hcong]) (by rw [hcong])
          (by rw [hcong]) (by rw [hag]) hresend (by rw [hscold]) (by rw [hscold]) (by rw [hscold])
          (by rw [hscold]) (fun _ _ he => ⟨he, id⟩) hlim
    case spec_round =>
      intro four est episode fast
      rw [hcong] at fast
      obtain ⟨sack, partialRounds⟩ := hrec0.spec_round (hft.mp four) est episode fast
      rw [hcong, hsend, hscold]
      exact ⟨sack, fun repair => by
        rw [hroundResend est episode fast repair]
        exact partialRounds repair⟩
    case recover_cover =>
      exact hrec0.recover_cover.of_same hft.mp (by rw [hsend]) (by rw [hsend]) (by rw [hcong]) rfl []
        (List.append_nil _).symm (by simp)
    case go_back =>
      exact hrec0.go_back.of_same hft.mp hsend rfl [] (List.append_nil _).symm (by simp)
    case go_back_pending =>
      exact hrec0.go_back_pending.of_same hft.mp hsend rfl []
          (List.append_nil _).symm (by simp) rfl (.of_eq rfl rfl)
    case lost_owed =>
      exact by
        rcases hresend with e | e
        · exact hrec0.lost_owed.of_same hft.mp (by rw [hsend]) (by rw [hsend]) e (by rw [hcong])
        · exact TcpLayerTopRowRecovery.LostFast.of_not_lost (by rw [e]; nofun)
    case iw_count =>
      exact hrec0.iw_count.of_same hft.mp
        (by rw [hsend]) (by rw [hsend]) (by rw [hsend]) (by rw [hsend])
        (by rw [hbuf]) hiw (by rw [hscold]) (by rw [hcong]) (by rw [hcong]) (by rw [hcong])
        (TcpLayerTopRowIwCount.IwLogKept.rfl inc)
    case lt_credit =>
      exact hrec0.lt_credit.of_same hft.mp (by rw [hscold]) (TcpLayerTopRowIwCount.LtLogKept.rfl inc)
  · refine TcpLayerTopRowReads.RowReads.frame hrd0
      ([.timersAck, .ackOwed, .timersRetransmit] ++ TcpLayerTopRowReads.unreadParts)
      (by
        parts_by [hstate, hnow, hsend, hcong, hscold, hret, hrtt, hag, hkams, hpu, hrecv, hrcold,
          hpa, hopen, hftw, hlastAck, hoffer, hbuf, hearly])
      [.ecnHold, .persist, .resend] (by xparts_by [hret, hchal, hisn, hchosen, hscold, hecn_ece, hred])
      TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
      TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case timer_resend_cursor =>
      intro f t
      rw [hcong] at t
      obtain ⟨owed, rxt⟩ := hrd0.timer_resend_cursor (hft.mp f) t
      rw [hsend, hscold]
      refine ⟨?_, rxt⟩
      rcases hresend with e | e
      · rw [show r1.resend = r0.resend from e]; exact owed
      · exact .inl e
    case iss_guard =>
      intro st hu
      rw [hstate] at st
      rw [hsend] at hu
      obtain ⟨h1, h2, h2w⟩ := hrd0.iss_guard st hu
      refine ⟨hhold h1, fun hc => ?_, fun hm hc => ?_⟩
      · rw [hcong] at hc
        rw [hred, hsend]
        exact h2 hc
      · rw [hcong] at hc
        rw [hred, hsend]
        exact h2w (by rw [← hsend]; exact hm) hc
    case syn_sent =>
      intro hss
      have hss0 : r0.state = .SynSent := hstate ▸ hss
      have sf0 := hrd0.syn_sent hss0
      exact
        { ack_far := hack_ss hss
          unacked_zero := by rw [hrecv]; exact sf0.unacked_zero
          urgent_clear := by rw [hrcold]; exact sf0.urgent_clear
          no_kept_fin := by rw [hrecv, hrcold]; exact sf0.no_kept_fin
          no_owed := sf0.no_owed
          ts_bytes_zero := by rw [hscold]; exact sf0.ts_bytes_zero
          ts_bytes_at_le := by rw [hscold]; exact le_trans sf0.ts_bytes_at_le hnow
          prev_loss_zero := by rw [hscold]; exact sf0.prev_loss_zero
          ece_clear := by rw [hecn_ece]; exact sf0.ece_clear
          hold_clear := hhold_ss hss
          early_far := by rw [hrcold]; exact sf0.early_far
          bytes_zero := sf0.bytes_zero
          stamps_off := by rw [hag]; exact sf0.stamps_off
          probe_far := by rw [hret]; exact sf0.probe_far
          our_syn := TcpLayerTopRowReads.ourSynIss_of_send sf0.our_syn hsend
          ecn_off := by rw [hag]; exact sf0.ecn_off
          active := by rw [hopen]; exact sf0.active
          recover_iss := by rw [hcong, hsend]; exact sf0.recover_iss
          handoff_sent := by rw [hsend, hret]; exact sf0.handoff_sent
          not_fast := by rw [hcong]; exact sf0.not_fast
          unsent_ts_offer := by rw [hsend, hscold]; exact sf0.unsent_ts_offer
          rewound_timeout := by rw [hsend, hcong]; exact sf0.rewound_timeout
          limited_credit_zero := by rw [hscold]; exact sf0.limited_credit_zero }
    case fin_ack_owed => exact hfao hrd0.fin_ack_owed
    case synack_ack =>
      exact TcpLayerTopRowReads.synAckAck_of_timer hrd0.synack_ack hrd0.syn_timers_quiet hstate rfl
        (congrArg (·.max) hsend) (congrArg (·.iss) hsend) hackm (congrArg (·.una) hsend)
        (congrArg (·.first_syn_ack) hscold) hackOrigin
    case seat_reads =>
      exact TcpLayerTopRowReads.seatReads_of_same hrd0.seat_reads hstate
        (congrArg (·.max) hsend) (congrArg (·.iss) hsend) hred hisn
        (congrArg (·.first_handoff) hret) (by rw [hcong]; exact id) (fun _ _ _ h l => ⟨hhold h, l⟩)
    case rto_armed => exact hrto hrd0.rto_armed
    case syn_recv_unheld => exact fun st => hhold (hrd0.syn_recv_unheld (hstate ▸ st))
    case syn_timers_quiet => exact hsynTimers hrd0.syn_timers_quiet
  · exact hpath0.of_same (fun f t => ⟨hft.mp f, by rw [hstate] at t; exact t⟩) (by rw [hends])
      (by rw [hscold]) (by rw [hcong]) (by rw [hag]) (fun _ => rfl) (sm := by rw [hag]) (ss := fun h => by rwa [hstate] at h)
      (tw := TcpLayerTopRowPath.RowPathCong.tw_same hstate)
  · exact hsack0.of_same_hist (waits := hstate.trans) hft.mp hsacked (fun _ _ => rfl) (congrArg (·.una) hsend)
      (Nat.le_of_eq (by rw [hsend])) (by
        rcases hresend with hr | hr
        · exact hsack0.first_owed.frame (es := []) hft.mp
            (fun hf => by
              change r1.incarnation.resend = .First at hf
              change r0.incarnation.resend = .First
              rw [← hr]; exact hf)
            (by rw [hcong]) (by rw [hsend])
            (fun hm => by rw [hsend] at hm; exact hm) (fun _ => by rw [hsend]) (by rw [hscold]) hsacked
            (by rw [hcong]) rfl (List.append_nil _).symm (fun _ hm => nomatch hm)
            (by rw [List.append_nil])
        · exact TcpLayerTopRowSack.FirstOwed.of_not_first (by
            change r1.incarnation.resend ≠ .First
            rw [hr]; intro h; cases h))
      (fun four => by rw [hscold]; exact hsack0.sack_dups_le (hft.mp four))
      (Nat.le_of_eq (congrArg (fun sc => sc.sack_dups.val) hscold))
      fun old => old.of_same (.of_state hstate) hsend (congrArg (·.rxt) hscold) hsacked

end RowDeferredPlus

end TcpLayerTopRowsInvPlusPrepare
