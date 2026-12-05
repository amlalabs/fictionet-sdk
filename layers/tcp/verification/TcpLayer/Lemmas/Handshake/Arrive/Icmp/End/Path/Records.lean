import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.ArriveIcmpPathMtuNoReduceRecords
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.PmtuCmssPos
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce.PmtuNoReducePmtuOk
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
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
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the row records of the path cut and the branch without a reduction -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

set_option warningAsError false in
/-- SCAFFOLD (CLAUDE-reverse-ecn Round 16): `RowReads.iss_guard` across a path MTU cut. At
SND.UNA = ISS the cut follows `PathMtuWindow` (at most one SMSS stays so; above one SMSS becomes
`min cwnd (initialWindow cmss)`), the data end and marker are kept. NEEDS `0 < cmss` (icmp.rs
`room > ip + 20 + options`): false as stated for `cmss = 0`.
Witness: tests/falsify_rest.rs `iss_guard`. -/
theorem issGuard_of_path_cut {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    {pmss smss cmss cwnd : U64} {owes : Bool}
    (old : TcpLayerTopRowReads.IssGuard row)
    (ha_shape : after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.send_cold := { row.send_cold with path_mss := pmss },
      incarnation.congestion := { row.congestion with cwnd := cwnd, mss := cmss } })
    (hwin : row.state = .SynReceived ∨ row.send.una = row.send.iss → PathMtuWindow row cmss cwnd)
    (hcmle : cmss.val ≤ row.congestion.mss.val)
    (hcpos : cmss.val < row.congestion.mss.val → 0 < cmss.val) :
    TcpLayerTopRowReads.IssGuard after := by
  subst ha_shape
  intro st hu
  obtain ⟨hold, guard, wait⟩ := old st hu
  exact ⟨hold, fun hle => guard ((hwin (Or.inr hu)).small_of_small hcmle (Or.inr hu) hcpos hle),
    fun hm hle => wait hm ((hwin (Or.inr hu)).small_of_small hcmle (Or.inr hu) hcpos hle)⟩

/-- The row records across the native path-MTU cut of a matched ICMP `TooBig`: the
row's path MSS, send MSS, congestion window and congestion MSS change, `owes` may be
set, and the log gains `.wire (.pathMtuReduced t n)`, given the learned path of the
new row against the new log. -/
theorem rowRecords_of_path_cut {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t n : Nat} {pmss smss cmss cwnd : U64} {owes : Bool}
    (hr0 : TcpLayerTopRowsInvPlus.RowRecords lwE row inc)
    (ha_shape : after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.send_cold := { row.send_cold with path_mss := pmss },
      incarnation.congestion := { row.congestion with cwnd := cwnd, mss := cmss } })
    (hmss : row.agreed.send_mss = row.congestion.mss → smss = cmss)
    (hag' : inc'.agreed = inc.agreed)
    (hent' : entries inc'.log = entries inc.log ++ [.wire (.pathMtuReduced t n)])
    (hpath' : TcpLayerTopRowPath.RowPathCong after inc')
    (hwin : row.state = .SynReceived ∨ row.send.una = row.send.iss → PathMtuWindow row cmss cwnd)
    (hcmle : cmss.val ≤ row.congestion.mss.val)
    (hcwle : cwnd.val ≤ row.congestion.cwnd.val)
    (hcpos : cmss.val < row.congestion.mss.val → 0 < cmss.val)
    (hfloor : row.congestion.mss.val ≤ row.congestion.cwnd.val → cmss.val ≤ cwnd.val)
    (honeSegment : row.send.una.val = row.send.iss.val + 1 →
      row.congestion.cwnd.val ≤ row.congestion.mss.val → cwnd.val ≤ cmss.val)
    (hsent : row.send.max ≠ row.send.iss) :
    TcpLayerTopRowsInvPlus.RowRecords lwE after inc' := by
  set e : Entry Msg := .wire (.pathMtuReduced t n)
  set ev : Event := .pathMtuReduced t n
  have hproto' : inc'.proto = inc.proto ++ [ev] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [ev]
    rw [hent']; unfold proj; rw [List.filterMap_append]; rfl
  have hq_ev : TcpProtoSpec.Progress.Quiet ev := ⟨rfl, rfl⟩
  obtain ⟨hrec0, hrd0, -, hsack0⟩ := hr0
  have hsnd_eq : sndState inc.agreed inc'.proto = sndState inc.agreed inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.sndState_quiet hq_ev inc.proto inc.agreed
  have heo_eq : earliestOutstanding inc.agreed inc'.proto = earliestOutstanding inc.agreed inc.proto := by
    unfold earliestOutstanding; rw [hsnd_eq]
  have htxs_eq : txs inc'.proto = txs inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.txs_quiet hq_ev inc.proto
  have hos_eq : ourSyns inc'.proto = ourSyns inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.ourSyns_quiet hq_ev inc.proto
  have hps_eq : peerSyn inc'.proto = peerSyn inc.proto := by
    rw [hproto']; exact TcpProtoSpec.Progress.peerSyn_quiet hq_ev inc.proto
  have hest_eq : established inc.agreed inc'.proto = established inc.agreed inc.proto := by
    unfold established; rw [hps_eq, hsnd_eq]
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [hent']
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have herp_eq : earliestRtoPosition inc.agreed (entries inc'.log) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    show (earliestOutstanding inc.agreed inc'.proto).or
      ((deferredRtoOrigin inc.agreed (entries inc'.log)).map (·.seq)) = _
    rw [heo_eq, hdef_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `RowRecovery after inc'`
    refine TcpLayerTopRowRecovery.rowRecovery_frame hrec0
      [.state, .sendIss, .sendNext, .sendWindow, .recover, .limitedSent, .retryClock, .handoff, .stamps, .karn, .rtt, .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair, .sackAgreed, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit, .cwnd, .mss] (by rr_parts_by [ha_shape])
      [.una_since_far, .rxt_high, .lost_owed] (TcpLayerTopRowRecovery.RFld.logKept_nosent hag' [e] hent' (by simp [e])) ?_
    rr_fields
    case r1 =>
      have hq_after : sndState inc.agreed (proj (entries inc.log ++ [e])) =
          sndState inc.agreed inc.proto := by
        rw [← hent']; exact hsnd_eq
      have hdef_snoc : deferredRtoOrigin inc.agreed (entries inc.log ++ [e]) =
          deferredRtoOrigin inc.agreed (entries inc.log) := by rw [← hent']; exact hdef_eq
      have hord : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
          ordinaryRtoStallSince inc.agreed (entries inc.log ++ [e]) y =
            ordinaryRtoStallSince inc.agreed (entries inc.log) y := by
        intro y hpos
        rcases TcpLayerTopRowRecovery.rto_position_cases _ _ y hpos with hout | ⟨o, ho, hseq⟩
        · have hst : stalledSince inc.agreed (entries inc.log ++ [e]) y =
              stalledSince inc.agreed (entries inc.log) y := by
            unfold stalledSince
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [e]
            change (if outstanding (sndState inc.agreed (proj (entries inc.log ++ [e]))) y
              then stalledSince inc.agreed (entries inc.log) y else none) = _
            rw [hq_after]
            change outstanding (sndState inc.agreed (proj (entries inc.log))) y = true at hout
            rw [show inc.proto = proj (entries inc.log) from rfl, hout]; rfl
          unfold ordinaryRtoStallSince
          rw [hdef_snoc, hst]
        · exact TcpLayerTopRowRecovery.ordinary_of_origin _ _ _ y o ho hseq hdef_snoc
      have hpos_snoc : earliestRtoPosition inc.agreed (entries inc.log ++ [e]) =
          earliestRtoPosition inc.agreed (entries inc.log) := by rw [← hent']; exact herp_eq
      exact hrec0.r1.append_calm (by rw [ha_shape]; exact id) (by rw [ha_shape])
        (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
        (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
        (fun c => c.of_same (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]))
        hag' hent'
        (TcpLayerTopRowRecovery.Calm.single (by rw [hq_after]; rfl)
          (fun x m h => by simp [e] at h) hdef_snoc
          (fun y hy => ⟨by rw [hpos_snoc]; exact hy, hord y hy⟩))
        (by simp [e]) (by simp [e])
        (fun pa => by
          rw [hproto', hag', TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx _ _ _
            (fun _ h => by simp [ev] at h) (fun _ h => by simp [ev] at h)] at pa
          exact pa)
        (fun s => by rw [hps_eq]; exact s) hos_eq
    case newreno_sync =>
      exact fun hf hsyn => by
          rw [ha_shape] at hf hsyn ⊢
          have hnr_eq : newRenoRecoveryEnd inc.agreed (entries inc'.log) =
              newRenoRecoveryEnd inc.agreed (entries inc.log) := by
            rw [hent']; unfold newRenoRecoveryEnd
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hag', hnr_eq]
          exact hrec0.newreno_sync hf hsyn
    case limited_sync =>
      exact fun hf hest hep hdup => by
          rw [ha_shape] at hf ⊢
          rw [hag', hest_eq] at hest
          have hle_eq : lossEpisode inc.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
            rw [hent']; unfold lossEpisode
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hda_eq : dupAcks inc.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
            rw [hent']; unfold dupAcks
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hls_eq : limitedSent inc.agreed (entries inc'.log) = limitedSent inc.agreed (entries inc.log) := by
            rw [hent']; unfold limitedSent
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hag', hle_eq] at hep
          rw [hag', hda_eq] at hdup
          rw [hag', hls_eq]
          exact hrec0.limited_sync hf hest hep hdup
    case retrans_origin_sync =>
      exact fun hf hflight => by
          rw [ha_shape] at hf hflight ⊢
          obtain ⟨hpos, hsince, hcnt⟩ := hrec0.retrans_origin_sync hf hflight
          have hq_after : sndState inc.agreed (proj (entries inc.log ++ [e])) =
              sndState inc.agreed inc.proto := by
            rw [← hent']; exact hsnd_eq
          have hstalled_eq : stalledSince inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              if outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val)
              then stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)
              else none := by
            rw [hent']
            unfold stalledSince
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [e]
            change (if outstanding (sndState inc.agreed (proj (entries inc.log ++ [e])))
                (UInt32.ofNat row.send.una.val)
              then stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)
              else none) = _
            rw [hq_after]; rfl
          have hss_eq : ordinaryRtoStallSince inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
            unfold ordinaryRtoStallSince
            rw [hdef_eq, hstalled_eq]
            cases hd0 : deferredRtoOrigin inc.agreed (entries inc.log) with
            | some o =>
              cases hfo : (o.seq == UInt32.ofNat row.send.una.val)
              · simp only [Option.filter, hfo, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.none_or]
                have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
                  cases heo0 : earliestOutstanding inc.agreed (proj (entries inc.log)) with
                  | none =>
                    simp only [earliestRtoPosition, heo0, hd0, Option.none_or, Option.map_some,
                      Option.some.injEq] at hpos
                    rw [beq_iff_eq.mpr hpos] at hfo; cases hfo
                  | some z =>
                    simp only [earliestRtoPosition, heo0, Option.some_or, Option.some.injEq] at hpos
                    subst z
                    exact TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding heo0
                simp only [hout, ↓reduceIte]
              · simp [Option.filter, hfo]
            | none =>
              simp only [Option.filter, Option.map_none, Option.none_or]
              have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
                cases heo0 : earliestOutstanding inc.agreed (proj (entries inc.log)) with
                | none => simp [earliestRtoPosition, heo0, hd0] at hpos
                | some z =>
                  simp only [earliestRtoPosition, heo0, Option.some_or, Option.some.injEq] at hpos
                  subst z
                  exact TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding heo0
              simp only [hout, ↓reduceIte]
          have hrt_eq : retransmissionTimeouts inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
            rw [hent', retransmissionTimeouts_snoc_other inc.agreed (entries inc.log) _ e
              (fun _ => nofun) (fun _ _ => nofun), ← hent', herp_eq, hpos]; simp
          rw [hag', herp_eq, hss_eq, hrt_eq]
          exact ⟨hpos, hsince, hcnt⟩
    case rto_sync =>
      exact fun hf hsyn rp hrp => by
          rw [ha_shape] at hf hsyn ⊢
          have hrp_eq : rtoRecoveryPoint inc.agreed (entries inc'.log) =
              rtoRecoveryPoint inc.agreed (entries inc.log) := by
            rw [hent']; unfold rtoRecoveryPoint
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hag', hrp_eq] at hrp
          exact hrec0.rto_sync hf hsyn rp hrp
    case handoff_sync =>
      exact fun hf hidle => by
          rw [ha_shape] at hf hidle ⊢
          obtain ⟨hdef_h, hnone_h⟩ := hrec0.handoff_sync hf hidle
          rw [hag', hdef_eq, herp_eq]
          refine ⟨fun held => ?_, hnone_h⟩
          obtain ⟨o, ho, hseq, htime, hpos, hcnt⟩ := hdef_h held
          have hrt_eq : retransmissionTimeouts inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) =
              retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
            rw [hent', retransmissionTimeouts_snoc_other inc.agreed (entries inc.log) _ e
              (fun _ => nofun) (fun _ _ => nofun), ← hent', herp_eq, hpos]; simp
          rw [hrt_eq]
          exact ⟨o, ho, hseq, htime, hpos, hcnt⟩
    case syn_resent_timeout =>
      exact fun hst hsyns => by
          rw [ha_shape] at hst ⊢
          rw [hos_eq] at hsyns
          exact hrec0.syn_resent_timeout hst hsyns
    case karn_unsampled =>
      exact TcpLayerTopRowRecovery.karnUnsampled_snoc hrec0.karn_unsampled
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) hag' hent' (fun _ _ => nofun)
    case rto_est_sync =>
      exact TcpLayerTopRowRecovery.rtoEst_of_same hrec0.rto_est_sync
          (by rw [ha_shape]; exact id) (by rw [ha_shape])
          (by
            have hrto_eq : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log) =
                rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
              rw [hent']
              unfold rtoAfter
              rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
              dsimp only [rtoStep, e]
              have hest_after :
                  established inc.agreed (proj (entries inc.log ++ [Entry.wire (.pathMtuReduced t n)])) =
                    established inc.agreed (proj (entries inc.log)) := by
                change established inc.agreed (proj (entries inc.log ++ [e])) = established inc.agreed inc.proto
                rw [← hent']; exact hest_eq
              rw [hest_after, Bool.and_assoc, Bool.and_not_self, Bool.and_false]
              simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hag', hrto_eq])
    case last_send_sync =>
      exact TcpLayerTopRowRecovery.lastSendLe_of_same hrec0.last_send_sync
          (by rw [ha_shape]; exact id) (by rw [ha_shape])
          (by unfold TcpLayerTopRowRecovery.lastTextSendAt; change ((txs inc'.proto).filter _).getLast?.map _ = _; rw [htxs_eq]; rfl)
    case deferred_origin =>
      exact fun f => by
          have hd2 : deferredRtoOrigin inc.agreed (entries inc.log ++ [e]) =
              deferredRtoOrigin inc.agreed (entries inc.log) := by
            rw [← hent']; exact hdef_eq
          have hs2 : sndState inc.agreed (proj (entries inc.log ++ [e])) =
              sndState inc.agreed (proj (entries inc.log)) := by
            rw [← hent']; exact hsnd_eq
          subst ha_shape
          have o0 := hrec0.deferred_origin f
          refine o0.of_origin rfl rfl rfl rfl rfl rfl ?_ (by rw [hag', hdef_eq])
          rw [hag', hent']
          intro pre hpre o ho
          rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
          · exact o0.syn_prefix_sync pre hp o ho
          · rw [hd2] at ho
            rw [hs2]
            exact o0.syn_prefix_sync _ (List.prefix_refl _) o ho
    case una_since_far =>
      exact TcpLayerTopRowRecovery.UnaSinceFar.of_same hrec0.una_since_far
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
    case flight_cover =>
      exact TcpLayerTopRowRecovery.flightCover_of_same hrec0.flight_cover
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape]) hag' ⟨[e], hent'⟩
    case resent_sync =>
      exact hrec0.resent_sync.of_same (by rw [ha_shape]; exact id) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (fun y => by
            rw [hag', hent']
            dsimp only [e]
            exact TcpLayerTopRowRecovery.timerResentPosition_snoc_other _ _ _ _
              (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
              (fun _ _ h => by cases h))
          (fun _ => by rw [hag', hsnd_eq])
    case dup_idle =>
      exact TcpLayerTopRowRecovery.DupIdle.of_same hrec0.dup_idle
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape]) (Or.inl (by
            rw [hag', hent']; unfold dupAcks
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]))
    case fast_gate =>
      exact hrec0.fast_gate.snoc_same (e := e) (by rw [ha_shape]; exact id) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) hag' hent' (by
            unfold lossEpisode
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
          (fun t' y' h => by
            change Entry.wire (.pathMtuReduced t n) = Entry.lossDetected t' y' at h
            cases h) (fun he => by
            change established inc'.agreed inc'.proto = true at he
            rw [hag', hest_eq] at he; exact he) (by rw [ha_shape]; exact id)
    case spec_round =>
      refine TcpLayerTopRowRecovery.specRound_append_kept hrec0.spec_round
        (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
        ⟨by rw [ha_shape], by rw [ha_shape], by rw [ha_shape], by rw [ha_shape], by rw [ha_shape]⟩
        (by rw [ha_shape]) hag' hent' ?_ ?_ (by simp [e])
      · intro he
        rwa [hag', hest_eq] at he
      · intro hep
        rw [hag', hent'] at hep
        unfold lossEpisode at hep ⊢
        rwa [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hep
    case go_back =>
      exact TcpLayerTopRowRecovery.GoBackCover.of_same hrec0.go_back
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) hag' [e] hent' (by simp [e])
    case go_back_pending =>
      exact TcpLayerTopRowRecovery.GoBackPending.of_same hrec0.go_back_pending
          (by rw [ha_shape]; exact id) (by rw [ha_shape]) hag' [e] hent' (by simp [e]) hos_eq
    case iw_count =>
      intro four live est dataAcked entered queued
      have beforeEst : established inc.agreed inc.proto = true := by
        rwa [hag', hest_eq] at est
      have beforeData : firstDataAcked inc.agreed inc.proto = false := by
        change firstDataAcked inc'.agreed (proj (entries inc'.log)) = false at dataAcked
        rw [hag', hent'] at dataAcked
        exact TcpLayerTopRowRecovery.firstDataAcked_snoc_false _ _ _ dataAcked
      have beforeEntered : recoveryEntered inc.agreed (entries inc.log) = false := by
        rw [hag', hent'] at entered
        exact TcpLayerTopRowRecovery.recoveryEntered_false_of_append _ _ _ entered
      have sameLost : synLost inc'.proto = synLost inc.proto :=
        TcpLayerTopRowReads.synLost_congr hos_eq
          (by rw [hproto']; exact TcpProtoSpec.Progress.rxs_quiet hq_ev inc.proto)
      have sentCount : TcpLayerTopRowIwCount.iwSends inc'.agreed (entries inc'.log) =
          TcpLayerTopRowIwCount.iwSends inc.agreed (entries inc.log) := by
        rw [hag', hent', TcpLayerTopRowIwCount.iwSends_snoc_not_sent]
        intro _ _ impossible
        change Entry.wire (.pathMtuReduced t n) = _ at impossible
        cases impossible
      rw [ha_shape] at four live queued ⊢
      obtain ⟨bit, una, count, lost⟩ := hrec0.iw_count four live beforeEst beforeData beforeEntered queued
      refine ⟨bit, una, by rw [sentCount]; exact count, fun hs => ?_⟩
      obtain ⟨small, recovery⟩ := lost (by rwa [sameLost] at hs)
      exact ⟨honeSegment una small, recovery⟩
    case lt_credit =>
      refine TcpLayerTopRowIwCount.LtCredit.of_same hrec0.lt_credit (by rw [ha_shape]; exact id)
        (by rw [ha_shape]) ?_ (by rw [ha_shape]; exact id)
      intro he
      change established inc'.agreed inc'.proto = true at he
      rw [hag', hest_eq] at he
      refine ⟨he, fun hl => ?_⟩
      have hp : proj (entries inc.log ++ [e]) = inc'.proto := by rw [← hent']; rfl
      have hr : inRecovery inc.agreed (entries inc.log ++ [e]) = inRecovery inc.agreed (entries inc.log) := by
        unfold inRecovery
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hd : dupAcks inc.agreed (entries inc.log ++ [e]) = dupAcks inc.agreed (entries inc.log) := by
        unfold dupAcks
        rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hn : newSackInfo inc.agreed (entries inc.log ++ [e]) = newSackInfo inc.agreed (entries inc.log) :=
        TcpLayerTopRowRecovery.newSackInfo_snoc_not_received _ _ _ (fun _ _ h => by
          change Entry.wire (.pathMtuReduced t n) = _ at h; cases h)
      have hs : sackAgreed (proj (entries inc.log ++ [e])) = sackAgreed (proj (entries inc.log)) := by
        rw [hp]; unfold sackAgreed; rw [hos_eq, hps_eq]; rfl
      rw [hag', hent']
      unfold limitedTransmitAllowed at hl ⊢
      simp only at hl ⊢
      rw [hr, hd, hs, hn]; exact hl
  · -- 2. `RowReads after inc'`
    refine TcpLayerTopRowReads.RowReads.frame hrd0 ([.agreed, .congestion] ++ TcpLayerTopRowReads.unreadParts)
      (by parts_by [ha_shape, TcpLayerUser.connSynTimestampOffer])
      []
      (by xparts_by [ha_shape])
      TcpLayerTopRowReads.RObs.all
      (fun o ho => by
        have hq := TcpLayerTopRowReads.RObs.kept_of_quietEv (ev := ev) hag' hproto' hq_ev
          (fun _ _ h => by rw [show ev = Event.pathMtuReduced t n from rfl] at h; cases h)
        cases o
        case challenge => exact TcpLayerTopRowReads.RObs.challenge_of_append hag' _ hent'
        case reduction =>
          exact TcpLayerTopRowReads.RObs.reduction_of_append hag' _ hent' (fun x hx => by
            obtain rfl := List.mem_singleton.mp hx
            exact True.intro)
        all_goals exact hq _ (by decide))
      TcpLayerTopRowReads.allStates
      (TcpLayerTopRowReads.mem_allStates _) ?_
    reads_rest
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_same hrd0.ecn_off_quiet (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
    case timer_resend_cursor =>
      exact TcpLayerTopRowReads.timeoutResendCursor_of_kept hrd0.timer_resend_cursor
        (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
        (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
    case ecn_may_mark =>
      exact TcpLayerTopRowReads.ecnMayMark_of_mono hrd0.ecn_may_mark (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]; exact id) (fun hm => by
        rw [hproto']
        unfold ecnMayMark
        rw [TcpProtoSpec.Progress.txs_quiet hq_ev, TcpProtoSpec.Progress.peerSyns_quiet hq_ev]
        exact hm)
    case syn_sent =>
      have hold_ss := hrd0.syn_sent
      exact TcpLayerTopRowReads.synSent_of_same hold_ss
          (fun h0 => by rw [ha_shape]; exact h0)
          (fun h0 => by rw [ha_shape]; exact h0)
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (fun ho => by
            rw [hag', hproto']
            unfold owedReplies
            rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [TcpProtoSpec.owedStep, ev]
            exact ho)
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (fun hb t0 => by
            have hz := hb t0
            unfold bytesSent at hz ⊢
            rw [htxs_eq]; exact hz)
          (by rw [ha_shape]) (by rw [ha_shape])
          (fun ho => TcpLayerTopRowReads.ourSynIss_of_same ho (by rw [ha_shape]) (by rw [ha_shape]) htxs_eq)
          (by rw [ha_shape]) (by rw [ha_shape])
          (fun hr => by rw [ha_shape]; exact hr)
          (fun hh => by rw [ha_shape]; exact hh)
          (fun hn => by rw [ha_shape]; exact hn)
          (fun _ h => by rw [ha_shape]; exact h)
    case awaited_fresh =>
      have hold_af := hrd0.awaited_fresh
      exact TcpLayerTopRowReads.awaitedFresh_of_same hold_af
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by unfold TcpLayerUser.connSynTimestampOffer; rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (by rw [hproto']; unfold passiveOpen; rw [TcpProtoSpec.Progress.peerSyn_quiet hq_ev])
          (fun t0 => by unfold bytesSent; rw [htxs_eq])
          (by
            rw [hag', hproto']
            unfold tsState
            rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
            rfl)
          hos_eq
    case awaited_open =>
      have hold := hrd0.awaited_open
      exact TcpLayerTopRowReads.awaitedOpen_of_same hold
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
          (TcpLayerTopRowReads.awaitedLogOk_of_eq
            (by rw [hproto']; simp [rxs, List.filterMap_append, Event.rx?, ev]) htxs_eq)
    case shift_off =>
      have hold := hrd0.shift_off
      exact TcpLayerTopRowReads.shiftOff_of_same hold
          (by rw [ha_shape]) (by rw [ha_shape]) (by rw [ha_shape])
    case syn_recv_fresh =>
      have hold := hrd0.syn_recv_fresh
      -- the path-MTU write lowers the send MSS and the congestion MSS together, and
      -- `lowered_before_data` keeps the window within the new initial window
      subst ha_shape
      intro st
      have h := hold st
      have cap := (hwin (Or.inl st)).synRecv_cap hcmle (Or.inl st) h.iw_cap
      exact ⟨(hmss h.mss_eq.symm).symm, h.not_fast, h.prev_loss_zero, cap.1, h.early_far,
        h.recover_unsent⟩
    case syn_recv_lost =>
      have hold := hrd0.syn_recv_lost
      intro st
      -- RFC 5681 section 3.1: a one-SMSS window stays at one SMSS
      have st0 : row.state = .SynReceived := by rw [ha_shape] at st; exact st
      have h0 := hold st0
      have cap := (hwin (Or.inl st0)).synRecv_cap hcmle (Or.inl st0) (hrd0.syn_recv_fresh st0).iw_cap
      have hlost_eq : synLost inc'.proto = synLost inc.proto :=
        TcpLayerTopRowReads.synLost_congr hos_eq
          (by rw [hproto']; simp [rxs, List.filterMap_append, Event.rx?, ev])
      rw [hlost_eq, hos_eq]
      subst ha_shape
      exact ⟨h0.1, fun hl => cap.2 (h0.2 hl)⟩
    case fw1_syn_cong =>
      have hold := hrd0.fw1_syn_cong
      intro st hu
      -- RFC 5681 section 3.1: at SND.UNA = ISS `lowered_before_data` lowers SMSS and the
      -- window together (`icmp.rs` `path_mtu`)
      have st0 : row.state = .FinWait1 ∨ row.state = .Closing := by rw [ha_shape] at st; exact st
      have hu0 : row.send.una = row.send.iss := by rw [ha_shape] at hu; exact hu
      obtain ⟨h0, hl0⟩ := hold st0 hu0
      have cap := (hwin (Or.inr hu0)).synRecv_cap hcmle (Or.inr hu0) h0.iw_cap
      have hlost_eq : synLost inc'.proto = synLost inc.proto :=
        TcpLayerTopRowReads.synLost_congr hos_eq
          (by rw [hproto']; simp [rxs, List.filterMap_append, Event.rx?, ev])
      rw [hlost_eq, hos_eq]
      subst ha_shape
      exact ⟨⟨(hmss h0.mss_eq.symm).symm, h0.not_fast, h0.prev_loss_zero, cap.1⟩,
        fun hl => cap.2 (hl0 hl)⟩
    case fast_recover_lt_ru =>
      have o := hrd0.fast_recover_lt_ru
      rw [ha_shape]; exact TcpLayerTopRowReads.fastRecoverLtRu_of_kept o rfl rfl rfl rfl rfl
    case fast_una_le =>
      have o := hrd0.fast_una_le
      rw [ha_shape]; exact TcpLayerTopRowReads.fastUnaLe_of_kept o rfl rfl rfl rfl
    case cwnd_le_largest =>
      have o := hrd0.cwnd_le_largest
      rw [ha_shape]; exact TcpLayerTopRowReads.cwndLeLargest_of_lower o rfl hcwle rfl
    case cwnd_floor =>
      -- a path cut keeps ssthresh, SND.UNA and the probe and lowers SMSS; the window it leaves
      -- is at least one new SMSS when the old one was at least one old SMSS (`hfloor`)
      have o := hrd0.cwnd_floor
      rw [ha_shape]
      intro four'
      obtain ⟨ss0, cw0, ord0⟩ := o four'
      exact ⟨Nat.le_trans hcmle ss0, fun hp => hfloor (cw0 hp), ord0⟩
    case iss_guard =>
      exact issGuard_of_path_cut hrd0.iss_guard ha_shape hwin hcmle hcpos
    case seat_reads =>
      -- a path cut quotes a sent sequence number: the ISS is seated
      exact TcpLayerTopRowReads.seatReads_of_sent (by rw [ha_shape]; exact hsent)
    case mss_pos =>
      -- the SMSS is kept or cut to a positive value
      intro four
      have four0 : HasFourTuple row.state := by rw [ha_shape] at four; exact four
      have o := hrd0.mss_pos four0
      subst ha_shape
      show 0 < cmss.val
      by_cases hlt : cmss.val < row.congestion.mss.val
      · exact hcpos hlt
      · omega
    case syn_sent_timeout =>
      -- at SND.UNA = ISS a window of one SMSS stays at one (lowered) SMSS (`PathMtuWindow`)
      intro st hr hu
      have st0 : row.state = .SynSent := by rw [ha_shape] at st; exact st
      have hr0 : row.congestion.recovery = .Timeout := by rw [ha_shape] at hr; exact hr
      have hu0 : row.send.una = row.send.iss := by rw [ha_shape] at hu; exact hu
      have h0 := hrd0.syn_sent_timeout st0 hr0 hu0
      have cap := (hwin (Or.inr hu0)).synRecv_cap hcmle (Or.inr hu0)
        (Nat.le_trans h0 (TcpLayerTopRowReads.le_initialWindow _))
      subst ha_shape
      exact cap.2 h0
  · -- 3. `RowPathCong after inc'`
    exact hpath'
  · -- 4. `RowSackCong lwE after inc'`
    exact TcpLayerTopRowSack.RowSackCong.of_append hsack0
      (by rw [ha_shape]; exact id) (by rw [ha_shape]) hag' hent'
      (fun x hx _ => by obtain rfl := List.mem_singleton.mp hx; nofun)
      (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; nofun)
      (by rw [ha_shape]) (Nat.le_of_eq (by rw [ha_shape])) (by rw [ha_shape])
      (TcpLayerTopRowSack.FirstOwed.frame_cut hsack0.first_owed (by rw [ha_shape]; exact id)
        (by rw [ha_shape]; exact id) (by rw [ha_shape]) (by rw [ha_shape])
        (by rw [ha_shape]; exact id) (fun _ => by rw [ha_shape]) (by rw [ha_shape])
        (by rw [ha_shape]) (by rw [ha_shape]; exact hcmle) (by rw [ha_shape]; exact hcpos)
        hag' hent'
        (fun e he => by
          have he' := List.mem_singleton.mp he
          exact ⟨(fun _ _ h => by rw [he'] at h; simp (config := { zetaDelta := true }) at h),
            (fun _ _ h => by rw [he'] at h; simp (config := { zetaDelta := true }) at h),
            (fun _ h => by rw [he'] at h; simp (config := { zetaDelta := true }) at h),
            (fun _ _ h => by rw [he'] at h; simp (config := { zetaDelta := true }) at h)⟩)
        (by
          rw [show proj (entries inc.log ++ [Entry.wire (Event.pathMtuReduced t n)]) =
              proj (entries inc.log) ++ [Event.pathMtuReduced t n] by
            unfold proj; simp [List.filterMap_append, Entry.event?]]
          rw [TcpProtoSpec.Progress.sndState_quiet ⟨rfl, rfl⟩ _ _]))

/-- A path-MTU cut that lowers the congestion MSS leaves it positive: the lowered
value is the path room less the headers (`pmtu_cmss_pos`), and the written row
(rescaled window or not) keeps the cut row's congestion MSS. -/
theorem cut_cmss_pos {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {row reduced row1 : conn.Conn Bf Rn} {inc : Inc Msg} {cmss : U64}
    (path : TcpLayerTopRowPath.RowPathCong row inc) (four : HasFourTuple row.state)
    (liveRow : row.state ≠ .TimeWait) (mtu : U32) (total ihl : U16)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (capped : if reduced.congestion.mss < row.congestion.mss ∧
        reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
      ∃ cwnd : U64,
        cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
        row1 = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
      else row1 = reduced)
    (shape : row1.congestion.mss = cmss) :
    cmss.val < row.congestion.mss.val → 0 < cmss.val := by
  have same : row1.congestion.mss = reduced.congestion.mss := by
    split at capped
    · obtain ⟨_, _, rfl⟩ := capped
      rfl
    · rw [capped]
  rw [← shape, same]
  exact TcpLayerTopHandshakeArriveIcmpNoReduce.pmtu_cmss_pos bR bM eR eM path four liveRow mtu total ihl run

variable {M Bf Rn Rw Ow : Type}

/-- The ICMP Packet Too Big branch of `arrive_icmp_records` whose path MSS does not
drop below the configured cap (no congestion reduction): the row's facts from
`pmtu_no_reduce_row_facts` show the window was not rescaled, so the written row is
the path-MTU row and `arrive_icmp_path_mtu_no_reduce_records` applies. Split out of
`arrive_icmp_records`, which sits at its heartbeat limit. -/
theorem arrive_icmp_no_reduce_branch {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l lPath : List (CallsEv Msg)} {h : List LayerEv} {incPath : Inc Msg}
    (now eff : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (at_ : Usize) (row reduced row1 : conn.Conn Bf Rn)
    (row_mut_back : Option (conn.Conn Bf Rn) → Rw)
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (mtu : U32) (quoted_seq : U32) (pos : U64) (total ihl : U16)
    (hRel : TcpTopRel mem laws config key s l h)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hrec : TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (heff : eff.val = max s.clock.val (callTime now))
    (harr : (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (.Done,
      if row.reports.pending then
        { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with
          rows := row_mut_back (some row1), reports_owed := true }
      else { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with rows := row_mut_back (some row1) }))
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (hqpair : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (hqseq : (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val))
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hv6_net : v6 = quotedNetworkIpv6 row.ends.network)
    (hmsg : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (hbounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (hlift : seq.lift_seq row.send.una quoted_seq = ok pos)
    (huna_le : row.send.una ≤ pos)
    (hpos_lt : pos < row.send.max)
    (htotal_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      total.val = be16At (tcpErroredOf e).originalHeader 2)
    (hihl_read : v6 = false → 4 ≤ (tcpErroredOf e).originalHeader.length →
      ihl.val = 4 * (byteAt (tcpErroredOf e).originalHeader 0 % 16))
    (hpmtu_run : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu total ihl = ok reduced)
    (noCut : ¬ (min reduced.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath config.receive_bytes key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath config.receive_bytes key (TcpLayerTopRowPath.rowIpVersion row) [] -
          fixedHeaderLen)))
    (capped : if reduced.congestion.mss < row.congestion.mss ∧
        reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
      ∃ cwnd : U64,
        cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
        row1 = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
      else row1 = reduced)
    (hback : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (row_mut_back (some row1)) =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (row_mut_back (some row1)) j =
        if j = at_ then ok (some row1) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (matchedPath : RowMatchesInc (bufLaw laws) (runsLaw laws) lPath (slotRecordId at_ row) row incPath)
    (pathCong : TcpLayerTopRowPath.RowPathCong row incPath)
    (livePath : row.state ≠ .TimeWait) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now (.Upward (.Error p e)) := by
  have hf_i := (hrows.slot_wf at_ row hslot).connected hft
  have noScale :=
    (TcpLayerTopHandshakeArriveIcmpNoReduce.pmtu_no_reduce_row_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key matchedPath pathCong hft livePath mtu total ihl
      hpmtu_run noCut).2.2.1
  have uncapped := noScale (hrows.syn_una_iss_sync at_ row hslot hft).1
    hf_i.iss_le_una (Nat.lt_of_le_of_lt huna_le hpos_lt) hf_i.max_lt_limit
  have row1Read : row1 = reduced := by
    simpa only [ite_eq_right uncapped] using capped
  exact TcpLayerTopHandshakeArriveIcmpNoReduce.arrive_icmp_path_mtu_no_reduce_records
    (hs'_gen := by split <;> rfl) now eff p e at_ row reduced msg v6 mtu quoted_seq pos total ihl hRel.kept hRel.clock_inv
    hRel.host_queue hRel.no_wire_close hRel.no_rtt_cleared hRel.open_first hreads hrows hnb hdue
    (fun inc last => ((hrec at_ row hslot).last inc last).2.2.1) heff
    harr hslot hft hproto6 hqpair hqseq hv6_eq hv6_net hmsg hbounds reading hlift huna_le hpos_lt
    htotal_read hihl_read hpmtu_run noCut
    (path_reduction_uncapped_frame mem s eff at_ row row1 reduced
      row_mut_back row1Read hback)

#print axioms rowRecords_of_path_cut

end TcpLayerTopHandshakeArriveIcmpEnd
